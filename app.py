import ipaddress, socket
import os, re, io, sqlite3, threading, uuid, urllib.robotparser
from datetime import datetime, timezone
from urllib.parse import urlparse, urljoin
import requests
from concurrent.futures import ThreadPoolExecutor
from bs4 import BeautifulSoup
from flask import Flask, request, jsonify, send_file, render_template_string
from dotenv import load_dotenv

load_dotenv()
app = Flask(__name__)
app.config["MAX_CONTENT_LENGTH"] = 15_000_000
DB = os.getenv("DATABASE_PATH", "leads.db")
# Remove a stray "\n" typed or copied into .env
UA = os.getenv("APP_USER_AGENT", "AcademicLeadFinder/1.0 (academic project)").replace("\\n", "").strip()
NOMINATIM = os.getenv("NOMINATIM_URL", "https://nominatim.openstreetmap.org/search")
OVERPASS_URLS = [os.getenv("OVERPASS_URL", "https://overpass-api.de/api/interpreter").strip(),
                 "https://overpass.private.coffee/api/interpreter"]
jobs, results, lock = {}, {}, threading.Lock()
EMAIL_RE = re.compile(r"(?i)(?<![\w.+-])[A-Z0-9._%+-]+@[A-Z0-9.-]+\.[A-Z]{2,}(?![\w-])")
SERVICE_CATEGORIES = {
 "website": ["shop","restaurant","cafe","clinic","dentist","gym","beauty","bakery"],
 "marketing": ["hotel","restaurant","cafe","gym","beauty","real_estate","school"],
 "seo": ["hotel","clinic","dentist","school","real_estate","office"],
 "account": ["office","shop","pharmacy"],
 "interior": ["hotel","restaurant","cafe","office","clinic"],
}
KNOWN = {"shop","restaurant","cafe","hotel","clinic","dentist","school","gym","beauty","real_estate","office","bakery","pharmacy"}

def categories_for(keyword):
    k = keyword.lower().strip()
    for word, cats in SERVICE_CATEGORIES.items():
        if word in k: return cats
    one = k.replace(" ", "_").rstrip("s")
    if one in KNOWN: return [one]
    words = [w.rstrip("s") for w in re.findall(r"[a-z]+", k) if len(w) > 2]
    if not words: raise RuntimeError("Type a service or a business type, e.g. website design, dentist, school.")
    return ["match:" + "|".join(words)]

def init_db():
    con=sqlite3.connect(DB)
    con.execute('''CREATE TABLE IF NOT EXISTS leads(
      osm_type TEXT, osm_id TEXT, business_name TEXT, category TEXT, public_email TEXT,
      phone TEXT, website TEXT, region TEXT, source_url TEXT, email_status TEXT,
      collected_at TEXT, PRIMARY KEY(osm_type,osm_id))''')
    con.commit(); con.close()

def geocode(region):
    r=requests.get(NOMINATIM,params={"q":region,"format":"jsonv2","limit":1},
                   headers={"User-Agent":UA},timeout=25)
    r.raise_for_status()
    data=r.json()
    if not data: raise RuntimeError("Location not found. Try 'Vadodara, Gujarat, India'.")
    return data[0]["boundingbox"], data[0].get("display_name",region)

def build_query(bbox,categories):
    south,north,west,east=map(float,bbox)
    # OpenStreetMap tag used for each business type
    tags={"shop":['["shop"]'],"restaurant":['["amenity"="restaurant"]'],"cafe":['["amenity"="cafe"]'],
          "clinic":['["amenity"="clinic"]'],"dentist":['["amenity"="dentist"]'],"school":['["amenity"="school"]'],
          "gym":['["leisure"="fitness_centre"]'],"hotel":['["tourism"="hotel"]','["tourism"="guest_house"]'],
          "beauty":['["shop"="beauty"]'],"real_estate":['["office"="estate_agent"]'],"office":['["office"]'],
          "bakery":['["shop"="bakery"]'],"pharmacy":['["amenity"="pharmacy"]']}
    wanted=sorted({t for c in categories for t in tags.get(c,[])})
    for c in categories:
        if c.startswith("match:"):
            wanted += [f'["{key}"~"{c[6:]}"]' for key in ("amenity","shop","office","tourism","leisure","healthcare","craft")]
    parts="".join(f'nwr{t}["name"]({south},{west},{north},{east});' for t in wanted)
    return f'[out:json][timeout:60];({parts});out center tags;'

def public_url(url):
    p=urlparse(url)
    if p.scheme not in ("http","https") or not p.hostname: return False
    try: return all(ipaddress.ip_address(a[4][0].split("%")[0]).is_global for a in socket.getaddrinfo(p.hostname,None))
    except (OSError,ValueError): return False

def safe_get(url,**kw):
    for _ in range(5):
        if not public_url(url): raise requests.RequestException("Address not allowed")
        r=requests.get(url,allow_redirects=False,**kw)
        if r.status_code not in (301,302,303,307,308): return r
        url=urljoin(url,r.headers.get("Location",""))
    raise requests.RequestException("Too many redirects")

def permitted_contact_pages(site):
    p=urlparse(site)
    if p.scheme not in ("http","https") or not p.netloc: return []
    rp=urllib.robotparser.RobotFileParser()
    try:
        rr=safe_get(f"{p.scheme}://{p.netloc}/robots.txt",headers={"User-Agent":UA},timeout=8)
        if rr.status_code in (401,403): return []
        rp.parse(rr.text.splitlines() if rr.status_code==200 else ["User-agent: *","Allow: /"])
    except requests.RequestException: return []
    paths=["","/contact","/contact-us","/about","/about-us"]
    pages=[urljoin(site,x) if x else site for x in paths]
    return [u for u in pages if rp.can_fetch(UA,u)]

PHONE_RE = re.compile(r"(?<!\d)(?:\+91[\s-]?|0)?[6-9]\d{4}[\s-]?\d{5}(?!\d)")
JUNK = ("example.com","sentry","wixpress","yourdomain","domain.com",".png",".jpg",".jpeg",".gif",".webp",".svg")

def decode_cf(code):
    """Decode emails hidden by Cloudflare email protection."""
    try:
        key = int(code[:2], 16)
        return "".join(chr(int(code[i:i+2], 16) ^ key) for i in range(2, len(code), 2))
    except ValueError:
        return ""

def add_phone(phones, raw):
    digits = re.sub(r"\D", "", raw)
    if 8 <= len(digits) <= 13: phones.setdefault(digits[-10:], raw.strip())

def public_contacts(site, tagged_email=""):
    found, phones, source = set(EMAIL_RE.findall(tagged_email or "")), {}, ""
    pages = permitted_contact_pages(site) if site else []
    seen = set()
    while pages and len(seen) < 6:
        url = pages.pop(0)
        if url in seen: continue
        seen.add(url)
        try:
            r = safe_get(url, headers={"User-Agent": UA}, timeout=8)
            if r.status_code != 200 or "text/html" not in r.headers.get("Content-Type", "").lower(): continue
            soup = BeautifulSoup(r.text[:800000], "html.parser")
            before = len(found) + len(phones)
            for a in soup.select("a[href]"):
                href = a.get("href", "").strip()
                if href.lower().startswith("mailto:"):
                    found.update(EMAIL_RE.findall(requests.utils.unquote(href[7:].split("?")[0])))
                elif href.lower().startswith("tel:"):
                    add_phone(phones, requests.utils.unquote(href[4:]))
                elif "contact" in href.lower():
                    link = urljoin(r.url, href)
                    if urlparse(link).netloc == urlparse(r.url).netloc and link in permitted_contact_pages_cache(link):
                        pages.insert(0, link)
            for el in soup.select("[data-cfemail]"):
                found.update(EMAIL_RE.findall(decode_cf(el["data-cfemail"])))
            text = soup.get_text(" ", strip=True)
            found.update(EMAIL_RE.findall(re.sub(r"\s*[\[\(]\s*at\s*[\]\)]\s*", "@", text, flags=re.I)))
            for m in PHONE_RE.findall(text): add_phone(phones, m)
            if len(found) + len(phones) > before and not source: source = r.url
        except Exception:
            pass
    emails = sorted({x.lower() for x in found if not any(j in x.lower() for j in JUNK)})
    return emails, list(phones.values())[:3], source

def permitted_contact_pages_cache(link):
    """Return [link] only if robots.txt allows it."""
    p = urlparse(link)
    rp = urllib.robotparser.RobotFileParser()
    try:
        rr = safe_get(f"{p.scheme}://{p.netloc}/robots.txt", headers={"User-Agent": UA}, timeout=8)
        if rr.status_code in (401, 403): return []
        rp.parse(rr.text.splitlines() if rr.status_code == 200 else [])
        return [link] if rp.can_fetch(UA, link) else []
    except requests.RequestException:
        return []

def check_business(item,region):
    t=item.get("tags",{}); osm_type=item.get("type"); osm_id=str(item.get("id"))
    website=(t.get("contact:website") or t.get("website") or t.get("url") or "").split(";")[0].strip()
    if website and not website.startswith(("http://","https://")): website="https://"+website
    tagged=t.get("contact:email") or t.get("email") or ""
    try: emails,site_phones,source=public_contacts(website,tagged)
    except Exception: emails,site_phones,source=sorted(EMAIL_RE.findall(tagged)),[],""
    listed=[t[k] for k in ("contact:phone","phone","contact:mobile","mobile","contact:whatsapp") if t.get(k)]
    phones={}
    for raw in ";".join(listed).split(";")+site_phones: add_phone(phones,raw)
    return {"business_name":t.get("name"),
      "category":t.get("shop") or t.get("amenity") or t.get("tourism") or t.get("leisure") or t.get("office") or "Business",
      "public_email":"; ".join(emails),"phone":"; ".join(list(phones.values())[:3]),
      "address":t.get("addr:full") or ", ".join(t[k] for k in ("addr:housenumber","addr:street","addr:suburb","addr:city","addr:postcode") if t.get(k)),
      "website":website,"region":region,"source_url":source or f"https://www.openstreetmap.org/{osm_type}/{osm_id}",
      "email_status":"Public email found" if emails else "Not found",
      "osm_type":osm_type,"osm_id":osm_id,"collected_at":datetime.now(timezone.utc).isoformat()}

def run_job(jid,keyword,actual_region,limit,elements):
    try:
        unique={(i.get("type"),i.get("id")):i for i in elements if i.get("tags",{}).get("name")}
        contact_keys=("email","contact:email","phone","contact:phone","mobile","contact:mobile","website","contact:website")
        chosen=sorted(unique.values(),key=lambda i:-sum(k in i["tags"] for k in contact_keys))[:min(limit*3,max(limit,600))]
        with lock: jobs[jid]["target"]=len(chosen)
        rows=[]
        with ThreadPoolExecutor(max_workers=6) as pool:
            for row in pool.map(lambda i:check_business(i,actual_region),chosen):
                rows.append(row)
                with lock: jobs[jid]["processed"]=len(rows)
        rows.sort(key=lambda x:-(2*bool(x["public_email"])+bool(x["phone"])))
        rows=rows[:limit]
        con=sqlite3.connect(DB)
        for x in rows:
            con.execute("INSERT OR REPLACE INTO leads VALUES(?,?,?,?,?,?,?,?,?,?,?)",
             (x["osm_type"],x["osm_id"],x["business_name"],x["category"],x["public_email"],x["phone"],x["website"],x["region"],x["source_url"],x["email_status"],x["collected_at"]))
        con.commit(); con.close()
        with lock:
            results[jid]=rows
            jobs[jid].update(status="completed",found=len(rows),region_resolved=actual_region)
    except Exception as e:
        print("Search failed:",e)
        with lock: jobs[jid].update(status="failed",error=str(e))

PAGE = r'''<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Potential Client Lead Finder</title><style>
*{box-sizing:border-box}body{margin:0;background:#f3f6fb;color:#172033;font:15px Arial}header{background:#172554;color:white;padding:24px 5%}header h1{margin:0 0 6px}header p{margin:0;color:#dbeafe}.wrap{max-width:1180px;margin:25px auto;padding:0 18px}.card{background:white;border:1px solid #e2e8f0;border-radius:14px;padding:20px;margin-bottom:18px}.controls{display:grid;grid-template-columns:2fr 2fr 1fr auto;gap:10px}input,select{padding:13px;border:1px solid #cbd5e1;border-radius:8px;min-width:0;font-size:15px}button{padding:13px 18px;border:0;border-radius:8px;background:#2563eb;color:white;font-weight:bold;cursor:pointer}button:disabled{opacity:.5}.muted{color:#64748b;font-size:13px;line-height:1.5}.stats{display:grid;grid-template-columns:repeat(3,1fr);gap:12px}.stat{background:#f8fafc;padding:15px;border-radius:10px}.stat b{display:block;font-size:25px;margin-top:5px;color:#172554}.status{padding:12px;background:#eff6ff;color:#1e40af;border-radius:8px;margin-top:12px}.bar{height:8px;background:#e2e8f0;border-radius:9px;overflow:hidden;margin-top:10px}.bar span{display:block;height:100%;background:#2563eb;width:0}table{width:100%;border-collapse:collapse;min-width:850px}th,td{padding:10px;text-align:left;border-bottom:1px solid #e2e8f0;font-size:13px}th{background:#f8fafc}.scroll{overflow:auto}@media(max-width:800px){.controls{grid-template-columns:1fr}.stats{grid-template-columns:1fr}}
</style></head><body><header><h1>Potential Client Lead Discovery System</h1><p>Find businesses that may need your service and export publicly available business contacts.</p></header><main class="wrap">
<section class="card"><h2>Search potential clients</h2><div class="controls"><input id="kw" value="Website Design" placeholder="Service keyword"><input id="region" value="Vadodara, Gujarat, India" placeholder="City / region"><select id="limit"><option>10</option><option selected>25</option><option>50</option><option>100</option><option>250</option></select><button id="go" onclick="startSearch()">Find Leads</button></div><p class="muted">Website Design searches for likely customers such as shops, restaurants, hotels, clinics, schools, gyms and real-estate businesses.</p><div id="msg" class="status">Ready. Live searches depend on community business-data coverage and public service limits.</div><div class="bar"><span id="bar"></span></div></section>
<section class="card"><div class="stats"><div class="stat">Businesses found<b id="count">0</b></div><div class="stat">With public email<b id="emails">0</b></div><div class="stat">Search status<b id="state">Idle</b></div></div></section>
<section class="card"><div style="display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap"><h2>Potential client records</h2><button id="xlsx" disabled onclick="downloadExcel()">Download Excel</button></div><div class="scroll"><table><thead><tr><th>Business</th><th>Category</th><th>Public email</th><th>Phone</th><th>Address</th><th>Website</th><th>Email status</th></tr></thead><tbody id="rows"><tr><td colspan="7">No results yet.</td></tr></tbody></table></div></section>
<section class="card"><h3>Responsible data use</h3><p class="muted">Source: OpenStreetMap contributors (ODbL). Follow attribution, licence and API usage policies. Email discovery checks only public website pages allowed by robots.txt. It does not access logins, guess private addresses or collect passwords. Email presence does not prove deliverability. Public community endpoints are not a production-scale lead database.</p></section></main>
<script>
let jobId=null;const msg=document.getElementById('msg');
async function mapData(query){const servers=['https://overpass-api.de/api/interpreter','https://overpass.private.coffee/api/interpreter','https://maps.mail.ru/osm/tools/overpass/api/interpreter'];for(const url of servers){try{const r=await fetch(url,{method:'POST',body:new URLSearchParams({data:query}),signal:AbortSignal.timeout(90000)});if(!r.ok)continue;const d=await r.json();if(d.elements&&(d.elements.length||!d.remark))return d.elements}catch(e){}}throw Error('Map servers are busy. Wait a few minutes and try again.')}
async function startSearch(){let keyword=kw.value.trim(),region=document.getElementById('region').value.trim(),limit=+document.getElementById('limit').value;if(!keyword||!region)return alert('Enter a keyword and location');go.disabled=true;state.textContent='Starting';msg.textContent='Searching public business records…';try{let q=await fetch('/api/query',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({keyword,region})}),m=await q.json();if(!q.ok)throw Error(m.error);let elements=await mapData(m.query);let r=await fetch('/api/search',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({keyword,region:m.region,limit,elements})}),d=await r.json();if(!r.ok)throw Error(d.error);jobId=d.job_id;poll()}catch(e){msg.textContent=e.message;go.disabled=false;state.textContent='Error'}}
async function poll(){try{let r=await fetch('/api/jobs/'+jobId),d=await r.json();count.textContent=d.processed||0;state.textContent=d.status;if(!d.status)throw Error('Server was restarted. Search again.');bar.style.width=Math.min(100,100*(d.processed||0)/(d.target||1))+'%';if(d.status==='running'){msg.textContent='Finding businesses and checking permitted public contact pages…';setTimeout(poll,2500)}else{go.disabled=false;if(d.status==='completed'){msg.textContent='Completed: '+d.found+' records found in '+d.region_resolved;loadRows()}else msg.textContent='Search failed: '+d.error}}catch(e){msg.textContent=e.message;go.disabled=false;state.textContent='Error'}}
async function loadRows(){let d=await(await fetch('/api/jobs/'+jobId+'/leads')).json();count.textContent=d.leads.length;emails.textContent=d.leads.filter(x=>x.public_email).length;rows.innerHTML=d.leads.map(x=>'<tr><td>'+esc(x.business_name)+'</td><td>'+esc(x.category)+'</td><td>'+esc(x.public_email||'Not found')+'</td><td>'+esc(x.phone)+'</td><td>'+esc(x.address)+'</td><td>'+(x.website?'<a target="_blank" rel="noopener" href="'+esc(x.website)+'">Website</a>':'—')+'</td><td>'+esc(x.email_status)+'</td></tr>').join('');xlsx.disabled=!d.leads.length}
function esc(s){return String(s||'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]))}
function downloadExcel(){if(jobId)location.href='/api/jobs/'+jobId+'/excel'}
</script></body></html>'''

@app.get("/")
def home(): return render_template_string(PAGE)
@app.get("/api/health")
def health(): return jsonify({"status":"ok","provider":"OpenStreetMap / Overpass"})
@app.post("/api/query")
def make_query():
    d=request.get_json(force=True); keyword=(d.get("keyword") or "").strip(); region=(d.get("region") or "").strip()
    if not keyword or not region: return jsonify({"error":"Keyword and location are required"}),400
    try:
        bbox,actual=geocode(region)
        return jsonify({"query":build_query(bbox,categories_for(keyword)),"region":actual})
    except Exception as e:
        return jsonify({"error":str(e)}),502

def clean_elements(raw):
    out=[]
    for i in (raw if isinstance(raw,list) else [])[:20000]:
        if isinstance(i,dict) and isinstance(i.get("tags"),dict) and i.get("type") in ("node","way","relation") and isinstance(i.get("id"),int):
            out.append({"type":i["type"],"id":i["id"],"tags":{str(k):str(v)[:500] for k,v in i["tags"].items()}})
    return out

@app.post("/api/search")
def search():
    d=request.get_json(force=True); keyword=(d.get("keyword") or "").strip(); region=(d.get("region") or "").strip()
    elements=clean_elements(d.get("elements"))
    if not keyword or not region: return jsonify({"error":"Keyword and location are required"}),400
    try: limit=max(1,min(int(d.get("limit",250)),1000))
    except: limit=250
    jid=str(uuid.uuid4())
    with lock: jobs[jid]={"id":jid,"status":"running","processed":0,"target":limit,"found":0}
    threading.Thread(target=run_job,args=(jid,keyword,region,limit,elements),daemon=True).start()
    return jsonify({"job_id":jid})
@app.get("/api/jobs/<jid>")
def job_status(jid):
    with lock: data=jobs.get(jid)
    return (jsonify(data),200) if data else (jsonify({"error":"Not found"}),404)
@app.get("/api/jobs/<jid>/leads")
def get_leads(jid):
    with lock: data=results.get(jid,[])
    return jsonify({"count":len(data),"leads":data})
@app.get("/api/jobs/<jid>/excel")
def export_excel(jid):
    from openpyxl import Workbook
    from openpyxl.styles import Font,PatternFill
    from openpyxl.utils import get_column_letter
    with lock: data=results.get(jid,[])
    if not data:return jsonify({"error":"No results yet"}),404
    wb=Workbook(); ws=wb.active; ws.title="Potential Clients"
    headers=["Business Name","Category","Public Business Email","Phone","Website","Region","Source URL","Email Status","Collected At","OSM ID","Address"]
    ws.append(headers)
    safe=lambda v:("'"+v) if str(v).startswith(("=","@")) else v   # stop Excel formulas
    for x in data: ws.append([safe(v) for v in [x["business_name"],x["category"],x["public_email"],x["phone"],x["website"],x["region"],x["source_url"],x["email_status"],x["collected_at"],x["osm_type"]+"/"+x["osm_id"],x["address"]]])
    for c in ws[1]:c.font=Font(bold=True,color="FFFFFF");c.fill=PatternFill("solid",fgColor="17365D")
    for i,w in enumerate([30,20,38,30,36,32,48,22,32,24,45],1):ws.column_dimensions[get_column_letter(i)].width=w
    ws.freeze_panes="A2";ws.auto_filter.ref=ws.dimensions
    out=io.BytesIO();wb.save(out);out.seek(0)
    return send_file(out,as_attachment=True,download_name=f"potential_clients_{jid[:8]}.xlsx",mimetype="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet")

init_db()

if __name__=="__main__":
    app.run(host="127.0.0.1",port=int(os.getenv("PORT","5000")),debug=False)