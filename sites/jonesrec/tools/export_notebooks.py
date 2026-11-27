"""Export the public JonesRec examples. Run with sage -python from any directory.

Only allowlisted notebook cells contribute saved results. Downloadable notebooks
keep their original source and drop output, execution counts and local metadata.
Active notebook HTML is never copied. The scene viewer accepts numeric meshes
and curves from Sage figures and supplies its own offline controls.
"""
from __future__ import annotations

import base64
from fractions import Fraction
from html import escape, unescape
from io import BytesIO
import json
from math import isfinite
from pathlib import Path
import re
from pprint import pformat
from tempfile import TemporaryDirectory
import xml.etree.ElementTree as ET

from PIL import Image

SITE = Path(__file__).resolve().parents[1]
ROOT = SITE.parents[1]
OUT = SITE / "dist/assets/notebooks"
ASSETS = "assets/notebooks/"
BOOKS = {
    "api_walkthrough": ("API walkthrough", "Use knots 5₂ and 8₁₁ to explore exact sequences, peripheral insertions and the two-bridge box.",
        {3:"Construct the knots",5:"Sequences and operators",7:"Standard and plat presentations",9:"Peripheral insertions",11:"Unfold the box",13:"Rotate the longitude",19:"Enhanced diagrams for 8₁₁",21:"Box nets for 8₁₁",22:"Rotate the slope-one insertion",29:"Morse split for 5₂",30:"Morse split for 8₁₁"}),
    "guess_operators": ("Guessing operators", "Recover recurrences for the figure-eight knot and apply them to the Jones and Habiro sequences.",
        {1:"Construct the sequences",3:"Guess the Habiro operator",4:"Inspect the search",5:"Check Habiro residuals",7:"Guess the Jones operator",8:"Inspect the Jones search",9:"Check Jones residuals"}),
    "notebook_api": ("Operator verification", "Apply stored operators, specialize their coefficients and inspect annihilation and minimality certificates.",
        {3:"Jones values for 7₄",4:"Evaluate at color four",6:"Classical specialization",7:"Habiro coefficients",9:"Habiro operator",11:"Apply the Jones operator",13:"Apply the Habiro operator",19:"Compare peripheral and Jones operators",21:"Select the figure-eight operator",22:"Annihilation certificate",23:"Minimality certificate"}),
    "morse_words_4_1": ("Morse diagrams", "Compare all six peripheral columns for 4₁ before and after enhancement, at the same vertical scale.",
        {1:"Set up the comparison",3:"Count crossings and events",7:"Longitude · 0 basis loops",9:"Longitude · 1 basis loop",11:"Longitude · 2 basis loops",13:"Longitude + meridian · 0 basis loops",15:"Longitude + meridian · 1 basis loop",17:"Longitude + meridian · 2 basis loops",23:"The two punctures"}),
    "trefoil_slide_animation": ("Slide closures", "Follow the two boundary arcs of the trefoil box as the ribbon collapses onto the chosen arc.",
        {1:"Construct the trefoil",3:"Left slide",5:"Right slide",7:"Cut the side-view word"}),
    "slide_planar_morse_word": ("Planar Morse word", "Rotate the trefoil closure and sweep its planar projection to read the colored Morse word.",
        {1:"Project and sweep the closure"}),
    "slide_side_insertion_cut": ("Side-view insertion cut", "Find a cut in a trefoil slide, separate its two halves and simplify while preserving the cut.",
        {1:"Find the cut",2:"Inspect the two halves",3:"Simplify the tangle"}),
    "tangle_enhancement": ("Tangle enhancement", "Simplify a marked peripheral diagram of 4₁ while retaining punctures, framing and boundary data.",
        {2:"Construct the figure-eight knot",4:"Compare six peripheral inputs",5:"Before and after enhancement",6:"Compare Morse words",8:"Fix the exterior",11:"Inspect the simplification record"}),
    "J_8_11": ("Colored Jones values for 8₁₁", "Evaluate the finite sum, compare it with stored Jones polynomials and apply the stored recurrence.",
        {0:"The finite-sum formula",1:"Compare the sum of differences",2:"Color one",3:"Color two",4:"Color three",5:"Color four",16:"Read the stored operator",17:"Apply the operator at color 14",18:"Residual on the stored sequence"}),
}
PICTURE_LABELS = {
    ("api_walkthrough",7): ["Standard diagram of 5₂","Jones plat of 5₂"],
    ("api_walkthrough",9): ["Longitude and two basis loops","Longitude plus meridian and two basis loops"],
    ("api_walkthrough",11): ["Longitude box net","Longitude-plus-meridian box net"],
    ("api_walkthrough",19): ["Enhanced longitude diagram of 8₁₁","Enhanced slope-one diagram of 8₁₁"],
    ("api_walkthrough",21): ["Longitude box net for 8₁₁","Slope-one box net for 8₁₁"],
}
PRIVATE = re.compile(r"/(?:Users|home|private/var|workspace)/[^\s'\"<>]+|[A-Za-z]:\\\\Users\\\\")
COLOR = re.compile("#[0-9a-fA-F]{6}$")


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, separators=(",",":")) + "\n")


def joined(value):
    return "".join(value or "")


def publishable(text):
    if PRIVATE.search(text):
        raise ValueError("A local path occurs in the publication subset")
    return text


def image_asset(image, stem, alt):
    image.thumbnail((1700,1800),Image.Resampling.LANCZOS)
    if image.mode not in ("RGB","RGBA"):
        image=image.convert("RGBA" if "transparency" in image.info else "RGB")
    path=OUT/(stem+".webp")
    image.save(path,format="WEBP",quality=91,method=4)
    return dict(type="image",src=ASSETS+path.name,alt=alt)


def svg_asset(raw, stem, alt):
    # Box nets use flat SVG primitives. Reject other element types and URI references.
    root=ET.fromstring(raw)
    for el in root.iter():
        tag=el.tag.split("}")[-1]
        if tag not in {"svg","g","path","rect","circle","line","polyline","polygon","text","tspan","ellipse"}:
            raise ValueError(f"Unexpected SVG element {tag}")
        for key,value in el.attrib.items():
            if key.startswith("on") or "href" in key.lower() or "url(" in value.lower() or "javascript:" in value.lower():
                raise ValueError("Unexpected SVG resource")
    path=OUT/(stem+".svg");path.write_text(publishable(raw))
    return dict(type="image",src=ASSETS+path.name,alt=alt)


def json_after(text, head):
    return json.JSONDecoder().raw_decode(text.split(head,1)[1].lstrip())[0]


def triple(v):
    if len(v)!=3 or not all(isinstance(n,(int,float)) and isfinite(n) for n in v):
        raise ValueError("Invalid 3D position")
    return [round(n,4) for n in v]


def scene_geometry(raw):
    shapes=[]
    for name in ("lines","surfaces"):
        for s in json_after(raw,"var "+name+" = "):
            if not COLOR.fullmatch(s["color"]):
                raise ValueError("Invalid scene color")
            frame=int(s.get("keyframe",-1));opacity=float(s.get("opacity",1))
            if name=="lines":
                pts=[triple(p) for p in s["points"]];indices=None
            else:
                pts=[triple([p[k] for k in "xyz"]) for p in s["vertices"]];indices=s["faces"]
                if not all(len(face)>=3 and all(type(i) is int and 0<=i<len(pts) for i in face) for face in indices):
                    raise ValueError("Invalid mesh")
            shapes.append([frame,s["color"],opacity,pts,indices])
    return shapes


SCENE = """<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>TITLE</title><style>*{box-sizing:border-box}body{margin:0;background:#fcfcfb;font:14px system-ui;color:#23302e;height:100vh;display:flex;flex-direction:column}canvas{flex:1;min-height:0;width:100%;touch-action:none;cursor:grab}canvas:focus-visible{outline:3px solid #298580;outline-offset:-4px}
footer{display:flex;align-items:center;justify-content:center;gap:.7em;padding:.5em;flex-wrap:wrap}button{color:inherit;background:white;border:1px solid #b4c6bd;border-radius:4px;padding:.3em .6em;cursor:pointer}input{max-width:35%;accent-color:#29786e}[hidden]{display:none}</style>
<canvas tabindex="0" aria-label="Rotate scene by dragging or using the arrow keys"></canvas>
<footer><span>Drag to rotate</span><button type="button" id="reset">Reset view</button><button type="button" id="play" hidden>Play</button><input id="frame" aria-label="Slide frame" type="range" min="0" value="0" hidden></footer>
<script>
const shapes=GEOMETRY, canvas=document.querySelector('canvas'), ctx=canvas.getContext('2d'), slider=document.querySelector('#frame'),play=document.querySelector('#play');
const limit=Math.max(...shapes.map(s=>s[0]));let az=.39, el=.46, handle=0;
const mn=[Infinity,Infinity,Infinity],mx=mn.map(()=>-Infinity);
for(const s of shapes)for(const p of s[3])for(let i=0;i<3;i++){mn[i]=Math.min(mn[i],p[i]);mx[i]=Math.max(mx[i],p[i])}
const center=mn.map((m,i)=>(mx[i]+m)/2), radius=Math.hypot(...mn.map((m,i)=>mx[i]-m))/2 || 1;
function draw(){
 const box=canvas.getBoundingClientRect();if(!box.width||!box.height)return;
 const ratio=Math.min(devicePixelRatio||1,2),w=box.width,h=box.height;
 canvas.width=Math.round(w*ratio);canvas.height=Math.round(h*ratio);ctx.scale(ratio,ratio);
 const c=Math.cos(az),s=Math.sin(az),v=Math.sin(el),u=Math.cos(el);
 const m=[c,-s*v,s*u,0,s,c*v,-c*u,0,0,u,v,0,0,0,0,1];
 for(let i=0;i<3;i++)m[12+i]=-center.reduce((sum,val,j)=>sum+val*m[4*j+i],0);
 const scale=Math.min(w,h*1.65)/radius/2.2, layers=[], active=Number(slider.value);
 for(const [frame,color,alpha,points,faces] of shapes){
   if(frame>=0 && frame!==active)continue;
   const pp=points.map(([x,y,z])=>[w/2+scale*(m[0]*x+m[4]*y+m[8]*z+m[12]),h/2-scale*(m[1]*x+m[5]*y+m[9]*z+m[13]),m[2]*x+m[6]*y+m[10]*z+m[14]]);
   if(faces){for(const f of faces){const a=f.map(i=>pp[i]);layers.push([a.reduce((sum,p)=>sum+p[2],0)/a.length,color,alpha,a,true])}}
   else for(let j=1;j<pp.length;j++)layers.push([(pp[j-1][2]+pp[j][2])/2,color,alpha,[pp[j-1],pp[j]],false]);
 }
 layers.sort((a,b)=>a[0]-b[0]);for(const [,color,alpha,pts,fill] of layers){
   ctx.globalAlpha=alpha;ctx.beginPath();ctx.moveTo(pts[0][0],pts[0][1]);for(const p of pts.slice(1))ctx.lineTo(p[0],p[1]);
   if(fill){ctx.closePath();ctx.fillStyle=color;ctx.fill();if(alpha>=.95){ctx.lineWidth=.45;ctx.strokeStyle=color;ctx.stroke()}}
   else{ctx.strokeStyle=color;ctx.lineWidth=1.15;ctx.stroke()}
 }
 if(parent!==window)parent.postMessage({type:'slide-camera',matrix:m,scale:[1,1,1],zoom:1,frustum:[-w/(2*scale),w/(2*scale),-h/(2*scale),h/(2*scale)]},'*');
}
let pointer;canvas.onpointerdown=e=>{pointer=[e.clientX,e.clientY];canvas.setPointerCapture(e.pointerId)};
canvas.onpointermove=e=>{if(pointer){az+=(e.clientX-pointer[0])*.009;el=Math.max(-1.54,Math.min(1.54,el-(e.clientY-pointer[1])*.009));pointer=[e.clientX,e.clientY];draw()}};
canvas.onpointerup=canvas.onpointercancel=()=>pointer=null;
canvas.onkeydown=e=>{if(!['ArrowLeft','ArrowRight','ArrowUp','ArrowDown'].includes(e.key))return;e.preventDefault();az+=e.key==='ArrowLeft'?-.1:e.key==='ArrowRight'?.1:0;el+=e.key==='ArrowUp'?.1:e.key==='ArrowDown'?-.1:0;draw()};
document.querySelector('#reset').onclick=()=>{az=.39;el=.46;draw()};
if(limit>0){slider.hidden=play.hidden=false;slider.max=limit;slider.oninput=draw;play.onclick=()=>{if(handle){clearInterval(handle);handle=0;play.textContent='Play'}else{play.textContent='Pause';handle=setInterval(()=>{slider.value=(Number(slider.value)+1)%(limit+1);draw()},130)}}}
addEventListener('message',e=>{if(e.source===parent&&e.data==='request-slide-camera')draw()});new ResizeObserver(draw).observe(canvas);draw();
</script></html>"""


def interactive(raw, stem, title, planar):
    raw=unescape(raw)
    if planar: raw=unescape(raw)
    geometry=scene_geometry(raw)
    data=json.dumps(geometry,separators=(",",":"))
    page=SCENE.replace("TITLE",escape(title)).replace("GEOMETRY",data)
    if planar:
        record=json_after(raw,"const record=")
        if record["schema"]!="jonesrec.slide-view.v1" or record["knot"]!="3_1":
            raise ValueError("Expected the recorded trefoil closure")
        for curve in record["curves"]:
            for point in curve:
                triple([float(Fraction(x)) for x in point])
        if not all(COLOR.fullmatch(v) for v in record["options"]["colors"].values()):
            raise ValueError("Invalid curve color")
        template=(ROOT/"jonesrec/slide_three_views.html").read_text()
        # The repository's planar sweep consumes only numeric camera matrices and curve data.
        template=template.replace('</style>','@media(max-width:560px){main{grid-template-columns:1fr;grid-template-rows:34% 36% 30%}section:first-child{grid-row:auto}section{padding:6px}}\n</style>')
        page=(template.replace("SLIDE_NAME","Left")
              .replace("RECORD_JSON",json.dumps(record).replace("<",r"\u003c"))
              .replace("SCENE_HTML",escape(page,quote=True)))
    path=OUT/(stem+".html");path.write_text(page)
    return dict(type="interactive",src=ASSETS+path.name,alt=title)

def saved_results(book, index, cell, title):
    result=[]
    for i,out in enumerate(cell.get("outputs",[])):
        mime=out.get("data",{})
        stem=f"{book}-{index}-{i}"
        labels=PICTURE_LABELS.get((book,index),[])
        label=labels[i] if i<len(labels) else title
        h=joined(mime.get("text/html")).strip()
        if "image/png" in mime:
            data=base64.b64decode(joined(mime["image/png"]),validate=False)
            result.append(image_asset(Image.open(BytesIO(data)),stem,label))
        elif h.startswith("<svg "):
            result.append(svg_asset(h,stem,label))
        elif h.startswith("<img "):
            m=re.search(r'src="data:image/(?:png|jpeg);base64,([A-Za-z0-9+/=\s]+)"',h)
            if m:
                result.append(image_asset(Image.open(BytesIO(base64.b64decode(m[1]))),stem,label))
        elif h.startswith("<iframe") and book in {"slide_planar_morse_word","trefoil_slide_animation","api_walkthrough"}:
            result.append(interactive(h,stem,title,book=="slide_planar_morse_word"))
        elif not h.startswith("<a download=") and out["output_type"]!="error":
            text=joined(mime.get("text/markdown") or mime.get("text/plain") or out.get("text")).strip()
            if text and not PRIVATE.search(text) and not text.startswith(("<IPython.","<Figure size","Graphics object")):
                item=dict(type="text",text=text)
                latex=joined(mime.get("text/latex")).strip()
                if latex and not PRIVATE.search(latex): item["latex"]=latex
                result.append(item)
    return result


def clean_download(doc):
    cells=[]
    for c in doc["cells"]:
        clean={k:c[k] for k in ("cell_type","source","id") if k in c}
        publishable(joined(clean.get("source")))
        clean["metadata"]={}
        if c["cell_type"]=="code":
            clean.update(execution_count=None,outputs=[])
        cells.append(clean)
    return {"nbformat":doc["nbformat"],"nbformat_minor":doc["nbformat_minor"],
            "metadata":{"kernelspec":doc["metadata"]["kernelspec"]},"cells":cells}


def fresh_examples(catalog):
    """Regenerate lightweight missing examples using an isolated artifact store."""
    from jonesrec import Knot, Tangle

    books={b['id']: b for b in catalog}
    def by_index(name):
        return {c['index']: c for c in books[name]['cells']}

    with TemporaryDirectory() as tmp:
        cache=Path(tmp)/'sample.sqlite'
        knot=Knot('3_1',operator_db=cache)
        cut=knot.slide_morse_word(view='side',side='left',timeout=45)
        shorter=Tangle.from_morse(cut['instructions'],database=cache).simplify(preserve_cut=True,timeout=45)
        by_cell=by_index('slide_side_insertion_cut')
        for i,v in [(1,(cut['projection'],cut['cut'],cut['block_loop_certificate'])),
                    (2,(cut['left'],cut['right'])),(3,(shorter.instructions,shorter.framing_shift))]:
            by_cell[i]['outputs']=[dict(type="text",text=pformat(v,width=80,sort_dicts=False))]
            by_cell[i]['note']="Evaluated with JonesRec for this edition."
        slide=by_index('trefoil_slide_animation')
        slide[7]['outputs']=[dict(type="text",text=f"{cut['left']} | {cut['right']}\n{cut['cut']}")]
        for i in (3,5):
            slide[i]['note']="The browser shows the saved slide geometry. The Sage notebook also provides the cut-plane recording overlay."

        # The older notebook calls .diagram() expecting a marked graph. Ask
        # for that graph explicitly in the current public API.
        knot=Knot('4_1',operator_db=cache)
        diagram=knot.longitude(1).diagram(enhanced=False,timeout=45)
        reduced=diagram.tangle().simplify(max_states=500,timeout=45).diagram
        gallery=books['tangle_enhancement']
        first=dict(index=2,title='Simplify the longitude',code=(
            'from jonesrec import Knot\n\nK = Knot("4_1")\n'
            'D = K.longitude(1).diagram(enhanced=False)\n'
            'R = D.tangle().simplify(max_states=500).diagram\n'
            'len(D.spec["order"]), len(R.spec["order"])'),
            outputs=[dict(type="text",text=repr((len(diagram.spec['order']),len(reduced.spec['order']))))],
            note="Updated for the current API. This example starts from the marked longitude with one basis loop. The companion download runs the examples shown here.")
        gallery['cells']=[first]
        for i,title,code,figures in [(5,"Before and after simplification","display(D.plot(), R.plot())",
                [(diagram.plot(),"Original marked longitude with one basis loop"),(reduced.plot(),"Simplified marked longitude")]),
                (6,"Compare the Morse words","D.morse().compare(R.morse()).plot()",[(diagram.morse().compare(reduced.morse()).plot(),"Original and simplified Morse words")])]:
            outputs=[]
            for j,(fig,alt) in enumerate(figures):
                buffer=BytesIO();fig.savefig(buffer,format="png",dpi=125);buffer.seek(0)
                outputs.append(image_asset(Image.open(buffer),f"tangle_enhancement-{i}-{j}",alt))
            gallery['cells'].append(dict(index=i,title=title,code=code,outputs=outputs))
        original = json.loads((OUT / gallery['filename']).read_text())
        edition = {**original, 'cells': []}
        for cell in gallery['cells']:
            i = cell['index']
            edition['cells'].extend([
                {'id': f'title-{i}', 'cell_type': 'markdown', 'metadata': {}, 'source': '## ' + cell['title']},
                {'id': f'example-{i}', 'cell_type': 'code', 'metadata': {}, 'execution_count': None,
                 'outputs': [], 'source': cell['code']},
            ])
        gallery['originalDownload'] = gallery['download']
        gallery['download'] = ASSETS + 'tangle_enhancement_current.ipynb'
        write_json(OUT / 'tangle_enhancement_current.ipynb', edition)
        intro=by_index('api_walkthrough')[3]
        intro['code']='from jonesrec import Knot\n\n'+intro['code']


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    catalog=[]
    for book,(title,desc,sections) in BOOKS.items():
        source=("" if book=="J_8_11" else "examples/")+book+".ipynb"
        doc=json.loads((ROOT/source).read_text())
        write_json(OUT/(book+".ipynb"),clean_download(doc))
        cells=[]
        for i,label in sections.items():
            cell=doc["cells"][i]
            assert cell["cell_type"]=="code",(book,i)
            cells.append(dict(index=i,title=label,code=publishable(joined(cell["source"])).strip(),
                              outputs=saved_results(book,i,cell,label)))
        catalog.append(dict(id=book,title=title,description=desc,filename=book+".ipynb",
                            source=source,download=ASSETS+book+".ipynb",cells=cells))
        print(book, len(cells), "cells",flush=True)
    fresh_examples(catalog)
    write_json(OUT/"catalog.json",catalog)


if __name__=="__main__":
    main()
