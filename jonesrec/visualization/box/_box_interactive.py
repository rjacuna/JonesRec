"""Self-contained, offline Three.js viewer using Sage's bundled runtime."""
import copy
from jonesrec.visualization._colors import resolve_colors
from jonesrec._notebook import NotebookObject
import html
import json
from fractions import Fraction
from pathlib import Path


def sage_box_enclosure():
    """Native Sage faces, end flaps and outlines shared by the 3D box views."""
    from sage.all import line3d, polygon3d
    parts = []
    corners=[(1,0,0),(5,0,0),(5,2,0),(1,2,0),(1,0,1),(5,0,1),(5,2,1),(1,2,1)]
    faces=[[corners[i] for i in ids] for ids in
           ((0,1,2,3),(4,7,6,5),(0,4,5,1),(3,2,6,7),(0,3,7,4),(1,5,6,2))]
    faces.extend([[(lo,0,1),(hi,0,1),(hi,2,1),(lo,2,1)] for lo,hi in ((0,1),(5,6))])
    for face in faces:
        parts.append(polygon3d(face,color='#92b3d4',opacity=.10))
        parts.append(line3d(face+[face[0]],color='#8298af',thickness=1))
    return sum(parts)


def sage_pipe(points, color, radius):
    """Native Sage pipe with round joints, including the ends of open arcs."""
    from sage.all import line3d, sphere
    points = [tuple(p) for p in points]
    vertices = points[:-1] if points[0] == points[-1] else points
    return line3d(points, radius=radius, color=color) + sum(
        sphere(p, size=radius, color=color) for p in vertices)


class BoxModel(NotebookObject):
    def __init__(self,data,*,which='knot',context=True,colors=None):
        self._data=copy.deepcopy(data);self.which=which;self.context=context;self.colors=resolve_colors(colors)
    @property
    def data(self):return copy.deepcopy(self._data)
    def __repr__(self):return "Interactive Lê box (drag to rotate, scroll to zoom)"
    def _geometry(self):
        curves={name:[[float(Fraction(c)) for c in p] for p in points]
                for name,points in self._data['curves'].items()}
        display={'plat':curves['plat']+[curves['plat'][0]]}
        display_bases={};display_colors={}
        if 'segment_roles' in self._data:
            # The same exact vertices feed the connectivity compiler.
            spacing=float(Fraction(self._data['patches']['U']['radius']))
            for side in ('U','V'):
                display[side]=curves[side]+[curves[side][0]]
                display_bases[side]=display['plat']
                display_colors[side]=[int(self.colors[r][1:],16) for r in self._data['segment_roles'][side]]
        else:
            from jonesrec.visualization.box._box_stills import _projection_layout
            import numpy as np
            for side in ('U','V'):
                base,copy,zbase,zcopy,spacing,_,matrix=_projection_layout(self._data,side)
                display[side]=(np.array([[*p,z] for p,z in zip(copy,zcopy)])@matrix.T).tolist()
                display_bases[side]=(np.array([[*p,z] for p,z in zip(base,zbase)])@matrix.T).tolist()
        return {'display':display,'displayColors':display_colors,'displayBases':display_bases,'pipeRadius':min(.0055,spacing*.18),'curves':curves,'basis':[[[float(Fraction(c)) for c in p] for p in poly]
                   for poly in self._data['basis']],'which':self.which,'context':self.context}

    def html(self):
        from sage.features.threejs import Threejs
        library=Path(Threejs().absolute_filename()).read_text()
        payload=json.dumps(self._geometry())
        title=html.escape(self._data['knot']+' · Lê box')
        result='''<!doctype html><html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>'''+title+'''</title><style>
*{box-sizing:border-box}body{margin:0;background:#f5f7fb;color:#20354c;font:14px system-ui,sans-serif}
main{max-width:1300px;margin:auto;padding:18px}h1{font-size:23px;margin:0 0 14px}.bar{display:flex;flex-wrap:wrap;align-items:center;gap:12px;margin:10px 0}
label{display:flex;align-items:center;gap:6px}button,select{font:inherit;border:1px solid #c8d3df;border-radius:7px;background:white;padding:7px 12px;color:#20354c;cursor:pointer}
button:hover{background:#e6eef8}#stage{height:640px;min-height:300px;border:1px solid #ccd7e3;border-radius:12px;background:white;overflow:hidden;position:relative}canvas{display:block;width:100%;height:100%;touch-action:none}
.note{font-size:13px;color:#63758a}.swatch{display:inline-block;width:20px;height:3px;vertical-align:middle;margin:0 5px 3px 12px}.error{padding:20px;color:#9a321b}input[type=range]{width:100px}
@media(max-width:600px){main{padding:8px}#stage{height:430px}.bar{gap:8px}}</style></head><body><main>
<h1>'''+title+'''</h1><div class="bar"><label>Geometry <select id="geometry" aria-label="Geometry"><option value="knot">Knot</option><option value="U">Longitude — matrix U</option><option value="V">Longitude + meridian — matrix V</option><option value="both">Both insertions</option></select></label>
<label><input type="checkbox" id="knot" checked>Knot context</label><label><input type="checkbox" id="basis" checked>Basis loops γ</label><label><input type="checkbox" id="faces" checked>Box faces</label>
<label>Face opacity <input id="opacity" aria-label="Face opacity" type="range" min="0" max="40" value="10"></label>
<label><input type="checkbox" id="labels" checked>Face labels</label><label><input type="checkbox" id="spin">Auto rotate</label></div>
<div id="stage" aria-label="Interactive three-dimensional box"></div>
<div class="bar"><button id="reset">Reset view</button><button id="front">Front</button><button id="back">Back</button><button id="top">Top</button><button id="closeup">Closing strand</button><button id="shot">Save image</button>
<span class="note">Drag to rotate · scroll to zoom · right-drag to pan</span></div>
<div class="note"><span class="swatch" style="background:#223b5b"></span>Knot <span class="swatch" style="background:#c75b12"></span>Longitude <span class="swatch" style="background:#7440ac"></span>Longitude + meridian
<span class="swatch" style="background:#087f83"></span>Basis loop γ
<span id="status" style="margin-left:18px">Loading 3D model…</span></div></main><script>'''+library+'''</script><script>
const source='''+payload.replace('<','\\u003c')+''';
(()=>{const stage=document.getElementById('stage'),status=document.getElementById('status');
try{
const scene=new THREE.Scene();scene.background=new THREE.Color('#ffffff');
const camera=new THREE.OrthographicCamera(-4,4,1.8,-1.8,.00001,1000);camera.up.set(0,0,1);
const renderer=new THREE.WebGLRenderer({antialias:true,preserveDrawingBuffer:true});renderer.setPixelRatio(Math.min(window.devicePixelRatio||1,2));stage.appendChild(renderer.domElement);
const controls=new THREE.OrbitControls(camera,renderer.domElement);controls.target.set(3,1,.5);controls.enableDamping=true;controls.dampingFactor=.08;
scene.add(new THREE.AmbientLight(0xffffff,.85));const light=new THREE.DirectionalLight(0xffffff,.6);light.position.set(5,-4,10);scene.add(light);
const faceGroup=new THREE.Group(),wire=new THREE.Group(),labels=new THREE.Group();scene.add(faceGroup,wire,labels);
function label(text,p){const c=document.createElement('canvas');c.width=384;c.height=96;const ctx=c.getContext('2d');ctx.font='44px sans-serif';ctx.textAlign='center';ctx.fillStyle='#536b83';ctx.fillText(text,192,61);const sprite=new THREE.Sprite(new THREE.SpriteMaterial({map:new THREE.CanvasTexture(c),depthTest:false,transparent:true}));sprite.position.set(...p);sprite.scale.set(1.25,.31,1);labels.add(sprite);}
const corners=[[1,0,0],[5,0,0],[5,2,0],[1,2,0],[1,0,1],[5,0,1],[5,2,1],[1,2,1]];
const faces=[[0,1,2,3],[4,7,6,5],[0,4,5,1],[3,2,6,7],[0,3,7,4],[1,5,6,2]];
for(const ids of faces){const p=ids.map(i=>corners[i]),a=[];for(const i of [0,1,2,0,2,3])a.push(...p[i]);const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute(a,3));faceGroup.add(new THREE.Mesh(g,new THREE.MeshBasicMaterial({color:0x92b3d4,transparent:true,opacity:.10,side:THREE.DoubleSide,depthWrite:false})));}
for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){if(corners[i].filter((v,k)=>v!==corners[j][k]).length===1){const g=new THREE.BufferGeometry().setFromPoints([new THREE.Vector3(...corners[i]),new THREE.Vector3(...corners[j])]);wire.add(new THREE.Line(g,new THREE.LineBasicMaterial({color:0x8298af})));}}
label('Front',[3,-.25,-.1]);label('Back',[3,2.25,1.15]);label('Top',[3,1,1.3]);label('Left end',[.75,1,.5]);label('Right end',[5.25,1,.5]);
// The top end flaps are fixed rectangles in the assembled model.
for(const [lo,hi] of [[0,1],[5,6]]){
 const p=[[lo,0,1],[hi,0,1],[hi,2,1],[lo,2,1]],a=[];
 for(const i of [0,1,2,0,2,3])a.push(...p[i]);
 const g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute(a,3));
 faceGroup.add(new THREE.Mesh(g,new THREE.MeshBasicMaterial({color:0x92b3d4,transparent:true,opacity:.10,side:THREE.DoubleSide,depthWrite:false})));
 for(let i=0;i<4;i++)wire.add(new THREE.Line(new THREE.BufferGeometry().setFromPoints([p[i],p[(i+1)%4]].map(v=>new THREE.Vector3(...v))),new THREE.LineBasicMaterial({color:0x8298af})));
}
function pipe(points,color,radius=source.pipeRadius,segmentColors=null){
 const group=new THREE.Group(),material=new THREE.MeshPhongMaterial({color,shininess:45});
 const materials=segmentColors?segmentColors.map(c=>new THREE.MeshPhongMaterial({color:c,shininess:45})):null;
 const vertices=points.map(p=>new THREE.Vector3(...p));
 for(let i=0;i<vertices.length-1;i++){
  const a=vertices[i],b=vertices[i+1],delta=b.clone().sub(a),length=delta.length();
  if(length<1e-10)continue;
  const segment=new THREE.Mesh(new THREE.CylinderBufferGeometry(radius,radius,length,12),materials?materials[i]:material);
  segment.position.copy(a).add(b).multiplyScalar(.5);
  segment.quaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),delta.normalize());group.add(segment);
 }
 // Equal-radius round joins cover the ends of the straight pipe sections.
 const closed=vertices[0].distanceTo(vertices[vertices.length-1])<1e-10;
 for(let i=0;i<vertices.length-(closed?1:0);i++){
  const join=new THREE.Mesh(new THREE.SphereBufferGeometry(radius,12,8),materials?materials[Math.min(i,materials.length-1)]:material);join.position.copy(vertices[i]);group.add(join);
 }
 scene.add(group);return group;
}
const rawKnot=pipe(source.display.plat,0x223b5b),knotU=pipe(source.displayBases.U,0x223b5b),knotV=pipe(source.displayBases.V,0x223b5b);
const U=pipe(source.display.U,0xc75b12,source.pipeRadius,source.displayColors?.U),V=pipe(source.display.V,0x7440ac,source.pipeRadius,source.displayColors?.V);
// Keep the exact basis vertices; use the same pipe and join radius as every strand.
const basisPipes=source.basis.map(p=>pipe(p.concat([p[0]]),0x087f83,source.pipeRadius));
document.getElementById('basis').disabled=basisPipes.length===0;
const choose=document.getElementById('geometry'),showKnot=document.getElementById('knot');choose.value=source.which;showKnot.checked=source.context;
function update(){const selected=choose.value;rawKnot.visible=showKnot.checked&&selected==='knot';knotU.visible=showKnot.checked&&selected==='U';knotV.visible=showKnot.checked&&(selected==='V'||selected==='both');U.visible=selected==='U'||selected==='both';V.visible=selected==='V'||selected==='both';for(const p of basisPipes)p.visible=document.getElementById('basis').checked;faceGroup.visible=document.getElementById('faces').checked;labels.visible=document.getElementById('labels').checked;for(const m of faceGroup.children)m.material.opacity=Number(document.getElementById('opacity').value)/100;controls.autoRotate=document.getElementById('spin').checked;status.textContent='Ready';stage.dataset.ready='true';}
for(const id of ['geometry','knot','basis','faces','labels','opacity','spin'])document.getElementById(id).addEventListener('input',update);
function view(p){controls.target.set(3,1,.5);camera.zoom=1;camera.updateProjectionMatrix();camera.position.set(...p);controls.update();}
document.getElementById('reset').onclick=()=>view([6.482,-7.202,5.04]);document.getElementById('front').onclick=()=>view([3,-5,.5]);document.getElementById('back').onclick=()=>view([3,7,.5]);document.getElementById('top').onclick=()=>view([3,1,7]);
document.getElementById('closeup').onclick=()=>{controls.target.set(1,1,.5);camera.position.set(2,-.25,1);camera.zoom=4;camera.updateProjectionMatrix();controls.update();};
document.getElementById('shot').onclick=()=>{renderer.render(scene,camera);renderer.domElement.toBlob(blob=>{if(!blob)return;const a=document.createElement('a'),url=URL.createObjectURL(blob);a.download='le-box.png';a.href=url;document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),2000);});};
function resize(){renderer.setSize(stage.clientWidth,stage.clientHeight);const ratio=stage.clientWidth/stage.clientHeight;camera.left=-1.8*ratio;camera.right=1.8*ratio;camera.top=1.8;camera.bottom=-1.8;camera.updateProjectionMatrix();}new ResizeObserver(resize).observe(stage);resize();view([6.482,-7.202,5.04]);update();
function animate(){requestAnimationFrame(animate);controls.update();renderer.render(scene,camera);}animate();
}catch(e){stage.innerHTML='<div class="error">3D model could not start: '+String(e.message)+'</div>';status.textContent='3D unavailable';}})();
</script></body></html>'''
        for old,key in [('#223b5b','plat'),('#c75b12','U'),('#7440ac','V'),('#087f83','basis')]:
            result=result.replace(old,'__JR_HEX_'+key+'__').replace('0x'+old[1:],'__JR_INT_'+key+'__')
        for key,value in self.colors.items():
            result=result.replace('__JR_HEX_'+key+'__',value).replace('__JR_INT_'+key+'__','0x'+value[1:])
        return result
    def _repr_html_(self):
        return ('<iframe title="Interactive Lê box" style="width:100%;height:850px;border:0" sandbox="allow-scripts allow-downloads" srcdoc="'+html.escape(self.html(),quote=True)+'"></iframe>').encode("ascii","xmlcharrefreplace").decode("ascii")
    def sage(self):
        """Return a native Sage Graphics3d object with the same pipe geometry."""
        source=self._geometry();parts=[];radius=source['pipeRadius']
        def pipe(points,color):
            parts.append(sage_pipe(points,color,radius))
        sides=('U','V') if self.which=='both' else (() if self.which=='knot' else (self.which,))
        if self.context:
            base=source['displayBases'][sides[-1]] if sides else source['display']['plat']
            pipe(base,self.colors['plat'])
        for side in sides:pipe(source['display'][side],self.colors[side])
        for points in source['basis']:pipe(points+[points[0]],self.colors['basis'])
        parts.append(sage_box_enclosure())
        return sum(parts)

    def show(self, **options):
        """Display interactively in the current Sage/Jupyter cell."""
        settings=dict(viewer='threejs',frame=False,aspect_ratio=[1,1,1])
        settings.update(options)
        return self.sage().show(**settings)

    def _rich_repr_(self,display_manager,**kwargs):
        settings=dict(viewer='threejs',frame=False,aspect_ratio=[1,1,1])
        settings.update(kwargs)
        return self.sage()._rich_repr_(display_manager,**settings)
    def save(self,path):
        path=Path(path).expanduser()
        if path.suffix.lower() not in ('.html','.htm'):raise ValueError('Save the interactive model as .html.')
        path.write_text(self.html());return path
