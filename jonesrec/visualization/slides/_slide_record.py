"""Fixed cut overlay inside the native Sage Three.js animation."""
import html
import json


def recording_view(scene, record):
    from IPython.display import HTML
    page = scene._rich_repr_threejs(online=False, frame=False, projection='orthographic',
                                    aspect_ratio=[1,1,1], animation_controls=True,
                                    auto_play=False, loop=False, delay=15).html.get_str()
    payload = json.dumps(record, default=float).replace('<', r'\u003c')
    panel = """
<script>
const recording = PAYLOAD;
// Intersect the projected level plane with the box, including near side views.
const outline = new THREE.LineLoop(new THREE.BufferGeometry(),
                                   new THREE.LineBasicMaterial({color:0xe74222}));
const plane = new THREE.Mesh(new THREE.BufferGeometry(), new THREE.MeshBasicMaterial({
    color:0xed785a,transparent:true,opacity:.36,side:THREE.DoubleSide,depthWrite:false
}));
plane.geometry.setIndex([0,1,2,0,2,3]);
scene.add(plane,outline);
const markers = new THREE.Group();
scene.add(markers);
function readCamera() {
    return {position:camera.position.toArray(),target:controls.target.toArray(),
        up:camera.up.toArray(),quaternion:camera.quaternion.toArray(),zoom:camera.zoom,
        frustum:[camera.left,camera.right,camera.bottom,camera.top],aspect:Array.from(a),
        viewport:[renderer.domElement.width,renderer.domElement.height]};
}
const fixedCamera = readCamera();
function numberValue(raw) {
    const [n,d=1] = String(raw).split('/');
    return Number(n)/Number(d);
}
const paths = recording.curves.map(curve=>curve.map(p=>p.map(numberValue)));
function label(index) {
    const canvas=document.createElement('canvas');
    canvas.width=canvas.height=96;
    const ctx=canvas.getContext('2d');
    ctx.fillStyle='#fff';ctx.strokeStyle='#302322';ctx.lineWidth=4;
    ctx.beginPath();ctx.arc(48,48,42,0,2*Math.PI);ctx.fill();ctx.stroke();
    ctx.fillStyle='#302322';ctx.font='bold 50px sans-serif';
    ctx.textAlign='center';ctx.textBaseline='middle';ctx.fillText(String(index),48,50);
    const sprite=new THREE.Sprite(new THREE.SpriteMaterial({
        map:new THREE.CanvasTexture(canvas),depthTest:false,depthWrite:false
    }));
    sprite.scale.set(.155,.155,1);
    sprite.center.set(.5,-.15);
    sprite.renderOrder=4;
    const point=new THREE.Mesh(new THREE.SphereGeometry(.032,12,8),
        new THREE.MeshBasicMaterial({color:0xba2913}));
    point.add(sprite);
    return point;
}
function refreshCut() {
    const view=fixedCamera;
    const dir=view.position.map((p,i)=>(p-view.target[i])/view.aspect[i]);
    const h=.5;
    const slope=dir[2]/dir[1], shear=dir[0]/dir[1];
    let lo=0, hi=2;
    if (slope) {
        const bounds=[1-h/slope,1+(1-h)/slope].sort((x,y)=>x-y);
        lo=Math.max(lo,bounds[0]);hi=Math.min(hi,bounds[1]);
    }
    const visible=Number.isFinite(h) && Math.abs(dir[1])>Math.hypot(...dir)*1e-6 &&
        hi>lo && (slope!==0 || (h>=0 && h<=1));
    outline.visible=plane.visible=visible;
    let problem=visible ? '' : 'Rotate or choose a height inside the box.';
    const hits=[];
    if (visible) {
        const points=[[0,lo],[6,lo],[6,hi],[0,hi]].map(([x,y])=>
            new THREE.Vector3(a[0]*x,a[1]*y,a[2]*(h+slope*(y-1))));
        for (const obj of [outline,plane]) {
            obj.geometry.setFromPoints(points);
            obj.geometry.computeBoundingSphere();
        }
        // The compiler sweeps with two open puncture strands. At a regular
        // level its active edges are ordered by x - shear*(y - 1).
        if(h<=0 || h>=1) problem='Choose 0 < height < 1 to see both puncture intersections.';
        for(const x of [1,5]) hits.push([x,1,h]);
        for(const path of paths) {
            const heights=path.map(([x,y,z])=>z-slope*(y-1)-h);
            if(heights.some(z=>Math.abs(z)<1e-10)) problem='Cut meets a vertex. Adjust the height.';
            path.forEach((p,i)=>{
                const j=(i+1)%path.length, d=heights[i], e=heights[j];
                if((d<0)!==(e<0)) hits.push(p.map((v,k)=>v+d/(d-e)*(path[j][k]-v)));
            });
        }
        const horizontal=p=>p[0]-shear*(p[1]-1);
        hits.sort((p,q)=>horizontal(p)-horizontal(q));
        if(hits.some((p,i)=>i && Math.abs(horizontal(p)-horizontal(hits[i-1]))<1e-9))
            problem='Cut meets a projected crossing. Adjust the height.';
    }
    markers.visible=!problem;
    if(!problem) hits.forEach((p,i)=>{
        if(i===markers.children.length) markers.add(label(i+1));
        markers.children[i].position.set(...p.map((v,k)=>v*a[k]));
    });
    markers.children.forEach((m,i)=>m.visible=i<hits.length);
    renderer.render(scene,camera);
}
refreshCut();
// The sightline that specifies the fixed cut lies in the plane. Tilt only the
// inspection view toward the plane normal, keeping the orbit distance.
const offset=camera.position.clone().sub(controls.target);
const normal=new THREE.Vector3(0,-offset.z,offset.y).normalize();
if(normal.z<0) normal.negate();
const distance=offset.length(), angle=Math.PI/5;
offset.multiplyScalar(Math.cos(angle)).addScaledVector(normal,distance*Math.sin(angle));
camera.position.copy(controls.target).add(offset);
controls.update();
</script>""".replace('PAYLOAD', payload)
    page = page.replace('</body>', panel + '</body>')
    return HTML('<iframe title="Slide animation" sandbox="allow-scripts" '
                'style="width:100%;height:650px;border:0" srcdoc="' + html.escape(page, quote=True) + '"></iframe>')
