'use strict';
(() => {
  window.JRLeRecords = {};

  // The same six walls and two top flaps as sage_box_enclosure.
  const corners = [[1,0,0],[5,0,0],[5,2,0],[1,2,0],[1,0,1],[5,0,1],[5,2,1],[1,2,1]];
  const enclosure = [[0,1,2,3],[4,7,6,5],[0,4,5,1],[3,2,6,7],[0,3,7,4],[1,5,6,2]]
    .map(face=>face.map(i=>corners[i]))
    .concat([[0,1],[5,6]].map(([a,b])=>[[a,0,1],[b,0,1],[b,2,1],[a,2,1]]));

  function clipAt(polygon, level, side) {
    const kept=[];
    let a=polygon.at(-1);
    for(const b of polygon){
      const av=(a[1]-level)*side, bv=(b[1]-level)*side;
      if((av<0)!==(bv<0))kept.push([a[0]+av/(av-bv)*(b[0]-a[0]),level]);
      if(bv>=0)kept.push(b);
      a=b;
    }
    return kept;
  }

  function attachingDisk(frontier, fixed) {
    // The exported arcs already bound the remaining attaching disk. Unwrap
    // them on the box collar and cut the disk at its folds before projecting.
    const depth=2*(1-fixed[0][2]);
    const inset=1-depth;
    let previous;
    const polygon=frontier.concat(fixed).map(point=>{
      const [x,y,z]=point.map((v,i)=>(v-depth*[3,1,.5][i])/inset);
      const distances=[Math.abs(z-1),Math.abs(y-2),Math.abs(z),Math.abs(y)];
      const face=distances.indexOf(Math.min(...distances));
      let s=[y,3-z,5-y,5+z][face];
      if(previous!==undefined)s+=6*Math.round((previous-s)/6);
      previous=s;
      return [x,s];
    });
    const levels=polygon.map(p=>p[1]);
    const patches=[];
    for(let level=Math.floor(Math.min(...levels));level<Math.max(...levels);level++){
      const patch=clipAt(clipAt(polygon,level,1),level+1,-1);
      if(patch.length<3)continue;
      patches.push(patch.map(([x,s])=>{
        const k=(s%6+6)%6;
        const y=Math.min(2,Math.max(0,Math.min(k,5-k)));
        const z=Math.min(1,Math.max(0,3-k,k-5));
        return [inset*x+3*depth,inset*y+depth,inset*z+depth/2];
      }));
    }
    return patches;
  }

  // The notebook's three-panel view consumes an orthographic camera matrix.
  // This lightweight box scene publishes that same camera protocol.
  function scene(data) {
    const svg = document.querySelector('svg');
    const NS = svg.namespaceURI;
    const convert = p => p.map(x => {
      const [n,d=1]=String(x).split('/');
      return Number(n)/Number(d);
    });
    const curves = Object.fromEntries(Object.entries(data.views).map(([key,view])=>
      [key,view.curves[0].map(convert)]));
    const palette = data.views.left.options.colors;
    const frames = data.frames?.map(path=>path.map(convert));
    const connector = data.connector?.map(convert);
    const motions = frames && [
      {moving:frames, fixed:frames.at(-1), movingColor:palette.left, fixedColor:palette.right, name:'ℛ₀'},
      {moving:[frames.at(-1),...frames.slice(1,-1).reverse().map(path=>path.slice().reverse()),frames[0]],
        fixed:frames[0], movingColor:palette.right, fixedColor:palette.left, name:'ℒ₀'}
    ];
    for(const motion of motions??[])
      motion.disks=motion.moving.slice(0,-1).map(path=>attachingDisk(path,motion.fixed));
    const center=[3,1,.5];
    const initial = (frames ? [24,36] : [23,27]).map(degrees=>degrees*Math.PI/180);
    let [yaw,pitch]=initial;
    let zoom=1,active='longitude',productionCut=false,drag,elapsed=0,last=null,frame=0;
    const reducedMotion=matchMedia('(prefers-reduced-motion: reduce)');
    const reset=document.querySelector('#reset');
    let playing=frames&&!reducedMotion.matches;
    let cutLocked=false,cutMotion;
    let dirty=true;
    const dot=(a,b)=>a.reduce((sum,x,i)=>sum+x*b[i],0);
    const clamp=(x,min,max)=>Math.max(min,Math.min(x,max));

    function cutOffset(now) {
      if(!cutMotion||reducedMotion.matches)return [0,0];
      const time=Math.max(0,now-cutMotion.started);
      const ease=x=>x*x*(3-2*x);
      if(cutMotion.returnFrom){
        const remaining=1-ease(Math.min(time/550,1));
        return cutMotion.returnFrom.map(angle=>angle*remaining);
      }
      const phase=2*Math.PI*time/3600;
      const amount=ease(Math.min(time/650,1));
      const orbit=[.10*Math.sin(phase),.075*Math.sin(phase+Math.PI/4)];
      return orbit.map((angle,i)=>cutMotion.from[i]*(1-amount)+angle*amount);
    }

    function draw(now) {
      const [yawOffset,pitchOffset]=cutOffset(now);
      const viewYaw=yaw+yawOffset,viewPitch=clamp(pitch+pitchOffset,-1.52,1.52);
      const cy=Math.cos(viewYaw), sy=Math.sin(viewYaw), cp=Math.cos(viewPitch), sp=Math.sin(viewPitch);
      const right=[cy,sy,0], up=[-sy*sp,cy*sp,cp], depth=[sy*cp,-cy*cp,sp];
      const frustum=[-4,4,-2.25,2.25];
      const matrix=[...right.map((x,i)=>[x,up[i],depth[i],0]).flat(),
        -dot(right,center),-dot(up,center),-dot(depth,center),1];
      const unit=(frames?90:84)*zoom;
      frustum[0]=-320/(unit/zoom);frustum[1]=-frustum[0];
      frustum[2]=-154/(unit/zoom);frustum[3]=-frustum[2];
      const project=p=>[320+unit*(dot(right,p)+matrix[12]),154-unit*(dot(up,p)+matrix[13]),dot(depth,p)+matrix[14]];
      const layers=[];
      function face(vertices,color,opacity,outline,kind) {
        const points=vertices.map(project);
        layers.push({z:points.reduce((sum,p)=>sum+p[2],0)/points.length,tag:'polygon',
          attrs:{points:points.map(p=>p.slice(0,2).join(',')).join(' '),fill:color,
            'fill-opacity':opacity,stroke:outline??'none','stroke-width':.8,'data-layer':kind}});
      }
      function path(vertices,color,width,closed=false,kind) {
        const points=vertices.map(project);
        for(let i=0;i<points.length-1+Number(closed);i++){
          const a=points[i],b=points[(i+1)%points.length];
          layers.push({z:(a[2]+b[2])/2,tag:'line',attrs:{x1:a[0],y1:a[1],x2:b[0],y2:b[1],
            stroke:color,'stroke-width':width,'stroke-linecap':'round',...(kind && {'data-layer':kind})}});
        }
      }
      for(const wall of data.enclosure)face(wall,'#92b3d4',.10,'#8298af','box-wall');
      if(frames||active!=='longitude'||!data.longitudeDisplay)
        for(const x of [1,5])path([[x,1,0],[x,1,1]],palette.knot,2);
      if(frames) {
        const legDuration=2800, time=elapsed%(4*legDuration);
        const leg=Math.floor(time/legDuration);
        const undo=leg%2!==0;
        const motion=motions[Math.floor(leg/2)];
        const step=clamp((time%legDuration-450)/2100,0,1);
        const portion=undo?1-step:step;
        const progress=portion*portion*(3-2*portion);
        const index=Math.round(progress*(frames.length-1));
        const finished=index===frames.length-1;
        for(const patch of motion.disks[index] ?? [])face(patch,palette.ribbon,.36,null,'attaching-disk');
        path(motion.fixed,motion.fixedColor,2.8);
        path(connector,finished?motion.fixedColor:palette.connector,2.8);
        if(!finished)path(motion.moving[index],motion.movingColor,2.8);
        const status=portion===0?'Shared position':portion===1?motion.name:
          (undo?'Undoing slide to ':'Sliding to ')+motion.name;
        const output=document.querySelector('output');
        if(output.value!==status)output.value=status;
      } else {
        if(active==='longitude' && data.longitudeDisplay && !productionCut){
          const {knot,longitude,spacing}=data.longitudeDisplay;
          const width=Math.min(1.8,unit*spacing*.5);
          path(knot,'#223b5b',width,false,'knot');
          path(longitude,data.views.longitude.options.colors.longitude,width,false,'longitude');
        }else{
          path(curves[active],palette[active],1.8,true,'closure');
        }
      }
      svg.replaceChildren(...layers.sort((a,b)=>productionCut?b.z-a.z:a.z-b.z).map(({tag,attrs})=>{
        const el=document.createElementNS(NS,tag);
        for(const [key,value] of Object.entries(attrs))el.setAttribute(key,value);
        return el;
      }));
      if(!frames&&!cutLocked&&!cutMotion)
        parent.postMessage({type:'slide-camera',matrix,scale:[1,1,1],zoom,frustum,productionCut,curve:active},'*');
    }
    function tick(now) {
      frame=0;
      if(playing&&last!==null)elapsed+=now-last;
      last=playing?now:null;
      if(cutMotion?.returnFrom&&(now-cutMotion.started>=550||reducedMotion.matches)){
        cutMotion=null;
        reset.disabled=false;
        dirty=true;
      }
      if(dirty||playing||cutMotion)draw(now);
      dirty=false;
      if(playing||(cutMotion&&!reducedMotion.matches))frame=requestAnimationFrame(tick);
    }
    function schedule(){dirty=true;if(!frame)frame=requestAnimationFrame(tick);}
    function setCutLocked(state) {
      if(cutLocked===state)return;
      const now=performance.now();
      const offset=cutOffset(now);
      cutLocked=state;
      drag=null;
      cutMotion=reducedMotion.matches?null:state?{started:now,from:offset}:{started:now,returnFrom:offset};
      reset.disabled=state||Boolean(cutMotion);
      schedule();
    }
    function clearCutMotion() {
      cutLocked=false;
      cutMotion=null;
      reset.disabled=false;
    }
    reducedMotion.addEventListener('change',schedule);
    svg.addEventListener('pointerdown',e=>{
      if(cutLocked||cutMotion||drag||e.button!==0)return;
      drag={id:e.pointerId,x:e.clientX,y:e.clientY};
      svg.setPointerCapture(e.pointerId);
    });
    svg.addEventListener('pointermove',e=>{
      if(drag?.id!==e.pointerId)return;
      productionCut=false;
      yaw-=(e.clientX-drag.x)*.009;
      pitch=clamp(pitch+(e.clientY-drag.y)*.009,-1.52,1.52);
      drag.x=e.clientX;
      drag.y=e.clientY;
      schedule();
    });
    for(const event of ['pointerup','pointercancel','lostpointercapture'])
      svg.addEventListener(event,e=>{if(drag?.id===e.pointerId)drag=null;});
    svg.addEventListener('wheel',e=>{
      if(cutLocked||cutMotion)return;
      e.preventDefault();zoom=clamp(zoom*Math.exp(-e.deltaY*.001),.75,4);schedule();
    },{passive:false});
    svg.addEventListener('keydown',e=>{
      const directions={ArrowLeft:[.1,0],ArrowRight:[-.1,0],ArrowUp:[0,-.1],ArrowDown:[0,.1]};
      if(cutLocked||cutMotion||!directions[e.key])return;
      e.preventDefault();
      productionCut=false;
      yaw+=directions[e.key][0];
      pitch=clamp(pitch+directions[e.key][1],-1.52,1.52);
      schedule();
    });
    reset.onclick=()=>{[yaw,pitch]=initial;zoom=1;productionCut=false;schedule();};
    const play=document.querySelector('#play');
    if(frames){
      play.hidden=false;
      play.textContent=playing?'Pause':'Play';
      play.onclick=()=>{playing=!playing;last=null;play.textContent=playing?'Pause':'Play';schedule();};
    }
    addEventListener('message',({data:message,source})=>{
      if(source!==parent)return;
      if(message?.type==='le-cut-lock'&&!frames&&message.key===active)setCutLocked(message.locked===true);
      if(message?.type==='le-curve'&&Object.hasOwn(curves,message.key)){
        clearCutMotion();
        active=message.key;
        if(productionCut){[yaw,pitch]=initial;zoom=1;}
        productionCut=false;
        schedule();
      }
      if(message?.type==='le-insertion-view'&&Object.hasOwn(curves,message.key)){
        clearCutMotion();
        active=message.key;
        yaw=message.tangent===null?0:Math.atan2(-1,message.tangent);
        pitch=0;
        zoom=1;
        productionCut=true;
        schedule();
      }
      if(message==='request-slide-camera')schedule();
    });
    schedule();
  }

  function bindFullscreen(button, target) {
    let fallback=false;
    const active=()=>fallback||document.fullscreenElement===target;
    function update() {
      const expanded=active();
      const label=expanded?'Exit fullscreen':'Fullscreen';
      const arrows=expanded
        ? 'M3 3l6 6M4 9h5V4m12-1-6 6m0-5v5h5M3 21l6-6m-5 0h5v5m12 1-6-6m0 5v-5h5'
        : 'M9 9 3 3m0 5V3h5m7 6 6-6m-5 0h5v5M9 15l-6 6m0-5v5h5m7-6 6 6m-5 0h5v-5';
      button.innerHTML='<svg aria-hidden="true" width="20" height="20" viewBox="0 0 24 24"><path d="'+arrows+'" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"/></svg>';
      button.classList.add('fullscreen-control');
      button.setAttribute('aria-label',label);
      button.title=label;
      target.classList.toggle('le-expanded',expanded);
    }
    function exit() {
      if(fallback){
        fallback=false;
        parent.postMessage({type:'le-fullscreen',active:false},'*');
        update();
      }else if(document.fullscreenElement===target){
        document.exitFullscreen();
      }
    }
    button.onclick=async()=>{
      if(active()){exit();return;}
      try{
        await target.requestFullscreen();
      }catch{
        fallback=true;
        parent.postMessage({type:'le-fullscreen',active:true},'*');
        update();
      }
    };
    document.addEventListener('fullscreenchange',update);
    document.addEventListener('keydown',e=>{if(fallback&&e.key==='Escape'){e.preventDefault();exit();}});
    addEventListener('message',e=>{if(e.source===parent&&e.data==='le-exit-fullscreen')exit();});
    update();
    return exit;
  }

  function sceneDocument(record, animate) {
    const data={views:record.views,enclosure};
    if(animate)Object.assign(data,{frames:record.frames,connector:record.connector});
    else data.longitudeDisplay=record.longitudeDisplay;
    return `<!doctype html><meta charset="utf-8"><style>
body{margin:0;color:#24313c;font:14px system-ui;background:#f8fafb}
svg{display:block;width:100%;height:calc(100vh - 38px);min-height:170px;touch-action:none;cursor:grab}
svg:active{cursor:grabbing}nav{display:flex;align-items:center;flex-wrap:wrap;gap:6px 10px;padding:4px 10px}
html{height:100%;background:#f8fafb}body{display:flex;flex-direction:column;height:100%}svg{flex:1;height:auto;min-height:0}
button{font:inherit;border:1px solid #a9bbc7;padding:4px 8px;border-radius:4px;background:white;cursor:pointer}
button.fullscreen-control{padding:5px}
button.fullscreen-control svg{display:block;width:20px;height:20px;cursor:inherit}
</style><svg viewBox="0 0 640 308" tabindex="0" role="img" aria-label="Rotatable Lê box. Drag or use the arrow keys."></svg>
<nav><button id="reset">Reset view</button><button id="play" hidden></button>${animate?'<button id="fullscreen" type="button">Fullscreen</button>':''}<output></output></nav>
<script>${clipAt.toString()}\n${attachingDisk.toString()}\n(${scene.toString()})(${JSON.stringify(data).replace(/</g,'\\u003c')});
${animate?bindFullscreen.toString()+"\nbindFullscreen(document.querySelector('#fullscreen'),document.documentElement);":''}<\/script>`;
  }

  const escape = text => text.replace(/[&<>]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;'}[c]));
  function boxView(record, insertionCuts) {
    return window.JRLeTemplate
      .replace('SLIDE_NAME','λ in Lê’s box')
      .replace('/* ATLAS_FULLSCREEN_JS */',()=>bindFullscreen.toString())
      .replace('RECORD_JSON',()=>JSON.stringify({views:record.views,activeView:'longitude',insertionCuts}).replace(/</g,'\\u003c'))
      .replace('SCENE_HTML',()=>escape(sceneDocument(record,false)));
  }

  async function render(host, record, pair, tab, insertionCuts) {
    host.classList.add('le-explorer');
    const iframe=document.createElement('iframe');
    iframe.className=tab==='lebox'?'le-three-panel':'le-slide-loop';
    iframe.title=tab==='lebox'?'Lê’s box, projection, and Morse word':'Looped slides from the shared position to ℛ₀ and ℒ₀';
    iframe.setAttribute('sandbox','allow-scripts');
    iframe.allowFullscreen=true;
    iframe.srcdoc=tab==='lebox'?boxView(record,insertionCuts):sceneDocument(record,true);
    if(tab==='lebox'){
      host.classList.remove('sheet');
      host.replaceChildren(iframe);
      return;
    }
    host.classList.remove('sheet');
    const animation=document.createElement('section');
    animation.className='sheet';
    animation.append(iframe);
    const relations=document.createElement('div');
    relations.className='le-relations';
    const d=(pair[0]+1)/2;
    function math(tex) {
      const row=document.createElement('div');
      row.className='le-equation';
      katex.render(tex,row,{displayMode:true,throwOnError:true});
      relations.append(row);
    }
    math(String.raw`S_{${d}+k}=\left.(\langle\mathcal R_k\rangle-\langle\mathcal L_k\rangle)\right|_{\alpha'=\alpha}=0\quad(k\ge0),\qquad S_m=s_m\gamma^m+\sum_{i=0}^{m-1}s_{m,i}(\alpha)\gamma^i`);
    math(String.raw`s_m=\pm t^\ell,\qquad \widetilde s_{m,i}(\alpha):=s_{m,i}(\alpha)/s_m,\qquad \widetilde S_m:=\gamma^m+\sum_{i=0}^{m-1}\widetilde s_{m,i}(\alpha)\gamma^i=0\qquad(m\ge${d})`);
    host.replaceChildren(animation,relations);
    if(!record.relations.length){
      const note=document.createElement('p');
      note.className='jr-note';
      note.textContent='Expanded coefficients are unavailable in this atlas record.';
      relations.append(note);
      return;
    }
    const values=document.createElement('section');
    values.className='sheet';
    const table=document.createElement('table');
    table.className='jr-values';
    table.setAttribute('aria-label','Normalized slide relations');
    values.append(table);
    host.append(values);
    await JRObjects.renderExpressionRows(host,table,record.relations.map(([degree,terms])=>{
      const label = String.raw`\widetilde S_{${degree}}`;
      const tex = terms.join('');
      const code = tex.replace(/\\big[lr]/g,'').replace(/\\alpha/g,'alpha').replace(/\\gamma/g,'gam')
        .replace(/\^\{(-?\d+)\}/g,(_,n)=>n.startsWith('-')?'^('+n+')':'^'+n)
        .replace(/([0-9\)])(?=t|alpha|gam|\()/g,'$1*')
        .replace(/(t|alpha)(?=alpha|gam)/g,'$1*');
      return [label,terms,{type:'polynomial',name:'S'+degree,label,variables:['t','alpha','gam'],code,tex}];
    }));
  }
  addEventListener('message',e=>{
    const iframe=document.querySelector('#panel.le-explorer iframe');
    if(!iframe||e.source!==iframe.contentWindow)return;
    if(e.data?.type==='le-copy-word' && iframe.classList.contains('le-three-panel')){
      const {label,word}=e.data;
      const open=()=>JRCopy.open(label,()=>word);
      if(document.fullscreenElement) document.exitFullscreen().then(open,open);
      else open();
    }
    if(e.data?.type==='le-fullscreen')iframe.classList.toggle('le-fullscreen',e.data.active===true);
    if(e.data?.type==='le-layout-height'&&iframe.classList.contains('le-three-panel')
      &&Number.isSafeInteger(e.data.height)&&e.data.height>0){
      iframe.style.setProperty('--le-layout-height',e.data.height+'px');
    }
  });
  document.addEventListener('keydown',e=>{
    if(e.key==='Escape')document.querySelector('#panel .le-fullscreen')?.contentWindow.postMessage('le-exit-fullscreen','*');
  });
  window.JRLeExplorer={render};
})();
