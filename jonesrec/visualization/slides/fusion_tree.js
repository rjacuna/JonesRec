/* Shared boundary diagrams for the browser atlas and Sage notebook. */
const JRMorseViews = (() => {
  const NS = 'http://www.w3.org/2000/svg';
  function element(tag, attrs, parent, value) {
    const node = document.createElementNS(NS, tag);
    for (const [key, val] of Object.entries(attrs)) node.setAttribute(key, val);
    if (value !== undefined) node.textContent = value;
    parent.append(node);
    return node;
  }
  const ink = color => color === 'γ' ? '#8d510d' : color === '1' ? '#be4b2a' : '#25496b';
  function draw(rows, host, boundary, {fused=false, cut=null}={}) {
    const max = Math.max(boundary.length, ...rows.map(r=>Math.max(r.before.length,r.after.length)));
    const spacing = fused ? 46 : 24;
    const width = Math.max(190,(max+2)*spacing), pitch = fused ? 65 : 27;
    const annotations = [];
    const svg = element('svg',{viewBox:'0 0 '+width+' '+(40+pitch*rows.length),role:'img','aria-label':fused?'Fusion diagram of the Morse word':'Colored Morse diagram'},host);
    if (fused) svg.style.maxWidth=width+'px';
    const xs = (i,n) => width/2+(i-(n-1)/2)*spacing;
    const paths = new Map();
    function stroke(d,color) {
      if (!paths.has(color)) paths.set(color, []);
      paths.get(color).push(d);
    }
    function labels(colors,y) {
      colors.forEach((color,i)=>element('text',{x:xs(i,colors.length),y,'text-anchor':'middle',fill:ink(color)},svg,color));
    }
    labels(rows[0]?.before ?? boundary,12);
    if (!rows.length) {
      boundary.forEach((color,i)=>stroke('M'+xs(i,boundary.length)+' 16 v14',color));
    }
    for (const [i,{before,after,kind,sign,position:p,count}] of rows.entries()) {
      const y=20+pitch*i, z=y+pitch;
      const mid=(y+z)/2;
      const label=(x,y,text)=>annotations.push([x,y,text]);
      const from=j=>xs(j,before.length), to=j=>xs(j,after.length);
      const line=(j,k,color)=>stroke('M'+from(j)+' '+y+' L'+to(k)+' '+z,color);
      before.forEach((color,j)=>{
        if ((kind==='cap'||kind==='crossing') && (j===p||j===p+1)) return;
        const k=j+(kind==='cup' && j>=p ? 2 : kind==='cap' && j>=p+2 ? -2 : 0);
        line(j,k,color);
      });
      if (fused && kind==='block_loop') {
        const a=from(p)-spacing*.32, b=from(p+count-1)+spacing*.32;
        const span=b-a;
        stroke('M'+a+' '+mid+' a'+span/2+' 10 0 1 0 '+span+' 0 a'+span/2+' 10 0 1 0 '+(-span)+' 0','γ');
        label(b+4,mid-5,'γ');
      } else if (fused && kind==='crossing') {
        const channelX=(from(p)+from(p+1)+to(p)+to(p+1))/4;
        const join=y+pitch*.30, split=y+pitch*.70;
        for (const j of [p,p+1]) {
          stroke('M'+from(j)+' '+y+' L'+channelX+' '+join,before[j]);
          stroke('M'+channelX+' '+split+' L'+to(j)+' '+z,after[j]);
        }
        stroke('M'+channelX+' '+join+' V'+split,'e');
        label(channelX+4,mid-4,'e, '+(sign<0?'R⁻¹':'R'));
      } else if (fused && (kind==='cup'||kind==='cap')) {
        const growing=kind==='cup', at=growing?to:from, level=growing?z:y;
        const x=(at(p)+at(p+1))/2, tip=mid+(growing?3:-3);
        for(const j of [p,p+1])
          stroke('M'+x+' '+tip+' L'+at(j)+' '+level,(growing?after:before)[j]);
        stroke('M'+x+' '+tip+' v'+(growing?-12:12),'0');
        label(x+5,tip+(growing?-8:14),'0');
      } else if (kind==='cup'||kind==='cap') {
        const growing=kind==='cup', a=growing?to(p):from(p), b=growing?to(p+1):from(p+1);
        const level=growing?z:y, tip=growing?y+5:z-5;
        stroke('M'+a+' '+level+' C'+a+' '+tip+' '+b+' '+tip+' '+b+' '+level,(growing?after:before)[p]);
      } else if (kind==='crossing') {
        const over=sign>0?p:p+1, under=2*p+1-over;
        const a=from(under), b=to(over);
        const at=t=>[a+t*(b-a),y+t*pitch].join(' ');
        stroke('M'+at(0)+' L'+at(.34)+' M'+at(.66)+' L'+at(1),before[under]);
        line(over,under,before[over]);
      }
    }
    for (const [color, commands] of paths) {
      element('path',{d:commands.join(' '),fill:'none',stroke:ink(color),'stroke-width':2,'stroke-linecap':'round'},svg);
    }
    if (fused && cut!==null) {
      const y=20+pitch*cut;
      element('path',{d:'M2 '+y+' H'+(width-2),stroke:'#ae452d','stroke-dasharray':'4 4'},svg);
    }
    for (const [x,y,text] of annotations) {
      element('text',{x,y,fill:'#24313c','font-size':11},svg,text);
    }
    labels(rows.at(-1)?.after ?? boundary,36+pitch*rows.length);
  }
  const fusion = (rows,host,boundary,cut) => draw(rows,host,boundary,{fused:true,cut});
  const morse = (rows,host,boundary) => draw(rows,host,boundary);
  return {fusion,morse};
})();
