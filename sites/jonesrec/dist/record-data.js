/* JonesRec knot and manifold catalog. Both transports carry identical deflate data. */
window.JRRecords = (() => {
  const base = new URL('assets/records/', document.currentScript.src);
  const cache = new Map(), waiting = new Map(), indexes = new Map();
  let manifest, smallIDs, smallHT, aliases;
  const sourceFile = new URL('SOURCES.txt', base).href;
  const normalize = value => String(value ?? '').toLowerCase().replace(/[‐‑‒–—−]/g,'-').replace(/[\s_-]+/g,'');
  const htmlData = svg => 'data:image/svg+xml;charset=utf-8,' + encodeURIComponent(svg);

  const scriptArchive = base.protocol === 'file:' || Boolean(document.querySelector('meta[name="jr-script-archive"]'));

  function accept(key, encoded) { waiting.get(key)?.(encoded); }

  async function compressedStream(key) {
    if (!scriptArchive) {
      const response = await fetch(new URL(key + '.bin', base));
      if (!response.ok) throw new Error('Unable to load catalog data: ' + key);
      return response.body;
    }
    const encoded = await new Promise((resolve,reject) => {
      const tag = document.createElement('script');
      waiting.set(key,resolve);
      tag.onload = () => { waiting.delete(key); tag.remove(); };
      tag.onerror = () => {
        waiting.delete(key); tag.remove(); reject(new Error('Unable to load catalog data: ' + key));
      };
      tag.src = new URL(key+'.js',base);
      document.head.appendChild(tag);
    });
    const bytes = Uint8Array.from(atob(encoded), ch => ch.charCodeAt(0));
    return new Blob([bytes]).stream();
  }

  function shard(key) {
    if (cache.has(key)) return cache.get(key);
    const work = compressedStream(key).then(async stream => {
      const response = new Response(stream.pipeThrough(new DecompressionStream('deflate')));
      return /^p\d+[an]-/.test(key) ? new Uint8Array(await response.arrayBuffer()) : response.json();
    }).catch(err => { cache.delete(key); throw err; });
    cache.set(key,work);
    // Larger sessions should not retain every detail shard ever viewed.
    if (cache.size > 24) {
      const old = [...cache.keys()].find(k => k !== 'catalog' && !k.endsWith('-names') && k !== key);
      if (old) cache.delete(old);
    }
    return work;
  }
  async function load() {
    if (!manifest) {
      manifest = await shard('catalog');
      smallIDs = new Map(manifest.small.map(k => [normalize(k[0]),k]));
      smallHT = new Map(manifest.small.map(k => [normalize(k[1]),k]));
      aliases = new Map();
      for (const [id, names] of Object.entries(manifest.aliases)) {
        for (const name of names) aliases.set(normalize(name),id);
      }
    }
    return manifest;
  }
  function knotSummary(id) {
    const small = smallIDs.get(normalize(id)) || smallHT.get(normalize(id));
    if (small) {
      const [name,ht,crossings,alternating] = small;
      return {id:name,name,ht,crossings,alternating,collection:'knots',
        aliases:[...(name === ht ? [] : [ht]),...(manifest.aliases[name] || [])]};
    }
    const match = normalize(id).match(/^k?(\d+)([an])(\d+)$/);
    if (!match) return null;
    const n=Number(match[1]), rank=Number(match[3]), a=match[2];
    const group=manifest.groups.find(g => g[0] === n && g[1] === a);
    if (!group || !rank || rank>group[2]) return null;
    const ht='K'+n+a+rank;
    if (smallHT.has(normalize(ht))) return knotSummary(ht);
    return {id:ht,name:ht,ht,crossings:n,alternating:a==='a',collection:'knots',
      aliases:manifest.aliases[ht] || []};
  }
  const collectionLabel = id => manifest.collections.find(c => c.id===id)?.label || id;
  function censusSummary(collection,name) {
    const ht=name.match(/^L(\d+)([an])\d+$/), rolfsen=collection==='link_exteriors' && name.match(/^(\d+)(?:\^\d+)?_/);
    return {id:collection+':'+name,name,collection,aliases:[],crossings:ht ? +ht[1] : rolfsen ? +rolfsen[1] : null,
      alternating:ht ? ht[2]==='a' : null};
  }
  async function censusIndex(collection) {
    if (!indexes.has(collection)) indexes.set(collection,shard(collection+'-names').then(names => {
      const positions = new Map(names.map((name,i) => [name.toLowerCase(),i]));
      return {names,positions};
    }).catch(e => { indexes.delete(collection);throw e; }));
    return indexes.get(collection);
  }
  function selected(k, filters) {
    const cr=filters.crossings, alt=filters.alternating;
    return (cr==null || cr==='' || Number(cr)===k.crossings) &&
      (alt==null || alt==='' || (alt===true || ['true','yes','alternating'].includes(String(alt).toLowerCase()))===k.alternating);
  }
  // Enumerate the contiguous rank intervals selected by a numeric prefix.
  // This also gives an exact hit count without materializing all 1.7M knot names.
  function rankIntervals(prefix, count) {
    if (!prefix) return [[1,count]];
    if (!/^[1-9]\d*$/.test(prefix)) return [];
    const ranges=[];
    for (let k=1;Number(prefix)*k<=count;k*=10) {
      ranges.push([Number(prefix)*k,Math.min(count,(Number(prefix)+1)*k-1)]);
    }
    return ranges;
  }
  async function search(query='',filters={}) {
    await load();
    const raw=String(query).trim(), q=normalize(raw), term=q.replace(/^k(?=\d)/,'');
    const collection=filters.collection || 'knots', offset=Math.max(0,Math.floor(filters.offset || 0));
    const limit=Math.max(0,Math.min(10000,Math.floor(filters.limit ?? 50))), results=[];
    const stop=offset+limit, included=new Set();
    let total=0;
    function push(summary) {
      if (total>=offset && total<stop) results.push(summary);
      total++;
    }
    if (collection==='knots' || collection==='all') {
      for (const [name] of manifest.small) {
        const row=knotSummary(name);
        if (selected(row,filters) && [row.name,...row.aliases].some(s => normalize(s).includes(q) ||
            (term && normalize(s).replace(/^k/,'')===term))) push(row);
      }
      if (q) {
        for (const [name,synonyms] of Object.entries(manifest.aliases)) {
          if (!name.startsWith('K') || !synonyms.some(s => normalize(s).includes(q))) continue;
          const row=knotSummary(name);
          if (row && selected(row,filters)) { included.add(row.id); push(row); }
        }
      }
      for (const [crossings,kind,count] of manifest.groups) {
        if (crossings<=10 || !selected({crossings,alternating:kind==='a'},filters)) continue;
        const p=String(crossings)+kind;
        let suffix='';
        if (term && term!=='k' && !p.startsWith(term)) {
          if (!term.startsWith(p)) continue;
          suffix=term.slice(p.length);
        }
        for (const [a,b] of rankIntervals(suffix,count)) {
          // Alias matches can coincide only for a search containing a census alias.
          const duplicates=[...included].map(s => s.match(/^K(\d+[an])(\d+)$/))
            .filter(m => m && m[1]===p && +m[2]>=a && +m[2]<=b).map(m=>+m[2]).sort((x,y)=>x-y);
          let start=a;
          for (const cut of [...duplicates,b+1]) {
            const size=cut-start, lower=Math.max(start,start+offset-total), upper=Math.min(cut,start+stop-total);
            for (let i=lower;i<upper;i++) results.push(knotSummary('K'+p+i));
            total+=size; start=cut+1;
          }
        }
      }
    }
    for (const c of manifest.collections) {
      if (c.id==='knots' || (collection!=='all' && c.id!==collection)) continue;
      const hasFilters=filters.crossings!=null && filters.crossings!=='' || filters.alternating!=null && filters.alternating!=='';
      if (!q && !hasFilters && (total>=stop || total+c.count<=offset)) { total+=c.count; continue; }
      const {names}=await censusIndex(c.id);
      if (!q && !hasFilters) {
        for (const name of names.slice(Math.max(0,offset-total),Math.max(0,stop-total))) results.push(censusSummary(c.id,name));
        total+=names.length;
      } else {
        for (const name of names) {
          if (!normalize(name).includes(q)) continue;
          const row=censusSummary(c.id,name);
          if (selected(row,filters)) push(row);
        }
      }
    }
    return {results,total};
  }

  function unpackProjection(bytes,row,crossings,alternating) {
    const width=alternating?8:10, start=width*row,signStart=start+Math.ceil(crossings/2);
    return Array.from({length:crossings},(_,j) => {
      const byte=bytes[start+(j>>1)], nibble=(byte>>(j%2?0:4)) & 15;
      const pos=alternating || (bytes[signStart+(j>>3)] & (128>>(j%8)));
      return 2*(nibble || 16)*(pos?1:-1);
    });
  }
  function alphaDT(code) {
    const [alpha,flips]=code.split('.'), numbers=[...alpha].map(c=>c.charCodeAt(0)-(c>'Z'?96:64));
    const nc=numbers[1], lengths=numbers.slice(2,2+nc), raw=alpha.slice(2+nc), parts=[];
    let i=0;
    for (const n of lengths) {
      parts.push([...raw.slice(i,i+n)].map(ch => 2*(ch>'Z'?ch.charCodeAt(0)-96:64-ch.charCodeAt(0))));
      i+=n;
    }
    return {parts,flips};
  }
  function facesOf(pd) {
    const opp=new Int16Array(4*pd.length), labels=new Map();
    pd.forEach((row,i) => row.forEach((edge,j) => {
      const a=i*4+j,b=labels.get(edge);
      if (b===undefined) labels.set(edge,a);
      else { opp[a]=b; opp[b]=a; }
    }));
    const faces=[],seen=new Uint8Array(opp.length);
    for (let i=0;i<opp.length;i++) {
      if (seen[i]) continue;
      const face=[]; let p=i;
      do { seen[p]=1; face.push(p);const t=opp[p];p=(t&~3)+((t+1)&3); } while (!seen[p]);
      faces.push(face);
    }
    return faces;
  }
  // Produce the PD rotation system of the signed DT projection. SnapPy's SQL
  // tables provide vertex flips. The packed HTW table stores only the traversal.
  // For those small (<=16-crossing) projections try local rotations until the
  // Euler characteristic is two, fixing the first crossing as Spherogram does.
  function projection(parts, givenFlips) {
    let end=0;
    const preceding=[];
    for (const part of parts) {
      const start=end+1;end+=part.length*2;
      for (let j=start;j<=end;j++) preceding[j]=j===start?end:j-1;
    }
    const code=parts.flat(), n=code.length;
    function row(i,flip) {
      const odd=2*i+1,even=Math.abs(code[i]),lo=Math.min(odd,even),hi=Math.max(odd,even);
      const e=flip ? [lo,preceding[hi],preceding[lo],hi] : [preceding[lo],preceding[hi],lo,hi];
      const under=preceding[code[i]>0?even:odd],k=e.indexOf(under);
      return e.slice(k).concat(e.slice(0,k));
    }
    const choices=code.map((v,i)=>[row(i,0),row(i,1)]);
    if (givenFlips) return choices.map((r,i) => r[Number(givenFlips[i])]);
    const candidate=choices.map(r=>r[0]), twin=new Int16Array(4*n), ends=new Int16Array(2*n+1);
    ends.fill(-1);
    candidate.forEach((r,i)=>r.forEach((v,j)=>{
      const x=4*i+j,y=ends[v]; if(y<0) ends[v]=x;else {twin[x]=y;twin[y]=x;}
    }));
    const visits=new Uint32Array(4*n);
    // The first slot in each PD tuple is fixed, so swapping rotations reverses
    // the local cyclic order. Compute faces on fixed darts to avoid allocating
    // partial diagrams in the search loop.
    const first=code[0]<0?1:0;
    for (let mask=first;mask<2**n;mask+=2) {
      let faceCount=0; const stamp=mask+1;
      for(let x=0;x<twin.length;x++) {
        if(visits[x]===stamp) continue;
        let z=x; faceCount++;
        do {
          visits[z]=stamp;
          const t=twin[z], backwards=(mask>>(t>>2)) & 1;
          z=(t&~3)+((t+(backwards?3:1))&3);
        } while(visits[z]!==stamp);
      }
      if(faceCount===n+2) return choices.map((r,i)=>r[(mask>>i)&1]);
    }
    return null;
  }

  // Native Spherogram/PLink grid coordinates. Round the turns while retaining
  // each straight crossing neighborhood and the under-arrow specified by PLink.
  function drawGrid(encoded) {
    const data=Uint8Array.from(atob(encoded),ch=>ch.charCodeAt(0)), n=data[0];
    const starts=[],ends=[],previous=[],gaps=Array.from({length:n},()=>[]);
    for(let i=0;i<n;i++) {
      const j=2+3*i;
      starts.push([data[j],data[j+1]]);ends.push(data[j+2]);previous[ends[i]]=i;
    }
    for(let k=2+3*n;k<data.length;k+=2) {
      const a=data[k],b=data[k+1],p=starts[a],q=starts[ends[a]],over=starts[b];
      gaps[a].push(Math.abs((p[0]===q[0]?over[1]-p[1]:over[0]-p[0])));
    }
    const paths=[],round=.37,clear=.35;
    function point(p,v,t){return [p[0]+t*v[0],p[1]+t*v[1]].map(s=>+s.toFixed(3)).join(' ');}
    const dir=(a,b)=>[Math.sign(b[0]-a[0]),Math.sign(b[1]-a[1])];
    for(let i=0;i<n;i++){
      const p=starts[i],q=starts[ends[i]],v=dir(p,q),toPrev=dir(p,starts[previous[i]]);
      paths.push('M'+point(p,toPrev,round)+' Q'+p.join(' ')+' '+point(p,v,round));
      const len=Math.abs(q[0]-p[0])+Math.abs(q[1]-p[1]);
      let from=round;
      for(const pos of gaps[i].sort((a,b)=>a-b)){
        paths.push('M'+point(p,v,from)+' L'+point(p,v,pos-clear));
        from=pos+clear;
      }
      paths.push('M'+point(p,v,from)+' L'+point(p,v,len-round));
    }
    const minX=Math.min(...starts.map(p=>p[0]))-.65,minY=Math.min(...starts.map(p=>p[1]))-.65;
    const w=Math.max(...starts.map(p=>p[0]))-minX+.65,h=Math.max(...starts.map(p=>p[1]))-minY+.65;
    return htmlData('<svg xmlns="http://www.w3.org/2000/svg" viewBox="'+[minX,minY,w,h].join(' ')+'"><path d="'+paths.join(' ')+'" fill="none" stroke="#245952" stroke-width=".20" stroke-linecap="round" stroke-linejoin="round"/></svg>');
  }

  // Tutte's barycentric embedding of the planar diagram subdivision. Keep the
  // outer face convex. Each original edge has its own midpoint, including the
  // parallel edges common in twist regions.
  function drawDiagram(pd) {
    if (!pd) return null;
    if (!pd.length) return htmlData('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 200 180"><circle cx="100" cy="90" r="66" fill="none" stroke="#235c54" stroke-width="4"/></svg>');
    const faces=facesOf(pd), n=pd.length, edgeID=new Map(),adj=[];
    if (faces.length!==n+2) return null;
    function vertex() { adj.push(new Set());return adj.length-1; }
    function join(a,b){adj[a].add(b);adj[b].add(a);}
    for(let i=0;i<n;i++) vertex();
    for(let i=0;i<n;i++) for(const edge of pd[i]) {
      if (!edgeID.has(edge)) edgeID.set(edge,vertex());
      join(i,edgeID.get(edge));
    }
    const outer=faces.reduce((longest,f)=>f.length>longest.length?f:longest);
    const ring = face => face.flatMap(d=>[d>>2,edgeID.get(pd[d>>2][d&3])]);
    const boundary=ring(outer);
    for(const f of faces) {
      if (f===outer) continue;
      const center=vertex();
      for(const v of ring(f)) join(center,v);
    }
    const xy=adj.map(()=>[0,0]);
    const fixed=new Set(boundary), internal=xy.map((_,i)=>i).filter(v=>!fixed.has(v));
    boundary.forEach((v,i)=>{
      const theta=2*Math.PI*i/boundary.length;
      xy[v]=[Math.cos(theta)*94,-Math.sin(theta)*79];
    });
    // Directly solve the positive definite Dirichlet system for both coordinates.
    const loc=new Map(internal.map((v,i)=>[v,i])), m=internal.length;
    const a=internal.map((v,i)=>{
      const row=new Float64Array(m+2);row[i]=adj[v].size;
      for(const u of adj[v]) {
        if(loc.has(u)) row[loc.get(u)]--;
        else {row[m]+=xy[u][0];row[m+1]+=xy[u][1];}
      }
      return row;
    });
    for(let i=0;i<m;i++) {
      for(let j=i+1;j<m;j++) {
        if(!a[j][i]) continue;
        const mul=a[j][i]/a[i][i];
        for(let k=i;k<m+2;k++) a[j][k]-=mul*a[i][k];
      }
    }
    for(let i=m-1;i>=0;i--) for(let axis=0;axis<2;axis++){
      let v=a[i][m+axis];
      for(let j=i+1;j<m;j++)v-=a[i][j]*xy[internal[j]][axis];
      xy[internal[i]][axis]=v/a[i][i];
    }
    // Round bends inside disjoint neighborhoods of the original vertices.
    // At each crossing, opposite half-edges share a tangent. Shorten the
    // underpass on both sides while leaving the overpass continuous.
    const edges=[],contacts=new Map();
    for(let i=0;i<n;i++) for(let j=0;j<4;j++){
      const tag=pd[i][j],entry={v:i,j,mid:edgeID.get(tag)};
      edges.push(entry);if(!contacts.has(tag))contacts.set(tag,[]);contacts.get(tag).push(entry);
    }
    const distance=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
    const blend=(p,q,t)=>[p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])];
    const along=(p,t,r)=>[p[0]+r*t[0],p[1]+r*t[1]];
    const unit=(a,b)=>{const d=distance(a,b)||1;return [(b[0]-a[0])/d,(b[1]-a[1])/d];};
    const fmt=p=>p.map(x=>x.toFixed(3)).join(' ');
    const radius=xy.map((v,index)=>{
      let nearest=Infinity;
      for(const {v:i,mid:j} of edges){
        const p=xy[i],q=xy[j];
        if(index===i || index===j){nearest=Math.min(nearest,distance(p,q));continue;}
        const len=distance(p,q);
        if(len){
          const t=Math.max(0,Math.min(1,((v[0]-p[0])*(q[0]-p[0])+(v[1]-p[1])*(q[1]-p[1]))/(len*len)));
          nearest=Math.min(nearest,distance(v,blend(p,q,t)));
        }
      }
      return .42*nearest;
    });
    const path=[],weight=Math.max(.6,Math.min(2.5,...radius.slice(0,n).map(r=>r*.65)));
    for(const {v,j,mid} of edges){
      const p=xy[v],m=xy[mid],toward=unit(p,m),opposite=unit(xy[edgeID.get(pd[v][(j+2)%4])],p);
      const tangent=unit([0,0],[toward[0]+opposite[0],toward[1]+opposite[1]]);
      const r=radius[v],gap=j%2===0?Math.min(r*.70,Math.max(weight*1.35,r*.30)):0;
      const trim=along(p,tangent,gap),turn=along(p,toward,r);
      path.push('M'+fmt(trim)+' C'+fmt(along(p,tangent,gap+(r-gap)*.42))+' '+
        fmt(along(p,toward,r*.80))+' '+fmt(turn)+' L'+fmt(along(m,toward,-radius[mid])));
    }
    for(const [tag,[a,b]] of contacts) {
      const mid=edgeID.get(tag),p=xy[mid],r=radius[mid];
      path.push('M'+fmt(along(p,unit(p,xy[a.v]),r))+' Q'+fmt(p)+' '+fmt(along(p,unit(p,xy[b.v]),r)));
    }
    return htmlData('<svg xmlns="http://www.w3.org/2000/svg" viewBox="-102 -87 204 174"><path d="'+path.join(' ')+'" fill="none" stroke="#245952" stroke-width="'+weight+'" stroke-linecap="round" stroke-linejoin="round"/></svg>');
  }

  async function detail(id) {
    await load();
    const input=String(id), colon=input.indexOf(':');
    let row,summary,packedDT;
    if (colon>=0) {
      const group=input.slice(0,colon), name=input.slice(colon+1);
      if(!manifest.collections.some(c=>c.id===group && group!=='knots'))return null;
      const ix=await censusIndex(group), pos=ix.positions.get(name.toLowerCase());
      if(pos===undefined)return null;
      summary=censusSummary(group,ix.names[pos]);
      row=(await shard(group+'-'+Math.floor(pos/manifest.shardSize)))[pos%manifest.shardSize];
    } else {
      summary=knotSummary(input) || knotSummary(aliases.get(normalize(input)) || '');
      if(!summary)return null;
      const {ht,crossings,alternating}=summary;
      if(!crossings) row=(await shard('small-unk'))[0];
      else {
        const match=ht.match(/^K(\d+[an])(\d+)$/),rank=+match[2]-1;
        const packed=crossings>14,size=packed?manifest.packedShardSize:manifest.shardSize;
        const data=await shard((packed?'p':'k')+match[1]+'-'+Math.floor(rank/size));
        if(packed) {packedDT=unpackProjection(data,rank%size,crossings,alternating);row=[null,null,1,1,[],null,null];}
        else row=data[rank%size];
      }
    }
    const [volume,tetrahedra,cusps,betti,torsion,triangulation,encoded,info,extra,classified]=row;
    const attrs=info?manifest.fields.map((k,i)=>[k,info[0][i]]).filter(([k,v])=>v!=='').map(([k,v])=>[k,v==='Y'?'Yes':v==='N'?'No':v]):[];
    const geometry=attrs.find(([k])=>k==='Geometric type')?.[1], knot=summary.collection==='knots';
    let hyperbolic=geometry ? geometry==='hyperbolic' : null;
    if(!summary.crossings && knot)hyperbolic=false;
    if(!knot && /census/.test(summary.collection))hyperbolic=true;
    if(classified===0 || classified===1)hyperbolic=Boolean(classified);
    let dt=null,pd=null;
    if(info && (info[1].length || !summary.crossings)) {pd=info[1];dt=info[2];}
    else if(extra) {pd=extra[0];dt=extra[1]?.length===1?extra[1][0]:extra[1];}
    else if(packedDT) {dt=packedDT;pd=projection([dt]);}
    else if(encoded) {
      const {parts,flips}=alphaDT(encoded);
      dt=parts.length===1?parts[0]:parts;
      pd=projection(parts,flips);
    }
    return {...summary, volume:hyperbolic===false || volume===null || volume<=1e-8?null:volume,
      tetrahedra,cusps,betti,torsion,triangulation,dt,pd,hyperbolic,attributes:attrs,diagramUrl:info?.[3]?drawGrid(info[3]):drawDiagram(pd),
      collectionLabel:collectionLabel(summary.collection),sources:info?[manifest.sources[0],...(summary.crossings?[manifest.sources[1]]:[])]:[
        manifest.sources[packedDT?2:1]]};
  }
  async function summary(id) {
    await load();
    const key=String(id), split=key.indexOf(':');
    if (split<0) return knotSummary(key) || knotSummary(aliases.get(normalize(key)) || '');
    const collection=key.slice(0,split), name=key.slice(split+1);
    if (!manifest.collections.some(c=>c.id===collection && collection!=='knots')) return null;
    const {positions,names}=await censusIndex(collection), index=positions.get(name.toLowerCase());
    return index===undefined?null:censusSummary(collection,names[index]);
  }
  return {load,search,detail,summary,accept,sourceFile};
})();
