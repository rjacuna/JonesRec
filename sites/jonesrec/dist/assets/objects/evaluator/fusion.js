'use strict';

// Exact Markov closure in the left-comb fusion basis used by skein/recoupling.py.
// Intermediate labels describe the fusion of the first 2, 3, ... strands.
function fusionJones(color, word, module, progress) {
  if (color === 1) return [[0,'1']];
  const n=color-1;
  const zero='0', one='1  1';
  const sign=k=>k%2===0 ? 1 : -1;
  const wirePoly=cs=>cs.length+'  '+cs.join(' ');
  const monomial=(power,coefficient=1)=>power>=0
    ? wirePoly([...Array(power).fill(0),coefficient])
    : wirePoly([coefficient])+'/'+wirePoly([...Array(-power).fill(0),1]);
  function rational(op,a,b) {
    return flintOperation(module,'jr_rational',op,a,b,'Exact fusion arithmetic failed.');
  }
  const add=(a,b)=>a===zero ? b : b===zero ? a : rational(0,a,b);
  const mul=(a,b)=>a===zero || b===zero ? zero : a===one ? b : b===one ? a : rational(1,a,b);
  const div=(a,b)=>a===zero || b===one ? a : rational(2,a,b);
  const admissible=(a,b,c)=>(a+b+c)%2===0 && Math.abs(a-b)<=c && c<=a+b;
  const quantum=k=>wirePoly(Array.from({length:4*(k-1)+1},(_,i)=>Number(i%4===0)))+'/'+monomial(2*(k-1));
  const delta=k=>mul(monomial(0,sign(k)),quantum(k+1));
  const factorial=[one];
  function fact(k) {
    for (let i=factorial.length;i<=k;i++) factorial.push(mul(factorial[i-1],quantum(i)));
    return factorial[k];
  }
  const thetas=new Map();
  function theta(a,b,c) {
    const key=[a,b,c].sort((x,y)=>x-y).join(',');
    if (!thetas.has(key)) {
      const s=(a+b+c)/2;
      let value=mul(monomial(0,sign(s)),fact(s+1));
      for (const label of [a,b,c]) value=div(mul(value,fact(s-label)),fact(label));
      thetas.set(key,value);
    }
    return thetas.get(key);
  }
  function recouple(a,b,i,c,d,j) {
    // Tet[a d i; c b j], with the norm of the new fusion channel.
    const ranks=[a+b+i,d+c+i,a+d+j,c+b+j].map(v=>v/2);
    const limits=[d+b+i+j,a+c+i+j,a+b+c+d].map(v=>v/2);
    let scale=one;
    for (const l of limits) for (const r of ranks) scale=mul(scale,fact(l-r));
    for (const k of [a,b,i,c,d,j]) scale=div(scale,fact(k));
    let sum=zero;
    for (let k=Math.max(...ranks);k<=Math.min(...limits);k++) {
      let term=mul(monomial(0,sign(k)),fact(k+1));
      for (const r of ranks) term=div(term,fact(k-r));
      for (const l of limits) term=div(term,fact(l-k));
      sum=add(sum,term);
    }
    return div(mul(mul(scale,sum),delta(j)),mul(theta(a,d,j),theta(b,c,j)));
  }
  function cached(cache,key,build) {
    if (!cache.has(key)) cache.set(key,build());
    return cache.get(key);
  }
  const twists=new Map();
  function twist(channel,power) {
    return cached(twists,[channel,power].join(','),()=>monomial(
      power*(channel*(channel+2)/2-n*(n+2)),sign(power*(n-channel/2))));
  }
  const changes=new Map(), blocks=new Map();
  function block(left,right,power) {
    const pair=[left,right].join(',');
    return cached(blocks,[pair,power].join(';'),()=>{
      const {channels,before,after,edge}=cached(changes,pair,()=>{
        const channels=[], edge=[];
        for (let c=Math.abs(left-n); c<=left+n; c+=2) if (admissible(c,n,right)) channels.push(c);
        for (let e=0; e<=2*n; e+=2) if (admissible(left,e,right)) edge.push(e);
        const before=channels.map(c=>edge.map(e=>recouple(left,n,c,n,right,e)));
        const after=edge.map(e=>channels.map(c=>recouple(n,n,e,right,left,c)));
        return {channels,before,after,edge};
      });
      return new Map(channels.map((channel,i)=>[channel,channels.map((target,j)=>[
        target,edge.reduce((sum,e,k)=>add(sum,mul(mul(before[i][k],twist(e,power)),after[k][j])),zero)
      ])]));
    });
  }

  const crossings=[];
  let strands=1, writhe=0;
  for (const letter of word) {
    strands=Math.max(strands,Math.abs(letter)+1);
    writhe+=Math.sign(letter);
    const last=crossings.at(-1);
    if (last?.[0]===Math.abs(letter)) last[1]+=Math.sign(letter);
    else crossings.push([Math.abs(letter),Math.sign(letter)]);
  }
  function diagonal(tree) {
    const key=tree.join(',');
    let column=new Map([[key,{tree,value:one}]]);
    for (const [crossing,power] of crossings) {
      if (!power) continue;
      if (crossing===1) {
        for (const entry of column.values()) entry.value=mul(entry.value,twist(entry.tree[1],power));
        continue;
      }
      const next=new Map();
      for (const {tree,value} of column.values()) {
        const entries=block(tree[crossing-2],tree[crossing],power).get(tree[crossing-1]);
        for (const [channel,coefficient] of entries) {
          if (coefficient===zero) continue;
          const output=tree.slice();
          output[crossing-1]=channel;
          const index=output.join(',');
          const updated=add(next.get(index)?.value ?? zero,mul(value,coefficient));
          if (updated===zero) next.delete(index);
          else next.set(index,{tree:output,value:updated});
        }
      }
      column=next;
    }
    return column.get(key)?.value ?? zero;
  }
  function* trees(prefix) {
    if (prefix.length===strands) {
      yield prefix;
      return;
    }
    const previous=prefix.at(-1);
    for (let c=Math.abs(previous-n);c<=previous+n;c+=2) yield* trees([...prefix,c]);
  }
  const traces=new Map();
  let done=0;
  for (const tree of trees([n])) {
    const total=tree.at(-1);
    traces.set(total,add(traces.get(total) ?? zero,diagonal(tree)));
    if (++done%16===0) progress(done,null);
  }
  let closure=zero;
  for (const [total,value] of traces) closure=add(closure,mul(delta(total),value));
  const framing=monomial(-writhe*n*(n+2),sign(n*(1-writhe)));
  const result=div(mul(closure,framing),quantum(color));
  const [num,den='1  1']=result.split('/');
  const denominator=den.trim().split(/\s+/).slice(1);
  if (denominator.at(-1)!=='1' || denominator.slice(0,-1).some(c=>c!=='0')) {
    throw Error('Fusion did not produce an integral Laurent polynomial.');
  }
  const terms=[];
  num.trim().split(/\s+/).slice(1).forEach((coefficient,i)=>{
    if (coefficient==='0') return;
    const exponent=(denominator.length-1-i)/4;
    if (!Number.isInteger(exponent)) throw Error('Fusion did not descend to q.');
    terms.push([exponent,coefficient]);
  });
  return terms.reverse();
}
