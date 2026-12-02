/* Exact decoder for recurrence-extended Jones records. Runs in a dedicated
   worker. Each prime is small enough to accumulate every signed recurrence
   term exactly in Int32Array before reducing modulo that prime. */
function jonesHabiroDecoder() {
  'use strict';
  const primes = [16777213,16777199,16777183,16777153,16777141,
    16777139,16777127,16777121,16777099,16777049,16777027,16776989];
  function seed(entries) {
    const exponents = entries.map(pair => pair[0]);
    const lo = Math.min(...exponents);
    const v = new Int32Array(Math.max(...exponents) - lo + 1);
    for (const [e,c] of entries) v[e-lo] = c;
    return {lo,v};
  }
  function add(dest, source, shift, scale) {
    const v = dest.v, x = source.v, start = shift + source.lo - dest.lo;
    for (let j=0; j<x.length; j++) v[start+j] += scale * x[j];
  }
  function normalize(poly,p) {
    for (let j=0; j<poly.v.length; j++) poly.v[j] %= p;
  }
  function coefficients(codec,n,p) {
    const C = codec.seeds.map(seed), order = C.length;
    for (let m=0; m+order<n; m++) {
      const factors = codec.action.map(([i,j,e,c]) => [C[m+i],j*m+e,c]);
      let lo=Infinity, hi=-Infinity;
      for (const [f,s] of factors) {
        lo = Math.min(lo,f.lo+s);
        hi = Math.max(hi,f.lo+s+f.v.length-1);
      }
      const dest = {lo,v:new Int32Array(hi-lo+1)};
      for (const [f,s,c] of factors) add(dest,f,s,c);
      normalize(dest,p);
      C.push(dest);
    }
    // Horner's rule for sum C(k) product_{j=1}^k(q^n+q^-n-q^j-q^-j).
    let r = C[n-1];
    for (let k=n-2; k>=0; k--) {
      const lo = Math.min(C[k].lo,r.lo-n);
      const hi = Math.max(C[k].lo+C[k].v.length-1,r.lo+r.v.length-1+n);
      const dest = {lo,v:new Int32Array(hi-lo+1)};
      add(dest,C[k],0,1); add(dest,r,n,1); add(dest,r,-n,1);
      add(dest,r,k+1,-1); add(dest,r,-k-1,-1);
      normalize(dest,p);
      r=dest;
    }
    return r;
  }
  function inverse(x,p) {
    let u=1n, v=0n, a=x, b=p;
    while (b) {
      const q=a/b;
      [a,b]=[b,a-q*b]; [u,v]=[v,u-q*v];
    }
    if (a!==1n) throw Error('Noncoprime archive moduli.');
    return (u%p+p)%p;
  }
  function decode(codec,n,meta,progress) {
    if (codec.action.reduce((s,r) => s+Math.abs(r[3]), 0)*primes[0]>=2**31)
      throw Error('The recurrence exceeds the decoder accumulator.');
    const span = [], locations = new Int32Array(meta.n);
    let product=1n, lo, length;
    const target=1n << BigInt(meta.bits+1);
    let total=0, bound=1n;
    while (bound<target && total<primes.length) bound*=BigInt(primes[total++]);
    for (const p of primes) {
      const r=coefficients(codec,n,p), prime=BigInt(p);
      if (lo!==undefined && (r.lo!==lo || r.v.length!==length)) throw Error('Archive supports disagree.');
      lo=r.lo; length=r.v.length;
      span.push({residues:r.v,prime, prior:product, inv:inverse(product%prime,prime)});
      product*=prime;
      progress(span.length,total);
      if (product>=target) break;
    }
    if (product<target) throw Error('Insufficient moduli for this archive.');
    let count=0;
    for(let i=0; i<length; i++) if (span.some(s => s.residues[i]!==0)) locations[count++]=i;
    if (count!==meta.n || lo+locations[0]!==meta.lo || lo+locations[count-1]!==meta.hi)
      throw Error('Decoded support differs from the stored polynomial.');
    return {span,product,lo,locations};
  }
  function terms(record,start,amount) {
    const result=[];
    for(let pos=start; pos<Math.min(record.locations.length,start+amount); pos++) {
      const i=record.locations[pos];
      let v=0n;
      for (const {residues,prime,prior,inv} of record.span) {
        const digit=((BigInt(residues[i])-v)%prime*inv%prime+prime)%prime;
        v+=digit*prior;
      }
      if (2n*v>record.product) v-=record.product;
      result.push([record.lo+i,String(v)]);
    }
    return result;
  }
  let active;
  self.onmessage=({data})=>{
    const {id,init,start,amount,verify} = data;
    try {
      if(init) active=decode(init.codec,init.n,init.meta,(done,total) => self.postMessage({id,progress:{done,total}}));
      if(!active) throw Error('The archive has not been opened.');
      if(verify) {
        // Used by the export audit. Yield exact pairs in batches, not a giant
        // formatted expression or a floating-point checksum.
        for(let i=0; i<active.locations.length; i+=2048) self.postMessage({id,batch:terms(active,i,2048)});
        self.postMessage({id,done:true});
      } else self.postMessage({id,terms:terms(active,start,amount)});
    } catch(err){ self.postMessage({id,error:err.message}); }
  };
}
// HTTP uses worker-src 'self'. Local files load this script first to create
// an equivalent Blob worker in browsers which disallow file:// worker URLs.
if(typeof document==='undefined') jonesHabiroDecoder();
else window.JRHabiroWorkerSource='('+jonesHabiroDecoder.toString()+')();';
