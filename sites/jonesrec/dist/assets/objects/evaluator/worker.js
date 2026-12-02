/* JonesRec's exact recurrences and closed forms. The Flintell module handles polynomial products
   and exact division. Coefficients stay decimal strings or BigInts in transit. */
'use strict';

const workerVersion = self.location.search || '';
if (typeof createFlintModule !== 'function') importScripts('flint.js'+workerVersion);
if (typeof fusionJones !== 'function') importScripts('fusion.js');
const flint = createFlintModule(globalThis.JRFlintBytes ? {wasmBinary:globalThis.JRFlintBytes} : {
  locateFile: (name,prefix) => prefix+name+workerVersion
});
const jones = new Map();
const habiro = new Map();
const recurrenceValues = new Map();
let recurrenceGroups;

function span(coefficients, shift = 0) {
  let first = 0, last = coefficients.length;
  while (first<last && coefficients[first]===0n) first++;
  while (last>first && coefficients[last-1]===0n) last--;
  return first===last ? {shift:0, coefficients:[]} :
    {shift:shift+first, coefficients:coefficients.slice(first,last)};
}

const one = {shift:0, coefficients:[1n]};
function fromTerms(terms) {
  if (!terms.size) return span([]);
  let lo=Infinity, hi=-Infinity;
  for (const exponent of terms.keys()) {
    lo=Math.min(lo,exponent);
    hi=Math.max(hi,exponent);
  }
  if (!Number.isSafeInteger(lo) || !Number.isSafeInteger(hi)) throw Error('Exponent exceeds exact integer range.');
  const coefficients = Array(hi-lo+1).fill(0n);
  for (const [exponent,coefficient] of terms) coefficients[exponent-lo]=BigInt(coefficient);
  return span(coefficients,lo);
}

function toTerms(poly, scale = 1) {
  return poly.coefficients.flatMap((coefficient,i) => {
    if (coefficient===0n) return [];
    const exponent=poly.shift+i;
    if (!Number.isSafeInteger(exponent*scale)) throw Error('The Jones exponent is not integral.');
    return [[exponent*scale,coefficient.toString()]];
  }).sort((a,b)=>a[0]-b[0]);
}

function wire(coefficients) {
  return coefficients.length + '  ' + coefficients.join(' ');
}

function flintOperation(module, name, operation, left, right, error) {
  // Wire strings are ASCII. Keep large operands off the WebAssembly stack.
  const input=module._malloc(left.length+right.length+2);
  if (!input) throw Error('Flintell could not allocate the polynomial inputs.');
  let pointer = 0;
  try {
    const second=input+left.length+1;
    module.stringToUTF8(left,input,left.length+1);
    module.stringToUTF8(right,second,right.length+1);
    pointer = module.ccall(name,'number',['number','number','number'],[operation,input,second]);
    if (!pointer) throw Error(error);
    return module.UTF8ToString(pointer);
  } finally {
    if (pointer) module.ccall('jr_polynomial_free',null,['number'],[pointer]);
    module._free(input);
  }
}

function polyOperation(module, divide, a, b) {
  if (!a.coefficients.length) return a;
  if (!divide && !b.coefficients.length) return b;
  const result=flintOperation(module,'jr_polynomial',Number(divide),wire(a.coefficients),wire(b.coefficients),
    divide ? 'Polynomial division did not give an exact integer quotient.' : 'Flintell could not multiply the polynomials.');
  const [length,...digits] = result.trim().split(/\s+/);
  if (Number(length)!==digits.length) throw Error('Invalid polynomial returned by Flintell.');
  return span(digits.map(BigInt),divide ? a.shift-b.shift : a.shift+b.shift);
}

function addInto(target, poly, multiplier = 1n) {
  poly.coefficients.forEach((coefficient,index) => {
    if (coefficient===0n) return;
    const power=poly.shift+index;
    const value=(target.get(power) ?? 0n)+coefficient*multiplier;
    if (value) target.set(power,value);
    else target.delete(power);
  });
}

function morton(n, s, t, module) {
  // Work in a=q^(1/2) until the exact quotient descends to q.
  const numerator = new Map();
  function add(e, c) { numerator.set(e,(numerator.get(e) ?? 0n)+c); }
  for (let j=1-n;j<n;j+=2) {
    const e=s*t*(j*j+1-n*n)/2;
    add(e-(s+t)*j+1,1n);
    add(e-(s-t)*j-1,-1n);
  }
  const denominator = fromTerms(new Map([[-n,-1n],[n,1n]]));
  const result = polyOperation(module,true,fromTerms(numerator),denominator);
  return toTerms(result,.5);
}

function countFitsNumber(n,d) {
  let count=1n;
  for(let i=1;i<=d;i++) {
    count=count*(BigInt(n)-1n+BigInt(i))/BigInt(i);
    if(count>BigInt(Number.MAX_SAFE_INTEGER)) return false;
  }
  return true;
}

function takata(n, data, module, progress) {
  const {mirror,base,signs,linear,color,squared,cross}=data;
  const d=signs.length;
  const useNumber=countFitsNumber(n,d);
  const zero=useNumber ? 0 : 0n;
  const unit=useNumber ? 1 : 1n;
  const single=linear.map((l,i)=>Array.from({length:n},(_,v)=>
    (l+color[i]*n)*v+squared[i]*v*(v-1)/2));

  // Two prefixes can be combined when they leave the same suffix weights
  // and the same multiset of increments in the Pochhammer factor.
  const shapes=new Map([['',{id:0,parts:[],used:0,next:new Map()}]]);
  function withPart(shape,v) {
    if (!v) return shape;
    if (!shape.next.has(v)) {
      const parts=[...shape.parts,v].sort((a,b)=>a-b);
      const key=parts.join(',');
      if (!shapes.has(key)) shapes.set(key,{id:shapes.size,parts,used:shape.used+v,next:new Map()});
      shape.next.set(v,shapes.get(key));
    }
    return shape.next.get(v);
  }
  function merge(target,source,shift,negative) {
    for (const [e,c] of source) {
      const power=e+shift;
      const updated=(target.get(power) ?? zero)+(negative ? -c : c);
      if (updated) target.set(power,updated);
      else target.delete(power);
    }
  }

  const empty=shapes.get('');
  const initial={shape:empty,effects:Array(d).fill(0),weight:new Map([[base[0]+base[1]*n,unit]])};
  const groups=new Map();
  function finish(shape,weight,shift,negative) {
    if (!groups.has(shape)) groups.set(shape,new Map());
    merge(groups.get(shape),weight,shift,negative);
  }
  let furthest=-1;
  function advance(states,i) {
    if (i>furthest) {
      furthest=i;
      progress(i,d);
    }
    const next=new Map();
    let coefficientCount=0;
    const row=cross[i].slice(i+1);
    const changesWeights=row.some(Boolean);
    function flush() {
      if (!next.size) return;
      advance(next.values(),i+1);
      next.clear();
      coefficientCount=0;
    }
    for (const {shape,effects,weight} of states) {
      if (!weight.size) continue;
      const budget=n-1-shape.used;
      const remainder=effects.slice(1);
      for (let v=0;v<=budget;v++) {
        const extended=withPart(shape,v);
        const shift=single[i][v]+effects[0]*v;
        const negative=signs[i]===1 && v%2===1;
        if (v===budget || i===d-1) {
          finish(extended,weight,shift,negative);
        } else {
          const future=v && changesWeights ? remainder.map((x,j)=>x+v*row[j]) : remainder;
          const key=extended.id+':'+future.join(',');
          if (!next.has(key)) next.set(key,{shape:extended,effects:future,weight:new Map()});
          const destination=next.get(key).weight;
          const size=destination.size;
          merge(destination,weight,shift,negative);
          coefficientCount+=destination.size-size;
          // Process large frontiers in batches. This trades some merging
          // across batches for bounded intermediate state in the browser.
          if (next.size>=32000 || coefficientCount>=320000) flush();
        }
      }
    }
    flush();
  }
  advance([initial],0);

  progress(d,d);
  const pochhammer=[one];
  for (let k=1;k<n;k++) {
    const factor=Array(k+1).fill(0n);
    factor[0]=1n;
    factor[k]=-1n;
    pochhammer.push(polyOperation(module,false,pochhammer[k-1],span(factor)));
  }
  const total=new Map();
  for (const [shape,weight] of groups) {
    if (!weight.size) continue;
    let denominator=pochhammer[n-1-shape.used];
    for (const v of shape.parts) denominator=polyOperation(module,false,denominator,pochhammer[v]);
    const numerator=polyOperation(module,false,pochhammer[n-1],pochhammer[shape.used]);
    const factor=polyOperation(module,true,numerator,denominator);
    addInto(total,polyOperation(module,false,fromTerms(weight),factor));
  }
  return toTerms(fromTerms(total),mirror);
}

function recurrenceStep(index, module) {
  const order = recurrenceGroups.length-1;
  const start = index-order;
  function specialize(group) {
    const terms = new Map();
    for (const [j,e,c] of group) {
      const power = e+j*start;
      const value = (terms.get(power) ?? 0n)+c;
      if (value) terms.set(power,value);
      else terms.delete(power);
    }
    return fromTerms(terms);
  }
  const divisor = specialize(recurrenceGroups[order]);
  if (!divisor.coefficients.length) return null;
  const total = new Map();
  for (let b=0;b<order;b++) {
    const value = recurrenceValues.get(start+b);
    if (!value) return null;
    addInto(total,polyOperation(module,false,specialize(recurrenceGroups[b]),value),-1n);
  }
  // A singular step or a nonintegral quotient needs an independent value.
  try {
    return polyOperation(module,true,fromTerms(total),divisor);
  } catch (error) {
    if (error.message === 'Polynomial division did not give an exact integer quotient.') return null;
    throw error;
  }
}

function value(n, data, module, progress) {
  if (!jones.has(n)) {
    const terms = data.method==='torus' ? morton(n,data.s,data.t,module) :
      data.method==='takata' ? takata(n,data,module,progress) :
      data.method==='fusion' ? fusionJones(n,data.word,module,progress) : [[0,'1']];
    jones.set(n,terms);
  }
  return jones.get(n);
}

function coefficients(k, data, module, progress) {
  for (let index=0;index<=k;index++) {
    if (habiro.has(index)) continue;
    const n=index+1;
    const result=new Map(value(n,data,module,progress).map(([e,c])=>[e,BigInt(c)]));
    let prior = fromTerms(new Map()), basis = one;
    function multiplyFactor(poly,j,addend) {
      const terms = new Map();
      for (const [shift,sign] of [[-n,1n],[n,1n],[-j,-1n],[j,-1n]]) {
        addInto(terms,{shift:poly.shift+shift,coefficients:poly.coefficients},sign);
      }
      if (addend) addInto(terms,addend);
      return fromTerms(terms);
    }
    // Evaluate the known part in the Newton basis by Horner's rule.
    for (let i=index-1;i>=0;i--) {
      prior = multiplyFactor(prior,i+1,habiro.get(i));
      basis = multiplyFactor(basis,i+1);
    }
    addInto(result,prior,-1n);
    habiro.set(index,polyOperation(module,true,fromTerms(result),basis));
  }
  return toTerms(habiro.get(k));
}

self.onmessage=async ({data:request}) => {
  const {id,index,kind,spec,seeds,habiroSeeds,recurrence,recurrenceSeeds,allowRecurrence=true}=request;
  try {
    if (!Number.isSafeInteger(index) || index < (kind==='J' ? 1 : 0)) throw Error('Invalid sequence index.');
    const module=await flint;
    for (const [color,terms] of seeds) if (!jones.has(color)) jones.set(color,terms);
    for (const [k,terms] of habiroSeeds ?? []) {
      if (!habiro.has(k)) habiro.set(k,fromTerms(new Map(terms)));
    }
    if (recurrence) {
      recurrenceGroups = recurrence.map(group=>group.map(([j,e,c])=>[j,e,BigInt(c)]));
    }
    for (const [i,terms] of recurrenceSeeds ?? []) {
      const poly = fromTerms(new Map(terms));
      recurrenceValues.set(i,poly);
      if (kind==='C') habiro.set(i,poly);
    }
    const progress=(done,total)=>self.postMessage({id,progress:[done,total]});
    const computed = allowRecurrence && recurrenceGroups ? recurrenceStep(index,module) : null;
    if (!computed && allowRecurrence && recurrenceGroups && kind==='C') {
      // Only fetch the known inversion inputs if the recurrence needs a fallback.
      self.postMessage({id,terms:null});
      return;
    }
    if (computed && kind==='C') habiro.set(index,computed);
    const terms = computed ? toTerms(computed) :
      kind==='J' ? value(index,spec,module,progress) : coefficients(index,spec,module,progress);
    if (recurrenceGroups) {
      recurrenceValues.set(index,computed ?? fromTerms(new Map(terms)));
      for (const i of recurrenceValues.keys()) {
        if (i <= index-recurrenceGroups.length+1) recurrenceValues.delete(i);
      }
    }
    self.postMessage({id,terms});
  } catch(error) {
    self.postMessage({id,error:error.message || String(error)});
  }
};
