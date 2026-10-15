"""Exact adaptively packed A coefficients with whole-polynomial sharing.

Each (x,y) coefficient is a balanced-base integer encoding its A-polynomial.
Each bin carries an upper bound on the absolute value of its coefficients.
Before addition or scalar multiplication, the digit width is enlarged if
necessary so this bound stays strictly below half the base. Balanced digits
then give an injective representation, including negative coefficients.
A exponents have the parity of the processed crossing count, so consecutive
digits represent A**2. Operation counts here are packed integer operations,
not individual Laurent coefficient operations.
"""
import structural_burden as B


def normalize(offset,value,bits):
    if not value:return None
    zeros=((abs(value)&-abs(value)).bit_length()-1)//bits
    return offset+2*zeros,value>>(bits*zeros)


def digits(offset,value,bits):
    if bits in (32,64):
        # Signed fixed-size lanes plus a one-bit carry recover the same
        # balanced digits in linear time, including negative packed values.
        import struct
        size=bits//8;base=1<<bits;half=base>>1;carry=0
        count=(value.bit_length()+bits-1)//bits+1
        data=value.to_bytes(count*size,'little',signed=True)
        for (raw,) in struct.iter_unpack('<I' if bits==32 else '<Q',data):
            c=raw+carry;carry=int(c>=half)
            if carry:c-=base
            if c:yield offset,c
            offset+=2
        return
    base=1<<bits;half=base>>1;mask=base-1
    while value:
        c=((value+half)&mask)-half
        if c:yield offset,c
        value=(value-c)>>bits;offset+=2


def unpack(poly,bits=None):
    return {(a,x,0,y):c for (x,y),(offset,value,width,bound) in poly.items()
            for a,c in digits(offset,value,width)}


def convert(value,width):
    offset,packed,bits,bound=value
    if width==bits:return offset,packed,bits,bound
    rows=list(digits(offset,packed,bits))
    return offset,sum(c<<((a-offset)//2*width) for a,c in rows),width,max(abs(c) for a,c in rows)


def add_shift(dst,poly,shift,coeff,bits=None):
    aa,xx,unused,yy=shift
    if unused:raise ValueError('packed kernel requires meridian quotient')
    count=0
    for (x,y),source in poly.items():
        target=x+xx,y+yy;count+=1;old=dst.get(target)
        width=max(source[2],old[2] if old else 32)
        bound=source[3]*abs(coeff)+(old[3] if old else 0)
        if bound>=(1<<(width-1)):
            # Reset conservative coefficient bounds from exact balanced digits
            # before widening. Cancellation often makes widening unnecessary.
            source=(*source[:3],max(abs(c) for a,c in digits(*source[:3])))
            if old:old=(*old[:3],max(abs(c) for a,c in digits(*old[:3])))
            bound=source[3]*abs(coeff)+(old[3] if old else 0)
            required=bound.bit_length()+1
            width=max(width,32,1<<((required-1).bit_length()))
        source=convert(source,width);offset=source[0]+aa;value=source[1]*coeff
        if old:
            old=convert(old,width);lo=min(old[0],offset)
            if (old[0]-lo)%2 or (offset-lo)%2:raise ValueError('inconsistent A parity')
            value=(old[1]<<((old[0]-lo)//2*width))+(value<<((offset-lo)//2*width));offset=lo
        new=normalize(offset,value,width)
        if new:dst[target]=(*new,width,bound)
        elif target in dst:del dst[target]
    return count


def step(states,v,edges,done,bits=None):
    groups={};polys=[];ids={};factors={};prep=0
    # A checkpoint restores sorted keys. Use that same order in uninterrupted
    # runs, so adaptive digit widths and the resulting sharing are repeatable.
    for key,p in sorted(states.items()):
        frozen=tuple(sorted((key,value[:3]) for key,value in p.items()))
        if frozen not in ids:ids[frozen]=len(polys);polys.append(p)
        ident=ids[frozen]
        for exponent,pair in B.PAIRS:
            target,loops=B.G.step_match(key,v,pair,edges,done);lk=tuple(loops)
            if lk not in factors:factors[lk]=B.quotient(B.G.factor_loops(loops).d)
            for (a,b,c,d),coefficient in factors[lk].items():
                label=target,ident,(a+exponent,b,c,d)
                groups[label]=groups.get(label,0)+coefficient;prep+=1
    new={};updates=0
    for (target,ident,shift),c in groups.items():
        if c:updates+=add_shift(new.setdefault(target,{}),polys[ident],shift,c,bits)
    return {k:p for k,p in new.items() if p},{'packed_updates':updates,'template_updates':prep,
        'states':len(states),'unique_polynomials':len(polys),
        'packed_bins':sum(map(len,new.values()))}


def audit(spec,progress=None):
    bits=None;states={():{(0,0):(0,1,32,1)}};done=set();e=B.U.edges_of(spec);trace=[]
    for i,v in enumerate(spec['order']):
        states,row=step(states,v,e,done,bits);done.add(v);trace.append(row)
        if progress and (i+1)%20==0:progress(i+1,row)
    if set(states)-{()}:raise ValueError('unclosed frontier')
    out=unpack(states.get((),{}),bits)
    for factor in [B.quotient(B.U.decode(spec['factor'])),B.quotient(B.G.factor_loops(spec['loops']).d)]:out=B.U.multiply(out,factor)
    return out,{'adaptive_bits':True,'trace':trace,'packed_updates':sum(r['packed_updates'] for r in trace),
                'template_updates':sum(r['template_updates'] for r in trace)}
