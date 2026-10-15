"""Prototype linear-time balanced digit decoding with a signed-byte carry."""
import sys,struct,time,json,random
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import packed_polynomial_burden as K
from skein_store import Store

def bit_digits(offset,value,bits):
    base=1<<bits;half=base>>1;mask=base-1
    while value:
        c=((value+half)&mask)-half
        if c:yield offset,c
        value=(value-c)>>bits;offset+=2


def digits(offset,value,bits):
    if bits not in (32,64):yield from bit_digits(offset,value,bits);return
    size=bits//8;base=1<<bits;half=base>>1;carry=0
    n=(value.bit_length()+bits-1)//bits+1
    for (r,) in struct.iter_unpack('<I' if bits==32 else '<Q',value.to_bytes(n*size,'little',signed=True)):
        c=r+carry;carry=int(c>=half)
        if carry:c-=base
        if c:yield offset,c
        offset+=2

rng=random.Random(811)
for bits in (32,64):
    for _ in range(5000):
        v=rng.randrange(-(1<<rng.randrange(2,3000)),1<<rng.randrange(2,3000))
        assert list(digits(-30,v,bits))==list(bit_digits(-30,v,bits))
s=Store(ROOT/'out/preparation_811_packed/left_25.sqlite')
t='packed-shared-preparation-v1-4a803a00f7ec191426da6c41a4ebc9c5af99a6db7390e45abd56f5b32e1ad7ff';m=s.get(t,'packed_commit',260)
values=[]
for _,rows in s.get(t,'packed_piece',m['chunks'][0]):
    for x,y,a,v,bits,bound in rows:values.append((a,int(v,16),bits))
records=[]
for name,fn in [('bits',bit_digits),('bytes',digits)]:
    start=time.monotonic();counts=[]
    for a,v,b in values:counts.append(max(abs(c) for e,c in fn(a,v,b)))
    records.append({'decoder':name,'seconds':time.monotonic()-start,'bins':len(values)})
    if name=='bits':expected=counts
    else:assert counts==expected
print(json.dumps({'random_signed_checks':10000,'records':records}))
