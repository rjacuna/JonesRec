"""Untrusted final-accumulator packing probe; never labels a class excluded.

Reads saved witness frames, verifies prefix agreement with compiled shared-frame
sources, and checks the exact carry-free final sum. Lean must still bind these
frames, scalar weights and final output to the actual witness.
"""
import argparse, ast, hashlib, json, re, sys
from pathlib import Path
sys.set_int_max_str_digits(0)

def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def pack(base, cells):
    a=0
    for z in reversed(cells): a=a*base+z
    return a

def produce(leaf,matrix,shared,out,row_wise=False,fixed_base=None):
    txt=leaf.read_text();data=json.loads(matrix.read_text());p=data['p'];A=data['A'];m=len(A)
    if not all(len(row)==m for row in A): raise ValueError('non-square output')
    frames={int(j):ast.literal_eval(v) for j,v in re.findall(r'^def VV(\d+) :[^\n]+ := (\[.*\])$',txt,re.M)}
    weights={int(j):int(w) for j,w in re.findall(r'^theorem coefficient(\d+) :[^\n]+ = \((\d+) : ZMod',txt,re.M)}
    if set(weights)!=set(range(len(weights))):raise ValueError('non-consecutive weights')
    count=len(weights);frames[0]=[[int(i==j) for j in range(m)] for i in range(m)]
    if not set(range(count))<=frames.keys():raise ValueError('missing frame')
    shared_frames={};pins=[]
    for q in sorted(shared.glob('Points*.lean')):
        for j,v in re.findall(r'^def VV(\d+) :[^\n]+ := (\[.*\])$',q.read_text(),re.M):
            j=int(j);v=ast.literal_eval(v)
            if j in shared_frames and shared_frames[j]!=v:raise ValueError('shared frame conflict')
            shared_frames[j]=v
        pins.append(dict(path=str(q.resolve()),sha256=digest(q)))
    matched_prefix=0
    for j in range(1,count):
        if j not in shared_frames:break
        if frames[j]!=shared_frames[j]:raise ValueError('shared frame differs at '+str(j))
        matched_prefix=j
    flat=lambda M:[z for row in M for z in row]
    fs=[flat(frames[j]) for j in range(count)];a=flat(A)
    if any(len(v)!=m*m or any(z<0 or z>=p for z in v) for v in fs):raise ValueError('bad canonical residues')
    sums=[sum(weights[j]*fs[j][i] for j in range(count)) for i in range(m*m)]
    if any(s%p!=z for s,z in zip(sums,a)):raise ValueError('final accumulator mismatch')
    correction=[(s-z)//p for s,z in zip(sums,a)]
    left=sum(sums);right=sum(a)+p*sum(correction);assert left==right
    base=1<<max(1,left.bit_length())
    fp=[pack(base,v) for v in fs];ap=pack(base,a);qp=pack(base,correction)
    assert sum(weights[j]*fp[j] for j in range(count))==ap+p*qp
    out.mkdir(parents=True,exist_ok=True)
    if row_wise:
        row_left=[sum(sums[i*m:(i+1)*m]) for i in range(m)]
        base=1<<max(1,max(row_left,default=0).bit_length())
        if fixed_base is not None:
            if fixed_base < 2 or max(row_left, default=0) >= fixed_base:
                raise ValueError('requested shared base does not satisfy every explicit row-sum bound')
            base=fixed_base
        frame_packs=[[str(pack(base,frames[j][i])) for i in range(m)] for j in range(count)]
        row_cert=[]
        for i in range(m):
            arow=a[i*m:(i+1)*m];crow=correction[i*m:(i+1)*m]
            ap=pack(base,arow);qp=pack(base,crow)
            assert sum(weights[j]*int(frame_packs[j][i]) for j in range(count))==ap+p*qp
            assert sum(arow)+p*sum(crow)==row_left[i]<base
            row_cert.append(dict(output=arow,correction=crow,packed_output=str(ap),packed_correction=str(qp),left_bound=str(row_left[i]),right_bound=str(row_left[i])))
        bank=out/'shared_frame_row_packs.json';cert=out/'weighted_row_sums.json'
        if bank.exists() or cert.exists():raise FileExistsError('preserve existing producer artifact')
        bank.write_text(json.dumps(dict(base=str(base),prime=p,dimension=m,packed_frame_rows=frame_packs),indent=2)+'\n')
        cert.write_text(json.dumps(dict(format='packed-witness-weighted-row-sum-producer/1',kernel_checked=False,minimality='not_certified',prime=p,dimension=m,count=count,base=str(base),weights=[weights[j] for j in range(count)],rows=row_cert,matched_shared_prefix=matched_prefix,shared_frame_packs_sha256=digest(bank),leaf_sha256=digest(leaf),matrix_sha256=digest(matrix),shared_source_pins=pins),indent=2)+'\n')
        return dict(count=count,dimension=m,matched_shared_prefix=matched_prefix,base_bits=base.bit_length(),kernel_checked=False,certificate=str(cert))
    # Frame packs belong to the shared bank, while each leaf stores only its
    # weights/output/correction. Neither file is accepted as a Lean theorem.
    bank=out/'shared_frame_packs.json';bank.write_text(json.dumps(dict(base=str(base),prime=p,dimension=m,packed_frames=[str(z) for z in fp]),indent=2)+'\n')
    cert=out/'weighted_sum.json';cert.write_text(json.dumps(dict(format='packed-witness-weighted-sum-producer/1',kernel_checked=False,minimality='not_certified',prime=p,dimension=m,count=count,base=str(base),weights=[weights[j] for j in range(count)],output=a,correction=correction,packed_output=str(ap),packed_correction=str(qp),left_bound=str(left),right_bound=str(right),matched_shared_prefix=matched_prefix,shared_frame_packs_sha256=digest(bank),leaf_sha256=digest(leaf),matrix_sha256=digest(matrix),shared_source_pins=pins),indent=2)+'\n')
    return dict(count=count,dimension=m,matched_shared_prefix=matched_prefix,base_bits=base.bit_length(),kernel_checked=False,certificate=str(cert))

def main():
    p=argparse.ArgumentParser();p.add_argument('--leaf',type=Path,required=True);p.add_argument('--matrix',type=Path,required=True);p.add_argument('--shared',type=Path,required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--row-wise',action='store_true');p.add_argument('--fixed-base',type=int,help='reuse an explicit shared packing base; checked against every row bound');a=p.parse_args()
    if a.fixed_base is not None and not a.row_wise:
        p.error('--fixed-base currently requires --row-wise')
    print(json.dumps(produce(a.leaf,a.matrix,a.shared,a.output,a.row_wise,a.fixed_base)))
if __name__=='__main__':main()
