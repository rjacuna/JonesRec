"""Export bounded original phi0 transport bindings, never source semantics.

Each original T/A/C coefficient is compared exactly with a0*basis+unit+residue.
The packet retains all operands for subsequent kernel-checkable identities.
"""
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
sys.path.insert(0,str(ROOT/'aj'))
from sage.all import load,QQ,lcm
from monic_fraction_units import normalize_fraction_units as norm

def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
    return h.hexdigest()

def main():
    dest=OUT/'actual_saved_unit_phi0_binding_packet.json'
    if dest.exists():raise FileExistsError(dest)
    sp=OUT/'actual_integrated_third_source_char0.sobj'
    bp=OUT/'actual_integrated_third_flux_two_primitive.sobj'
    fp=OUT/'actual_integrated_third_core_eliminator_families.json'
    fam=json.loads(fp.read_text());s=load(str(sp));b=load(str(bp))
    assert fam['report']['source_sha256']==sha(sp)==b['report']['source_sha256']
    assert fam['report']['bank_sha256']==sha(bp)
    mats={'selected':s['third_quotient130_transport'],'linear':b['linear_coefficients'],'zero':b['zero_coefficients']}
    K=mats['selected'].base_ring();gs=K.ring().gens()
    def polynomial(terms):
        return sum((QQ(c)*gs[0]**e[0]*gs[1]**e[1]*gs[2]**e[2] for e,c in terms),K.ring().zero())
    def decode(x):return K(polynomial(x['numerator']))/K(polynomial(x['denominator']))
    def encode(x):
        x=norm(K(x));z=lcm([c.denominator() for p in [x.numerator(),x.denominator()] for c in p.coefficients()])
        return {part:[[list(map(int,e)),str(QQ(c)*z)] for e,c in getattr(x,part)().dict().items()] for part in ['numerator','denominator']}
    a0=decode(fam['scalar_node'][0]);rows=[];checks=0
    for channel in [0,1]:
        unit=next(x for x in fam['rows'] if x['family']=='missing_unit' and x['channel']==channel)
        residue=next(x for x in fam['rows'] if x['family']=='residue' and x['channel']==channel)
        for role,M in mats.items():
            u={i:decode(c) for i,c in unit[role]};r={i:decode(c) for i,c in residue[role]}
            for j in range(M.ncols()//2):
                actual=K(M[2*channel+1,2*j+1]);base=a0 if role=='selected' and j==channel else K.zero()
                lhs=base+u.get(j,K.zero())+r.get(j,K.zero())
                if norm(actual-lhs):raise ArithmeticError((channel,role,j))
                checks+=1
                if actual or lhs or u.get(j,0) or r.get(j,0):
                    rows.append(dict(channel=channel,role=role,index=j,original=encode(actual),basis=encode(base),unit=encode(u.get(j,0)),residue=encode(r.get(j,0))))
    result=dict(format='saved-unit-phi0-coefficient-bindings/1',input_pins=[dict(path=str(p),sha256=sha(p)) for p in [sp,bp,fp]],original_core_rows=[0,1],actual_selected_indices=[[0,1],[2,3]],coefficient_checks=checks,nontrivial_bindings=len(rows),rows=rows,kernel_checked=False,actual_future_source_semantics=False,ann_all_proved=False)
    dest.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ['rows','input_pins']}),flush=True)
if __name__=='__main__':main()
