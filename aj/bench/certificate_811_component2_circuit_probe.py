"""Independent exact symbolic modular fiber replay of coupled coefficient DAG.

Retain X3 formal, compare all18 weighted target coordinates against the
independently source-expanded original coupled rational identity. This
checks producer implementation only, not characteristic-zero AnnAll.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,vector
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',type=int,default=14)
    args=ap.parse_args();start=time.perf_counter()
    filename=OUT/f'component2_second_coefficient_circuit_colors{args.colors}_compact.sobj'
    if not filename.exists():filename=OUT/f'component2_second_coefficient_circuit_colors{args.colors}.sobj'
    data=load(str(filename))
    reference=load(str(OUT/'component2_fixed_coupled_fiber.sobj'))
    weights=load(str(OUT/'axis3_fixed_scalar_fiber_v2_N3_p1000003.sobj'))
    F=GF(1000003);P=PolynomialRing(F,'X3');Y=P.gen();K=P.fraction_field();vv=F(2);nn=F(3)
    def embed(f):
        def pol(p):
            terms={}
            for e,c in p.dict().items():terms[e[2]]=terms.get(e[2],F(0))+F(c)*vv**e[0]*nn**e[1]
            return P(terms)
        return K(pol(f.numerator()))/pol(f.denominator())
    values=[]
    for node in data['nodes']:
        if node[0]=='rational_leaf':values.append(embed(node[1]))
        elif node[0]=='add':values.append(values[node[1]]+values[node[2]])
        else:values.append(values[node[1]]*values[node[2]])
    target=vector(K,18)
    for col in data['columns']:
        r=col['color'];weight=K(weights['operator_coefficients'][r])*K(weights['scalar_color_prefactors'][r])
        target+=weight*vector(K,[values[i] for i in col['remainder_nodes']])
    expected=vector(K,[K(P(f.numerator().list()))/P(f.denominator().list()) for f in reference['third_axis_target']])
    if target!=expected:raise ArithmeticError('original exact coupled target disagrees with DAG fiber')
    report=dict(colors=len(data['columns']),prime=1000003,v=2,N=3,formal_indices=['X3'],independent_original_coupled_target_coordinates_checked=18,target_sha256=reference['report']['target_sha256'],characteristic_zero_proved=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/'component2_second_circuit_fiber_probe.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)

if __name__=='__main__':main()
