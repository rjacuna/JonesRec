"""Exact natural-index cone witnesses for derived coupled source guards.

A witness identifies one Laurent exponent strictly above every other term
throughout the stated integer cone. The frame factor is split at k3=0.
These arithmetic witnesses retain literal factors; Lean binding is separate.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load
from certificate_811_local import OUT


def witness(p,scope,case):
    terms=list(p.dict().items());shift=1 if scope=='strict' else 0
    # n=k3+shift+t, t>=0; case positive puts k3=j+1.
    kshift=1 if case=='positive' else 0
    def affine(e):
        a,b,c=map(int,e)
        if case=='zero':return (a+b*shift,b,0)
        return (a+b*(shift+kshift)+2*c*kshift,b,b+2*c)
    grouped={}
    for e,c in terms:
        ex=affine(e);grouped[ex]=grouped.get(ex,0)+c
    grouped={e:c for e,c in grouped.items() if c}
    for e,c in grouped.items():
        if all(e[0]>f[0] and e[1]>=f[1] and e[2]>=f[2] for f in grouped if f!=e):
            return dict(success=True,case=case,dominant_exponent_affine=list(e),dominant_coefficient=str(c),all_other_exponents=[list(f) for f in grouped if f!=e],argument='strict constant exponent gap; nonnegative slopes in t and k3 or j; one nonzero monomial may stand alone')
    return dict(success=False,case=case,substituted_exponents=[dict(exponent=list(e),coefficient=str(c)) for e,c in grouped.items()])


def main():
    start=time.perf_counter();records=[]
    for stem,keys,scope in [('actual_integrated_second_source_char0_chart',['projection'],'closed'),('actual_integrated_third_source_char0',['coupled_third_transport174'],'strict')]:
        path=OUT/(stem+'.sobj');data=load(str(path));denominators={f.denominator() for key in keys for f in data[key].list() if f}
        factors=sorted({p for den in denominators for p,m in den.factor()},key=str)
        for p in factors:
            w=witness(p,scope,'all')
            cases=[w] if w['success'] else [witness(p,scope,'zero'),witness(p,scope,'positive')]
            record=dict(source_artifact_path=str(path),source_artifact_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_matrix_keys=keys,scope='0<=k3<n' if scope=='strict' else '0<=k3<=n',factor=str(p),literal_factor_terms=[[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()],all_natural_cases_have_witness=all(c['success'] for c in cases),cases=cases)
            records.append(record)
    report=dict(status='actual_coupled_source_char0_guard_cone_witnesses_exported',variables=['v','N','X3'],actual_substitution='N=v^n; X3=v^(2*k3)',records=records,total_factor_records=len(records),all_derived_guard_cases_witnessed=all(r['all_natural_cases_have_witness'] for r in records),original_preproduct_guards_remain_required=True,kernel_guard_binding_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/'actual_integrated_third_guard_cones.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k!='records'}),flush=True)


if __name__=='__main__':main()
