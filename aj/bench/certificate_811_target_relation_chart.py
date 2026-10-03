"""Exact characteristic-zero constraint charts used by the raw9 candidate.

Only source relation coefficient spaces are investigated here. No raw-target
closure or all-index source vanishing is inferred from a kernel computation.
"""
import argparse
import json
import sys
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,matrix
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--chart',choices=['zero','linear','constant_regular_terminal','frame'],required=True)
    args=ap.parse_args(); start=time.perf_counter()
    sourcepath=OUT/'actual_integrated_third_source_char0.sobj'
    source=load(str(sourcepath)); M=source['coupled_third_transport174']
    R=PolynomialRing(QQ,names=('v','N')); F=R.fraction_field(); v,N=map(F,R.gens())
    def coeff(p,z):
        return sum((F(c)*v**i*N**j*z**k for (i,j,k),c in p.dict().items()),F(0))
    def at(f,z):
        den=coeff(f.denominator(),z)
        if not den:raise ArithmeticError('uncanceled constraint denominator')
        return coeff(f.numerator(),z)/den
    def infinity(f):
        if not f:return F(0)
        a,b=f.numerator(),f.denominator(); da=max(e[2] for e in a.dict());db=max(e[2] for e in b.dict())
        if da>db:raise ArithmeticError('unexpected infinity growth')
        if da<db:return F(0)
        def leading(p,d):return sum((F(c)*v**i*N**j for (i,j,k),c in p.dict().items() if k==d),F(0))
        return leading(a,da)/leading(b,db)
    def residue(f):
        # Cancel in the original rational field before specializing the endpoint.
        oldv,oldN,Z=M.base_ring().gens()
        return at(f*(Z-oldN**2),N**2)
    transform = (lambda f:at(f,F(0))/v**2) if args.chart=='zero' else (lambda f:v**2*infinity(f)) if args.chart=='linear' else residue if args.chart=='constant_regular_terminal' else (lambda f:at(f,1/(2*v**2)))
    A=matrix(F,174,174,sparse=True)
    for (i,j),f in M.dict().items():
        value=transform(f)
        if value:A[i,j]=value
    if args.chart in ['zero','linear']:
        for i in range(174):A[i,i]-=1
    fp=GF(1000003)
    def specialize(f):
        den=f.denominator().change_ring(fp)(fp(4),fp(16))
        if not den:raise ArithmeticError('constraint chart has singular retained fiber')
        return fp(f.numerator().change_ring(fp)(fp(4),fp(16)))/den
    sample=A.apply_map(specialize).change_ring(fp)
    retained=load(str(OUT/'actual_integrated_third_residual_extended_n2.sobj'))
    expected=next(k for k in retained['kernel_constraints'] if k['kind']==args.chart)
    if sample!=expected['constraint']:raise ArithmeticError('generic constraint differs from original raw9 source recipe')
    # Bipartite components permit independent bounded exact kernels.
    adjacency={i:set() for i in range(348)}
    for i,j in A.dict():adjacency[i].add(174+j);adjacency[174+j].add(i)
    unseen=set(range(348));components=[]
    while unseen:
        todo=[min(unseen)];seen=set()
        while todo:
            x=todo.pop()
            if x in seen:continue
            seen.add(x);todo.extend(adjacency[x]-seen)
        unseen-=seen
        rows=sorted(x for x in seen if x<174);cols=sorted(x-174 for x in seen if x>=174)
        if rows:components.append(dict(rows=rows,columns=cols))
    report=dict(status='exact_raw9_source_constraint_chart',chart=args.chart,coefficient_field='QQ(v,N)',
        matrix_shape=[174,174],nonzero_coefficients=len(A.dict()),
        literal_specialization_matches_original_constraint=True,
        sample_kernel_dimension=int(expected['basis'].nrows()),
        bipartite_component_shapes=[[len(c['rows']),len(c['columns'])] for c in components],
        exact_kernel_basis_proved=False,natural_guards_proved=False,actual_source_binding_proved=False,
        generic_target_closure_proved=False,ann_all_proved=False,input=origin(sourcepath),
        seconds=time.perf_counter()-start)
    stem='actual_raw9_source_constraint_'+args.chart+'_char0'
    atomic_save(OUT/(stem+'.sobj'),dict(constraint=A,components=components,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
