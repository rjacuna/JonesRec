"""Bounded symbolic finite-source relation rows for the raw9 closure.

Build literal difference identities over QQ(v,N), retaining third-axis and
born-axis primitives and both endpoint contributions. These producer checks
are coefficient identities; Lean source bindings and natural guards remain
explicit obligations.
"""
import argparse
import json
import sys
import time
from pathlib import Path
from types import SimpleNamespace
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,matrix,vector
from certificate_811_integrated_augmented_pullback import ActualFiber,BornFiber
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'
ORDER=['zero','frame','linear','constant_regular_terminal']


class SourceFiber(ActualFiber):
    @classmethod
    def retained(cls):
        """Reuse only the parameterized chart, never a computed relation row."""
        path=OUT/'actual_raw9_symbolic_source_fiber_char0.sobj'
        if path.exists():
            cached=load(str(path));fiber=cls.__new__(cls)
            fiber.__dict__.update(cached['fiber_fields'])
            if any(origin(Path(item['path']))!=item for item in fiber.inputs):
                raise ArithmeticError('cached symbolic source chart origin changed')
            fiber.born=BornFiber.__new__(BornFiber)
            fiber.born.__dict__.update(cached['born_fields']);fiber.born.o=fiber
            return fiber
        fiber=cls()
        atomic_save(path,dict(fiber_fields={k:v for k,v in fiber.__dict__.items() if k!='born'},
                             born_fields={k:v for k,v in fiber.born.__dict__.items() if k!='o'}))
        return fiber

    def __init__(self):
        names=['actual_integrated_third_source_char0.sobj','actual_integrated_second_source_char0_chart.sobj',
               'actual_integrated_third_endpoint_bridge.sobj','actual_integrated_birth_strata.sobj']
        self.inputs=[origin(OUT/n) for n in names]
        source,chart,endpoint,births=[load(str(OUT/n)) for n in names]
        R=PolynomialRing(QQ,names=('v','N'));self.F=F=R.fraction_field();self.v,self.N=map(F,R.gens())
        v,N=self.v,self.N;self.q=v**2;self.e=N**2;self.x0=self.q*self.e
        self.p=1/(v**4*self.e);self.s=1/self.q;self.u=F(1)/2
        self.P=PolynomialRing(F,'Z');self.K=K=self.P.fraction_field();self.Z=Z=K(self.P.gen())
        def original(f):
            def poly(a):return sum((K(F(c)*v**i*N**j)*Z**z for (i,j,z),c in a.dict().items()),K(0))
            return poly(f.numerator())/poly(f.denominator())
        self.M=source['coupled_third_transport174'].apply_map(original).change_ring(K)
        self.data=SimpleNamespace(born=next(s for s in births['strata'] if set(s['born_axes'])=={2}))
        self.born=b=BornFiber(self);KY=b.K;Y=b.Y
        def ep(f):
            def poly(a):
                if any(any(e[3:]) for e in a.dict()):raise ArithmeticError('endpoint has unbound variables')
                return sum((KY(F(c)*v**i*N**j)*Y**y for (i,j,y,*tail),c in a.dict().items()),KY(0))
            return poly(f.numerator())/poly(f.denominator())
        self.E=endpoint['endpoint44_to_born3_source11'].apply_map(ep).change_ring(KY)
        self.El=endpoint['endpoint_lower32_to_born3_lower11'].apply_map(ep).change_ring(KY)
        self.Eu=endpoint['endpoint_terminal12_to_born3_terminal11'].apply_map(ep).change_ring(KY)
        def basis(f):
            def scalar(c):
                def poly(a):
                    if any(z for (_,_,z) in a.dict()):raise ArithmeticError('source moment retains third index')
                    return sum((F(c)*v**i*N**j for (i,j,z),c in a.dict().items()),F(0))
                return poly(c.numerator())/poly(c.denominator())
            def poly(a):return b.P([scalar(c) for c in a.list()])
            return KY(poly(f.numerator()))/poly(f.denominator())
        self.B=chart['retained_physical44_basis'].apply_map(basis).change_ring(KY)
        self.shapes=[K(1),1/(Z-self.p),1/(Z-self.s),1/(Z-self.s)**2,1/(Z-self.u)]

    def grouped(self,row):
        F,K,Z=self.F,self.K,self.Z;values=[]
        def residue(f,x):
            if f.denominator()(x):return F(0)
            den,rem=f.denominator().quo_rem(self.P.gen()-x)
            if rem or not den(x):raise ArithmeticError('undeclared multiple pole')
            return F(f.numerator()(x))/den(x)
        for f in row:
            polynomial,_=f.numerator().quo_rem(f.denominator())
            if polynomial.degree()>0:raise ArithmeticError('undeclared polynomial part')
            two=self.at(f*(Z-self.s)**2,self.s)
            cs=[F(polynomial[0]),residue(f,self.p),residue(f-K(two)/(Z-self.s)**2,self.s),two,residue(f,self.u)]
            if f!=sum((K(c)*h for c,h in zip(cs,self.shapes)),K(0)):
                raise ArithmeticError('literal difference outside five-shape chart')
            values.append(cs)
        return vector(F,[cs[j] for j in range(5) for cs in values])

    def source_row(self,kind,a):
        F,K,Z=self.F,self.K,self.Z;b=self.born;KY=b.K
        shape={'zero':1/Z-1/self.x0,'frame':1/(Z-self.u)-1/(self.x0-self.u),
               'linear':Z-self.x0,'constant_regular_terminal':K(1)}[kind]
        primitive=a.change_ring(K)*shape;literal=self.delta(primitive)
        coeff=vector(F,1068);coeff[:870]=self.grouped(literal)
        reconstructed=vector(K,[sum((K(coeff[174*j+i])*h for j,h in enumerate(self.shapes)),K(0)) for i in range(174)])
        if reconstructed!=literal:raise ArithmeticError('generic third coefficient identity failed')
        lower=primitive.apply_map(lambda f:self.at(f,F(1))).change_ring(F)
        # Cancellation occurs in K before evaluating the actual endpoint.
        upper=(primitive.apply_map(self.shift)*self.M).apply_map(lambda f:self.at(f,self.e)).change_ring(F)
        born_box=upper[:130].change_ring(KY)*self.B*self.E
        born_coeff,born_flux,born_lower,born_upper=b.reduce(born_box)
        lower_born=upper[130:162]*self.El.apply_map(lambda f:b.at(f,F(1))).change_ring(F)+born_lower
        upper_born=upper[162:]*self.Eu.apply_map(lambda f:b.at(f,self.e)).change_ring(F)+born_upper
        row=vector(F,list(coeff)+list(lower)+list(-born_coeff)+list(-lower_born)+list(-upper_born))
        return row,dict(chart=kind,third_kernel_row=a,third_primitive174=primitive,
                        third_coefficient_row1068=coeff,lower174=lower,canonical_upper174=upper,
                        born_box11=born_box,born_primitive11=born_flux,born_coefficient55=born_coeff,
                        born_lower11=lower_born,born_upper11=upper_born)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--chart',required=True,choices=ORDER)
    ap.add_argument('--start',type=int,default=0);ap.add_argument('--count',type=int,default=1)
    args=ap.parse_args();started=time.perf_counter()
    if not 1<=args.count<=4:raise ValueError('bounded symbolic row batch requires1..4 rows')
    kernelpath=OUT/'actual_raw9_source_kernel_families_char0.sobj';families=load(str(kernelpath))['families']
    family=next(e for e in families if e['chart']==args.chart);A=family['kernel']
    if not 0<=args.start<args.start+args.count<=A.nrows():raise ValueError('row range outside exact family')
    fiber=SourceFiber.retained();F=fiber.F;fp=GF(1000003)
    def at(f):
        den=f.denominator().change_ring(fp)(fp(4),fp(16))
        if not den:raise ArithmeticError('symbolic relation has singular retained fiber')
        return fp(f.numerator().change_ring(fp)(fp(4),fp(16)))/den
    old=load(str(OUT/'actual_integrated_third_residual_extended_n2.sobj'))
    V=next(e['basis'] for e in old['kernel_constraints'] if e['kind']==args.chart)
    piv=list(V.pivots());inverse=V.matrix_from_columns(piv).inverse()
    offset=sum(next(e['basis'].nrows() for e in old['kernel_constraints'] if e['kind']==kind) for kind in ORDER[:ORDER.index(args.chart)])
    original={}
    for jp in sorted(OUT.glob('actual_integrated_augmented_source_relations_stored_*_n2.json')):
        report=json.loads(jp.read_text());p=Path(report['artifact']['path'])
        if origin(p)!=report['artifact']:raise ArithmeticError('original primitive shard changed')
        d=load(str(p))
        for r,rec in zip(d['relations'].rows(),d['records']):original[rec['original_row']]=r
    H=matrix(fp,[original[offset+i] for i in range(V.nrows())])
    rows=[];records=[]
    for i in range(args.start,args.start+args.count):
        a=vector(F,A.row(i));row,record=fiber.source_row(args.chart,a)
        weights=vector(fp,[at(a[j]) for j in piv])*inverse
        if row.apply_map(at).change_ring(fp)!=weights*H:
            raise ArithmeticError('generic finite relation differs from original sampled source primitive')
        rows.append(row);record.update(kernel_row_index=i,original_fiber_basis_weights=weights);records.append(record)
        print(json.dumps(dict(stage='symbolic_source_row_passed',chart=args.chart,row=i,
                              nonzero=sum(bool(x) for x in row),seconds=time.perf_counter()-started)),flush=True)
    report=dict(status='exact_symbolic_third_and_born_finite_relation_rows',chart=args.chart,start=args.start,count=args.count,
        coefficient_field='QQ(v,N)',coefficient_identities_characteristic_zero=True,
        original_sampled_source_relation_combination_checked=True,
        both_actual_faces_and_born_box_retained=True,
        actual_source_binding_kernel_checked=False,natural_guards_kernel_checked=False,
        generic_target_closure_proved=False,ann_all_proved=False,
        inputs=[origin(kernelpath)]+fiber.inputs,seconds=time.perf_counter()-started)
    stem='actual_raw9_symbolic_source_'+args.chart+'_'+str(args.start)+'_'+str(args.count)+'_char0'
    atomic_save(OUT/(stem+'.sobj'),dict(rows=matrix(F,rows),records=records,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
