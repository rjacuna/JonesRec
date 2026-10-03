"""One actual physical readout pullback, with every genuine finite face.

This is the first raw-Horner transition by linearity in the literal highest
raw coefficient.  It exports e0, never a divided-content target, and checks
the selected functional on independently evaluated finite channel boxes.
Each default-watchdog invocation handles just one of the adjacent colors2/3.
"""
import argparse
import hashlib
import json
import sys
import time
from functools import lru_cache
from math import prod
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,matrix,vector
from certificate_811_integrated_augmented_pullback import OriginalData,ActualFiber
from certificate_811_integrated_augmented_source_relations import atomic_save,origin
from certificate_811_network import evaluator

OUT=ROOT/'out/holonomic_source/parallel_811'
RAW_SHA='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'
INCIDENT=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),
          (1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2)]


class LiteralCatalog:
    def __init__(self,F):self.F=F;self.records=[];self.ids={}
    def add(self,f):
        if f in self.F:
            num=[int(self.F(f))] if f else [];den=[1]
        else:
            num=list(map(int,f.numerator().list()));den=list(map(int,f.denominator().list()))
        key=(tuple(num),tuple(den))
        if key not in self.ids:
            self.ids[key]=len(self.records)
            self.records.append(dict(numerator=num,denominator=den))
        return self.ids[key]
    def row(self,r):return [[int(j),self.add(f)] for j,f in enumerate(r) if f]
    def matrix(self,A):return dict(rows=int(A.nrows()),columns=int(A.ncols()),
        entries=[[int(i),int(j),self.add(f)] for i,row in enumerate(A.rows()) for j,f in enumerate(row) if f])


class FiniteSources:
    """Direct channel sums and real children; no coefficient transport used."""
    def __init__(self,fiber,lowerkeep,terminalkeep):
        self.fiber=fiber;self.F=F=fiber.F;self.v=v=fiber.v
        self.value,self.channel,_=evaluator(v,include_channels=True)
        self.lowerkeep=lowerkeep;self.terminalkeep=terminalkeep
        @lru_cache(None)
        def qi(k):return (v**k-v**(-k))/(v-v**(-1))
        @lru_cache(None)
        def fac(k):return prod((qi(j) for j in range(1,k+1)),start=F(1))
        @lru_cache(None)
        def top(alpha,n,ks):
            j=n+1
            if j<max(ks,default=0):return F(0)
            return F(-1)**(j if alpha%2 else 0)*v**(alpha*j*(j+1))*qi(2*j+1)*\
                prod((fac(j+k)/fac(j-k) for k in ks),start=F(1))
        self.top=top
        self.qi=qi;self.fac=fac
    def h(self,n,k):return self.F(-1)**k*self.fac(n-k)/(self.fac(k)**2*self.fac(n+k+1))
    def scale(self,n):return self.v**(-2*n*(n+2))/self.qi(n+1)
    def U(self,n):return self.F(-1)**(n+1)*self.fac(2*n+2)/self.fac(n+1)**2
    def shape(self,n,kind,k):
        x=self.v**(2*k)
        return self.F(1) if kind==0 else 1/(x-1/(self.v**(2*n+4))) if kind==1 else 1/(x-1/self.v**2)
    @lru_cache(None)
    def first44(self,n,k2,k3):
        F=self.F;ch=self.channel;top=self.top
        middle=[ch(2,n,(k2,k3)),top(2,n,(k2,k3))]
        tail=[ch(-3,n,(k3,)),top(-3,n,(k3,))]
        pref=self.scale(n)*self.h(n,k2)*self.h(n,k3);rows=[]
        for a,b,kind in INCIDENT:
            for c in range(2):
                for d in range(2):
                    volume=sum((self.h(n,k1)*self.shape(n,kind,k1)*
                        (top(2,n,(k1,)) if a else ch(2,n,(k1,)))*
                        (top(-1,n,(k1,k2)) if b else ch(-1,n,(k1,k2)))
                        for k1 in range(n+1)),F(0))
                    rows.append(pref*volume*middle[c]*tail[d])
        child=pref*self.U(n)*top(2,n,())*top(-1,n,(k2,))
        rows += [child*middle[c]*tail[d] for c in range(2) for d in range(2)]
        return vector(F,rows)
    @lru_cache(None)
    def born11(self,n,k2):
        F=self.F;ch=self.channel;top=self.top
        pref=self.scale(n)*self.U(n)*self.h(n,k2)*top(2,n,(k2,))*top(-3,n,())
        rows=[]
        for a,b,kind in INCIDENT:
            rows.append(pref*sum((self.h(n,k1)*self.shape(n,kind,k1)*
                (top(2,n,(k1,)) if a else ch(2,n,(k1,)))*
                (top(-1,n,(k1,k2)) if b else ch(-1,n,(k1,k2)))
                for k1 in range(n+1)),F(0)))
        rows.append(pref*self.U(n)*top(2,n,())*top(-1,n,(k2,)))
        return vector(F,rows)
    def coupled174(self,n,k3,B):
        f=self.fiber;b=f.born;F=self.F
        first=[self.first44(n,k2,k3) for k2 in range(n+1)]
        moments=sum((B.apply_map(lambda x:b.at(x,self.v**(2*k2))).change_ring(F)*first[k2]
            for k2 in range(n+1)),vector(F,130))
        return vector(F,list(moments)+[first[0][i] for i in self.lowerkeep]+
                      [first[n][i] for i in self.terminalkeep])
    def source(self,new=False):
        f=self.fiber;b=f.born;F=self.F;n=f.n+int(new)
        B=f.Bnext if new else f.B;shapes=f.next_shapes if new else f.shapes
        frame=f.frame_new if new else f.frame_old;future=f.future_new if new else f.future_old
        states=[self.coupled174(n,k3,B) for k3 in range(n+1)]
        banks=[]
        for j in [0,1,2,3,4,6]:
            banks+=list(sum((f.at(shapes[j],self.v**(2*k3))*ss for k3,ss in enumerate(states)),vector(F,174)))
        framev=sum((f.at(shapes[5],self.v**(2*k3))*(frame*ss)
                    for k3,ss in enumerate(states)),vector(F,12))
        futurev=sum((f.at(shapes[7],self.v**(2*k3))*(future*ss)
                     for k3,ss in enumerate(states)),vector(F,12))
        bornstates=[self.born11(n,k2) for k2 in range(n+1)]
        bshapes=b.next_shapes if new else b.shapes;bornmoments=[]
        for shape in bshapes:
            bornmoments+=list(sum((b.at(shape,self.v**(2*k2))*ss for k2,ss in enumerate(bornstates)),vector(F,11)))
        result=vector(F,banks+list(framev)+list(futurev)+list(states[0])+bornmoments+
                      list(bornstates[0])+list(bornstates[-1]))
        if len(result)!=1319 or result[0]!=self.value(n):
            raise ArithmeticError('direct finite source/physical coordinate definition differs')
        return result,states,bornstates


def full_pullback(f,incoming):
    F=f.F;b=f.born;KY=b.K;e=f.e
    weighted=f.weighted(incoming[:1068],new=True);literal=weighted*f.C
    coeff,flux,lower,upper=f.reduce(literal)
    created=weighted.apply_map(lambda x:f.at(x,f.q*e)).change_ring(F)
    created_box=created[:130].change_ring(KY)*f.Bnext*f.Enext
    created_box_color=created_box*b.C
    old_top_box=upper[:130].change_ring(KY)*f.B*f.E
    created_lower=created[130:162]*f.Elnext.apply_map(lambda x:b.at(x,F(1))).change_ring(F)*b.C0
    old_top_lower=upper[130:162]*f.El.apply_map(lambda x:b.at(x,F(1))).change_ring(F)
    born_top=created_box.apply_map(lambda x:b.at(x,f.q*e)).change_ring(F)
    born_top+=created[162:]*f.Eunext.apply_map(lambda x:b.at(x,f.q*e)).change_ring(F)
    created_diagonal=born_top*b.D
    old_top_terminal=upper[162:]*f.Eu.apply_map(lambda x:b.at(x,e)).change_ring(F)
    new_born_weight=vector(KY,11)
    for j,h in enumerate(b.next_shapes):new_born_weight+=incoming[1242+11*j:1242+11*(j+1)].change_ring(KY)*h
    old_box=created_box_color+old_top_box+new_born_weight*b.C
    new_born_diagonal=new_born_weight.apply_map(lambda x:b.at(x,f.q*e)).change_ring(F)*b.D
    birth_coeff,birth_flux,birth_lower,birth_upper=b.reduce(old_box)
    born_lower=created_lower+old_top_lower+birth_lower+incoming[1297:1308]*b.C0
    born_terminal=created_diagonal+old_top_terminal+new_born_diagonal+birth_upper+incoming[1308:]*b.D
    lower_direct=incoming[1068:1242]*f.C0
    outgoing=vector(F,list(coeff)+list(lower+lower_direct)+list(birth_coeff)+list(born_lower)+list(born_terminal))
    recipe=dict(new_weighted174=weighted,new_third_integrand174=literal,third_flux174=flux,
        old_main_moment1068=coeff,third_lower174=lower,third_contracted_upper174=upper,
        genuine_created_endpoint174=created,created_born_box11=created_box,
        created_born_box_color11=created_box_color,old_contracted_upper_born_box11=old_top_box,
        created_lower_born11=created_lower,old_contracted_upper_lower11=old_top_lower,
        true_new_born_top11=born_top,created_diagonal_terminal11=created_diagonal,
        old_contracted_upper_terminal11=old_top_terminal,new_born_weight11=new_born_weight,
        new_born_diagonal_terminal11=new_born_diagonal,combined_old_born_box11=old_box,
        born_flux11=birth_flux,old_born_moment55=birth_coeff,born_lower_primitive11=birth_lower,
        born_contracted_upper11=birth_upper,direct_lower174=lower_direct,
        total_born_lower11=born_lower,total_born_terminal11=born_terminal)
    return outgoing,recipe


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--n',type=int,choices=[2,3],required=True)
    args=ap.parse_args();started=time.perf_counter();stem='actual_physical_e0_pullback_n'+str(args.n)
    destination=OUT/(stem+'.sobj');jp=OUT/(stem+'.json')
    if destination.exists() or jp.exists():raise ValueError('preserve completed selected physical pullback')
    rawpath=ROOT/'out/qholo/8_11_ahat.json'
    if origin(rawpath)['sha256']!=RAW_SHA:raise ValueError('unchanged raw operator pin differs')
    lp=OUT/'actual_integrated_second_face_source_recipe_selected_row3.json';tp=OUT/'actual_integrated_terminal_constraint.json'
    lower=json.loads(lp.read_text());terminal=json.loads(tp.read_text())
    lowerkeep=list(map(int,lower['lower']['source44_selectors']));terminalkeep=list(map(int,terminal['retained_indices']))
    data=OriginalData();f=ActualFiber(data,args.n);F=f.F;b=f.born
    print(json.dumps(dict(stage='single_physical_fiber_loaded',n=args.n,seconds=time.perf_counter()-started)),flush=True)
    incoming=vector(F,1319);incoming[0]=1
    outgoing,recipe=full_pullback(f,incoming);other,_=f.pullback(incoming)
    if outgoing!=other:raise ArithmeticError('full face decomposition differs from immutable ActualFiber pullback')
    direct=FiniteSources(f,lowerkeep,terminalkeep)
    old,old174,oldborn=direct.source();new,new174,newborn=direct.source(new=True)
    frozen=load(str(OUT/'actual_integrated_augmented_color1319_n2.sobj'))
    if (args.n==2 and (old!=frozen['actual_old1319'] or new!=frozen['actual_new1319'])) or (args.n==3 and old!=frozen['actual_new1319']):
        raise ArithmeticError('direct independent finite boxes differ from retained actual source')
    oldvalue=outgoing.dot_product(old);newvalue=incoming.dot_product(new)
    if oldvalue!=newvalue:raise ArithmeticError('selected physical finite source pullback fails')
    Cpoint=[];Mpoint=[];Bpoint=[]
    for k,ss in enumerate(old174):
        z=f.v**(2*k)
        predicted=recipe['new_third_integrand174'].apply_map(lambda x:f.at(x,z)).dot_product(ss)
        if predicted!=new174[k][0]:raise ArithmeticError('selected coupled174 color source fails on an actual old-box point')
        Cpoint.append(dict(index=k,actual_old_box_integrand=int(predicted),actual_new_source_readout=int(new174[k][0])))
        if k<args.n:
            shifted=recipe['third_flux174'].apply_map(f.shift).apply_map(lambda x:f.at(x,z))
            literal_value=shifted.dot_product(old174[k+1]);coefficient_value=(recipe['third_flux174'].apply_map(f.shift)*f.M).apply_map(lambda x:f.at(x,z)).dot_product(ss)
            if literal_value!=coefficient_value:raise ArithmeticError('selected third primitive source transport fails inside actual box')
            Mpoint.append(dict(index=k,actual_next_flux_value=int(literal_value),original_transported_flux_value=int(coefficient_value)))
    for k,ss in enumerate(oldborn):
        y=f.v**(2*k);weight=recipe['created_born_box11'].apply_map(lambda x:b.at(x,y))
        before=(recipe['created_born_box_color11']).apply_map(lambda x:b.at(x,y)).dot_product(ss)
        after=weight.dot_product(newborn[k])
        if before!=after:raise ArithmeticError('selected born3 color source fails on an actual old-box point')
        Bpoint.append(dict(index=k,original_born_box_color=int(before),actual_new_born_source=int(after)))
    topnew=recipe['true_new_born_top11'].dot_product(newborn[-1]);topold=recipe['created_diagonal_terminal11'].dot_product(oldborn[-1])
    if topnew!=topold:raise ArithmeticError('selected genuine born diagonal endpoint fails')
    created_actual=recipe['genuine_created_endpoint174'].dot_product(new174[-1])
    created_bridge=sum((recipe['created_born_box11'].apply_map(lambda x:b.at(x,f.v**(2*k))).dot_product(ss)
                       for k,ss in enumerate(newborn)),F(0))
    if created_actual!=created_bridge:raise ArithmeticError('genuine new third endpoint birth bridge fails')
    third_old_sum=sum((recipe['new_third_integrand174'].apply_map(lambda x:f.at(x,f.v**(2*k))).dot_product(ss)
                       for k,ss in enumerate(old174)),F(0))
    third_reduced=recipe['old_main_moment1068'].dot_product(old[:1068])
    third_lower=recipe['third_lower174'].dot_product(old174[0]);third_upper=recipe['third_contracted_upper174'].dot_product(old174[-1])
    born_old_sum=sum((recipe['combined_old_born_box11'].apply_map(lambda x:b.at(x,f.v**(2*k))).dot_product(ss)
                     for k,ss in enumerate(oldborn)),F(0))
    born_reduced=recipe['old_born_moment55'].dot_product(old[1242:1297])
    born_lower=recipe['born_lower_primitive11'].dot_product(oldborn[0]);born_upper=recipe['born_contracted_upper11'].dot_product(oldborn[-1])
    if third_old_sum!=third_reduced+third_lower+third_upper or born_old_sum!=born_reduced+born_lower+born_upper:
        raise ArithmeticError('actual two finite telescopes lose a genuine contracted face')
    ledger={k:int(x) for k,x in dict(old_third_integrand_sum=third_old_sum,old_third_reduced_moments=third_reduced,
        genuine_third_lower=third_lower,genuine_third_contracted_upper=third_upper,
        true_new_third_created=created_actual,combined_old_born_integrand_sum=born_old_sum,
        old_born_reduced_moments=born_reduced,genuine_born_lower=born_lower,genuine_born_contracted_upper=born_upper,
        true_new_born_diagonal_top=topnew,actual_old_outgoing=oldvalue,actual_new_physical=newvalue).items()}
    catalog=LiteralCatalog(F)
    vectors={name:dict(dimension=len(r),entries=catalog.row(r)) for name,r in recipe.items()}
    flux_support=[i for i,x in enumerate(recipe['third_flux174']) if x]
    selectedM=matrix(f.K,174,174,{(i,j):x for i in flux_support for j,x in enumerate(f.M.row(i)) if x})
    matrices={name:catalog.matrix(A) for name,A in dict(third_index174=selectedM,
        born_index11=b.M,born_color11=b.C,born_diagonal11=b.D,
        selected_basis130x44=f.B,next_selected_basis130x44=f.Bnext,
        endpoint44x11=f.E,next_endpoint44x11=f.Enext,
        lower_endpoint32x11=f.El,next_lower_endpoint32x11=f.Elnext,
        terminal_endpoint12x11=f.Eu,next_terminal_endpoint12x11=f.Eunext,
        old_frame12x174=f.frame_old,next_frame12x174=f.frame_new,
        old_future12x174=f.future_old,next_future12x174=f.future_new).items()}
    # Export only the original generic third connection rows used by this
    # primitive, plus the original physical color row.  These coefficient
    # pins are separate from reconstructing the still-specialized flux.
    original_catalog=[];original_ids={}
    def original_fraction(x):
        if x not in original_ids:
            def poly(p):return [[list(map(int,ex)),str(c.numerator()),str(c.denominator())]
                                for ex,c in sorted(p.dict().items())]
            original_ids[x]=len(original_catalog)
            original_catalog.append(dict(numerator=poly(x.numerator()),denominator=poly(x.denominator())))
        return original_ids[x]
    original_color=[[i,original_fraction(x)] for i,x in enumerate(data.C.row(0)) if x]
    original_index=[[i,j,original_fraction(x)] for i in flux_support for j,x in enumerate(data.M.row(i)) if x]
    shapeids=dict(third_old=[catalog.add(x) for x in f.shapes],third_new=[catalog.add(x) for x in f.next_shapes],
                  born_old=[catalog.add(x) for x in b.shapes],born_new=[catalog.add(x) for x in b.next_shapes])
    vals=dict(actual_old_source1319=list(map(int,old)),actual_new_source1319=list(map(int,new)),
        actual_old_coupled174=[list(map(int,x)) for x in old174],actual_new_coupled174=[list(map(int,x)) for x in new174],
        actual_old_born11=[list(map(int,x)) for x in oldborn],actual_new_born11=[list(map(int,x)) for x in newborn])
    report=dict(status='selected_physical_e0_actual_finite_source_pullback_replayed',n=args.n,next_n=args.n+1,
        prime=1000003,v=4,source_blocks=[1068,174,55,11,11],raw_operator_sha256=RAW_SHA,raw_integer_rows=457100,
        incoming_source_coordinate=0,incoming_is_actual_physical_e0=True,raw_seed_use='Linearity multiplies this e0 transition by the unchanged literal offset13 coefficient; raw14 Horner bindings remain explicit.',
        raw_target_divided=False,actual_old_functional_value=int(oldvalue),actual_new_physical_value=int(newvalue),
        selected_actual_color_point_replays=len(Cpoint),selected_actual_third_flux_interior_replays=len(Mpoint),
        selected_actual_born_color_point_replays=len(Bpoint),genuine_diagonal_top_value=int(topnew),
        genuine_created_third_endpoint_value=int(created_actual),exact_local_coefficient_coordinate_replays=185,
        all_genuine_lower_upper_created_child_born3_and_born23_terms_retained=True,
        original_source_fingerprints=data.fingerprints,selector_sources=[origin(lp),origin(tp)],
        literal_fraction_count=len(catalog.records),characteristic_zero=False,
        actual_generic_selected_color_and_flux_kernel_binding_complete=False,
        target_invariant_collection_proved=False,ann_all_proved=False,seconds=time.perf_counter()-started)
    obligations=[
        dict(name='selected_C174_physical_row',status='finite-source replay only',scope='all n and k3<=n',
             needed='Derive the physical coupled color row from actual first-source color and its finite k2 primitive, both contracted faces and true new k2 term.'),
        dict(name='selected_M174_third_flux',status='finite-source replay only',scope='k3<n',
             needed='Bind exactly the nonzero third_flux174 combination to actual selected moment source transport; actual source44 strict laws alone do not prove M174.'),
        dict(name='born3_selected_color',status='finite-source replay only',scope='k2<=n',
             needed='Prove created_born_box11 times the original born C11 on the genuine finite born source, retaining true first child and gauge.'),
        dict(name='born3_selected_diagonal_top',status='finite-source replay only',scope='true new k2=n+1',
             needed='Prove true_new_born_top11 times new endpoint equals created_diagonal_terminal11 times actual old born endpoint; no raw weighted pole evaluation.'),
        dict(name='true_endpoint_bridges',status='existing kernel source laws; selected coefficient contractions still required',
             needed='Use original E44, El32, Eu12 source bindings and contract primitives before terminal evaluation.'),
        dict(name='original_coefficients_and_guards',status='retained exact input pins; generic selected recipe reconstruction still required',
             needed='Reconstruct selected coefficient/flux fractions over QQ(v,N), preserve original preproduct guards, prove regular starting indices and raw14 Horner coefficient bindings.'),
        dict(name='target_closure_and_initials',status='open',
             needed='Independent invariant family containing unchanged raw target, actual initial/prefix values and singular indices; no Ann/source-zero premise.')]
    portable=dict(schema='actual.physical.e0.selected.pullback.finite.recipe.v1',report=report,
        field=dict(prime=1000003,v=4,N=int(f.N),q=int(f.q),old_endpoint=int(f.e),future_endpoint=int(f.x0)),
        variables=dict(third='Z=(v^k3)^2',born='Y=(v^k2)^2'),literal_fraction_catalog=catalog.records,
        original_third_coefficient_variables=['v','N','Z'],original_third_fraction_catalog3=original_catalog,
        original_physical_color_row174=original_color,original_selected_third_index_entries=original_index,
        original_selected_third_index_rows=flux_support,
        vectors=vectors,matrices=matrices,shape_fraction_ids=shapeids,lower_source44_selectors=lowerkeep,
        terminal_source44_selectors=terminalkeep,incident_source_recipe=[list(r) for r in INCIDENT],
        outgoing1319=list(map(int,outgoing)),incoming1319=list(map(int,incoming)),finite_sources=vals,
        actual_finite_source_ledger=ledger,
        actual_selected_C174_points=Cpoint,actual_selected_M174_primitive_points=Mpoint,
        actual_selected_born_C11_points=Bpoint,local_and_face_Lean_obligations=obligations,
        source_zero_or_Ann_assumption_used=False,future_normalization_is_not_an_actual_future_source_zero_claim=True)
    atomic_save(destination,dict(incoming1319=incoming,outgoing1319=outgoing,recipe=recipe,
                                actual_old1319=old,actual_new1319=new,report=report))
    report['artifact']=origin(destination)
    temporary=jp.with_name(jp.stem+'_writing.json');temporary.write_text(json.dumps(portable,separators=(',',':'))+'\n')
    if json.loads(temporary.read_text())!=portable:raise ArithmeticError('selected finite recipe JSON readback fails')
    temporary.replace(jp)
    print(json.dumps(dict(**report,json_artifact=origin(jp))),flush=True)


if __name__=='__main__':main()
