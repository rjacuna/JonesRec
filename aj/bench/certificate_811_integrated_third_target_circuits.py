"""Factored characteristic-zero raw target on the actual old k3 box.

Use the genuine coupled174 color law and the literal first-source readout.
Keep every source denominator and both k2 faces. Matrix products, common
denominators and raw457100 coefficients remain exact unexpanded circuits.
The different new-k3 born3 box is still required by the final certificate.
"""
import hashlib,json,sys,time
from functools import lru_cache,reduce
from math import gcd
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,ZZ,load,save,matrix,vector,lcm
from certificate_811_local import OUT
from certificate_811_integrated_second_source_char0 import GenericSourceChart
from certificate_811_integrated_third_guard_cones import witness


def add_bound(a,b):
    if a is None:return b
    if b is None:return a
    return dict(degree=[max(x,y) for x,y in zip(a['degree'],b['degree'])],mass=a['mass']+b['mass'])


def multiply_bound(a,b):
    if a is None or b is None:return None
    return dict(degree=[x+y for x,y in zip(a['degree'],b['degree'])],mass=a['mass']*b['mass'])


def polynomial_bound(p,offset=0):
    if not p:return None
    return dict(degree=[max(int(a)+offset*int(b) for (a,b,c) in p.dict()),
                        int(p.degree(p.parent().gen(1))),int(p.degree(p.parent().gen(2)))],
                mass=sum(abs(int(c)) for c in p.coefficients()))


def compact_bound(a):
    return None if a is None else dict(degree=a['degree'],L1_mass_bound=str(a['mass']),L1_mass_bits=a['mass'].bit_length())


class FactoredIntegerEnvelope:
    """A literal common denominator without expanding its factor product.

    Each original fraction becomes an integer numerator, an integer unit,
    and primitive integer denominator factors. The common denominator uses
    the lcm of those units and the maximum exponent of every factor.
    A cleared numerator is retained as its exact factor circuit.
    """
    def __init__(self,entries):
        self.entries=list(entries);self.factors=[];self.factor_indices={}
        self.exponents=[];self.unit=ZZ(1);self.records=[];self.denominator_cache={}
        for entry_index,f in enumerate(self.entries):
            if entry_index and entry_index%4096==0:
                print(json.dumps(dict(phase='actual174_integer_denominator_factor_envelope',processed_entries=entry_index,
                                      total_entries=len(self.entries),primitive_factors=len(self.factors))),flush=True)
            if not f:
                self.records.append(None);continue
            scale=lcm([c.denominator() for p in [f.numerator(),f.denominator()] for c in p.coefficients()])
            numerator=f.numerator()*scale;denominator=f.denominator()*scale
            if denominator.leading_coefficient()<0:
                numerator=-numerator;denominator=-denominator;scale=-scale
            if any(c.denominator()!=1 for p in [numerator,denominator] for c in p.coefficients()):
                raise ArithmeticError('integer original fraction pair failed')
            if denominator not in self.denominator_cache:
                factors=[];product=denominator.parent()(1)
                for p,m in denominator.factor():
                    sc=lcm([c.denominator() for c in p.coefficients()])
                    pp=p*sc;content=reduce(gcd,[abs(int(c)) for c in pp.coefficients()])
                    pp=p.parent()(pp/content)
                    if pp.leading_coefficient()<0:pp=-pp
                    if any(c.denominator()!=1 for c in pp.coefficients()):
                        raise ArithmeticError('primitive integer denominator factor failed')
                    if pp not in self.factor_indices:
                        self.factor_indices[pp]=len(self.factors);self.factors.append(pp);self.exponents.append(0)
                    index=self.factor_indices[pp];multiplicity=int(m)
                    factors.append((index,multiplicity));product*=pp**multiplicity
                    self.exponents[index]=max(self.exponents[index],multiplicity)
                unit=QQ(denominator.leading_coefficient())/product.leading_coefficient()
                if unit.denominator()!=1 or unit<=0 or unit*product!=denominator:
                    raise ArithmeticError(('literal integer denominator factor reconstruction failed',
                                           dict(entry=entry_index,unit=str(unit),scale=str(scale),
                                                reconstruction_equal=unit*product==denominator)))
                self.denominator_cache[denominator]=(ZZ(unit),factors)
            unit,factors=self.denominator_cache[denominator]
            self.unit=lcm(self.unit,unit)
            self.records.append(dict(original_fraction=f,integer_pair_scale=scale,numerator=numerator,denominator=denominator,
                                     unit=unit,original_rational_denominator_unit=QQ(unit)/scale,factors=factors))
        for record in self.records:
            if record is None:continue
            record['cleared_integer_unit']=self.unit//record['unit']
            present=dict(record['factors'])
            record['missing_factors']=[(i,m-present.get(i,0)) for i,m in enumerate(self.exponents) if m>present.get(i,0)]
            # This pairwise factor identity certifies D/d exactly without
            # materializing the common product D or any cleared numerator.
            if any(present.get(i,0)>m for i,m in enumerate(self.exponents)):
                raise ArithmeticError('common denominator exponent is too small')

    def common_bound(self,offset=0):
        out=dict(degree=[0,0,0],mass=int(self.unit))
        for p,m in zip(self.factors,self.exponents):
            for _ in range(m):out=multiply_bound(out,polynomial_bound(p,offset))
        return out

    def numerator_bounds(self,offset=0):
        out=[]
        for record in self.records:
            if record is None:out.append(None);continue
            bound=polynomial_bound(record['numerator'],offset)
            bound=multiply_bound(bound,dict(degree=[0,0,0],mass=int(record['cleared_integer_unit'])))
            for i,m in record['missing_factors']:
                for _ in range(m):bound=multiply_bound(bound,polynomial_bound(self.factors[i],offset))
            out.append(bound)
        return out

    def artifact(self):
        return dict(integer_common_unit=self.unit,primitive_integer_factors=self.factors,
                    common_factor_multiplicities=self.exponents,original_fraction_records=self.records,
                    common_denominator_product_expanded=False,cleared_numerator_products_expanded=False)

    def portable_denominators(self,columns):
        def terms(p):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()]
        denominators=[];indices={};coordinates=[]
        for coordinate,record in enumerate(self.records):
            if record is None:continue
            denominator=record['original_fraction'].denominator()
            if denominator not in indices:
                unit=record['original_rational_denominator_unit'];indices[denominator]=len(denominators)
                denominators.append(dict(literal_original_denominator_terms=terms(denominator),rational_unit=[str(unit.numerator()),str(unit.denominator())],
                                         primitive_integer_factor_multiplicities=[list(pair) for pair in record['factors']]))
            coordinates.append([coordinate//columns,coordinate%columns,indices[denominator]])
        return dict(primitive_integer_factors=[dict(index=i,literal_terms=terms(p)) for i,p in enumerate(self.factors)],
                    integer_common_unit=str(self.unit),common_factor_multiplicities=self.exponents,
                    unique_original_denominators=denominators,nonzero_matrix_coordinate_denominator_indices=coordinates,
                    convention='literal original denominator = rational_unit * product primitive_integer_factor^multiplicity',
                    exact_integer_pair_factor_reconstructions_checked=True)


def main():
    start=time.perf_counter();rawpath=ROOT/'out/qholo/8_11_ahat.json'
    immutable_sha='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'
    if hashlib.sha256(rawpath.read_bytes()).hexdigest()!=immutable_sha:
        raise ArithmeticError('fixed raw Ahat identity changed')
    paths=[OUT/'actual_integrated_third_color_char0.sobj',OUT/'actual_integrated_affine56_constraint.sobj',
           OUT/'actual_integrated_second_lower_relations.sobj',OUT/'actual_integrated_terminal_constraint.sobj',
           OUT/'actual_integrated_third_source_char0.sobj']
    color,first,lower,terminal,index_source=[load(str(p)) for p in paths]
    if not color['report']['complete']:raise ArithmeticError('full actual color130 transport required')
    chart=GenericSourceChart(first).build();K=chart.K;P=chart.P;v,N,Z=map(K,P.gens());L=chart.L
    C=color['coupled_color_transport174'].change_ring(K)
    def scalar(f):
        g=chart.embed(f)
        if g.numerator().degree()>0 or g.denominator().degree()>0:
            raise ArithmeticError('actual face embedding retains integrated index')
        return K(g.numerator()[0])/g.denominator()[0]
    El=lower['physical44_embedding'].apply_map(scalar).change_ring(K)
    Eu=terminal['physical44_embedding'].apply_map(scalar).change_ring(K)
    readout_flux=chart.corrections.row(0)
    lo=readout_flux.apply_map(lambda f:chart.at(f,1))*El
    up=(readout_flux.apply_map(chart.shift)*chart.M*Eu.change_ring(L)).apply_map(lambda f:chart.at(f,N**2))
    readout=vector(K,list(chart.projection.row(0))+list(-lo)+list(up))
    literal=vector(L,44);literal[0]=1
    if literal!=chart.delta(readout_flux)+chart.projection.row(0).change_ring(L)*chart.B:
        raise ArithmeticError('literal original first-source readout44 replay failed')
    ce=FactoredIntegerEnvelope(C.list());re=FactoredIntegerEnvelope(readout)
    index_matrix=index_source['coupled_third_transport174'].change_ring(K)
    te=FactoredIntegerEnvelope(index_matrix.list())
    pe=FactoredIntegerEnvelope(chart.projection.list())
    print(json.dumps(dict(phase='actual174_factored_integer_envelopes',color_nonzero=sum(bool(f) for f in C.list()),color_factors=len(ce.factors),readout_factors=len(re.factors),seconds=time.perf_counter()-start)),flush=True)
    guards=[]
    for name,envelope in [('original_color174',ce),('original_readout174',re)]:
        for p in envelope.factors:
            w=witness(p,'closed','all');cases=[w] if w['success'] else [witness(p,'closed','zero'),witness(p,'closed','positive')]
            guards.append(dict(source_key=name,factor=str(p),scope='0<=k3<=n',
                               literal_factor_terms=[[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in p.dict().items()],
                               cases=cases,all_natural_cases_have_witness=all(c['success'] for c in cases)))
    guard_report=dict(status='actual174_color_and_readout_char0_guard_witnesses_exported',variables=['v','N','X3'],
                      actual_substitution='N=v^n; X3=v^(2*k3)',scope='0<=k3<=n',records=guards,
                      total_factor_records=len(guards),all_derived_guard_cases_witnessed=all(r['all_natural_cases_have_witness'] for r in guards),
                      original_preproduct_guards_remain_required=True,kernel_guard_binding_complete=False,ann_all_proved=False)
    (OUT/'actual_integrated_third_color_readout_guard_cones.json').write_text(json.dumps(guard_report,indent=2)+'\n')
    denominator_report=dict(status='actual174_literal_denominator_products_char0_exported',variables=['v','N','X3'],
                            source_color_artifact_sha256=hashlib.sha256(paths[0].read_bytes()).hexdigest(),
                            source_index_artifact_sha256=hashlib.sha256(paths[-1].read_bytes()).hexdigest(),
                            color174=dict(scope='0<=k3<=n',**ce.portable_denominators(174)),
                            readout174=dict(scope='0<=k3<=n',**re.portable_denominators(174)),
                            third_index174=dict(scope='0<=k3<n',**te.portable_denominators(174)),
                            second_projection=dict(scope='0<=k3<=n',**pe.portable_denominators(130)),
                            original_source_preproduct_guards_remain_required=True,kernel_denominator_binding_complete=False,ann_all_proved=False)
    (OUT/'actual_integrated_third_denominator_products_char0.json').write_text(json.dumps(denominator_report,indent=2)+'\n')
    raw=json.loads(rawpath.read_text())['coefficients']
    if len(raw)!=457100:raise ArithmeticError('fixed raw Ahat row count changed')
    emax=max(e for d,j,e,c in raw);jmax=max(j for d,j,e,c in raw)
    operator_terms=[[] for _ in range(14)]
    for d,j,e,c in raw:operator_terms[d].append((2*(emax-e),2*(jmax-j),int(c)))
    operator_bounds=[dict(degree=[max(a for a,b,c in terms),max(b for a,b,c in terms),0],mass=sum(abs(c) for a,b,c in terms)) for terms in operator_terms]
    dc=[ce.common_bound(s) for s in range(13)];dr=[re.common_bound(s) for s in range(14)]
    colors=[ce.numerator_bounds(s) for s in range(13)];readouts=[re.numerator_bounds(s) for s in range(14)]
    target=[None]*174;row_bounds=[];recipes=[]
    for d in range(14):
        row=readouts[d]
        for s in range(d-1,-1,-1):
            updated=[None]*174
            for i,a in enumerate(row):
                if a is None:continue
                for j,b in enumerate(colors[s][174*i:174*(i+1)]):
                    updated[j]=add_bound(updated[j],multiply_bound(a,b))
            row=updated
        multiplier=operator_bounds[d]
        for s in range(d,13):multiplier=multiply_bound(multiplier,dc[s])
        for s in range(14):
            if s!=d:multiplier=multiply_bound(multiplier,dr[s])
        row_bounds.append(row)
        for j,a in enumerate(row):target[j]=add_bound(target[j],multiply_bound(multiplier,a))
        recipes.append(dict(raw_offset=d,readout_color_shift=d,color_product_offsets=list(range(d-1,-1,-1)),
                            missing_color_denominator_offsets=list(range(d,13)),missing_readout_denominator_offsets=[s for s in range(14) if s!=d],
                            raw_integer_monomial_count=len(operator_terms[d]),raw_integer_coefficient_bound=compact_bound(operator_bounds[d])))
    common=dict(degree=[0,0,0],mass=1)
    for a in dc+dr:common=multiply_bound(common,a)
    # Evaluate the original rational circuits on the actual old k3 box.
    # This is an independent finite diagnostic, not a specialization lift.
    ledger=load(str(OUT/'actual_integrated_third_target_ledger_n2.sobj'))
    F=ledger['k3_box_rows'][0]['actual_source174'].base_ring();vf=F(4);nf=2;Nf=vf**nf
    weights=[F(0)]*14
    for d,j,e,c in raw:weights[d]+=F(c)*vf**(-2*e)*Nf**(-2*j)
    @lru_cache(None)
    def vpower(exponent):return vf**exponent
    @lru_cache(None)
    def specialized_polynomial(p,offset,k3):
        return sum((F(c)*vpower(a+(nf+offset)*b+2*k3*c3) for (a,b,c3),c in p.dict().items()),F(0))
    def specialize(f,offset,k3):
        den=specialized_polynomial(f.denominator(),offset,k3)
        if not den:raise ArithmeticError('factored raw target original denominator fails on actual lattice')
        return specialized_polynomial(f.numerator(),offset,k3)/den
    comparisons=0;diagnostics=[];literal_equalities=0
    for saved in ledger['k3_box_rows']:
        k3=saved['k3'];steps=[C.apply_map(lambda f:specialize(f,s,k3)).change_ring(F) for s in range(13)]
        assembled=vector(F,174)
        for d in range(14):
            row=vector(F,[specialize(f,d,k3) for f in readout])
            for s in range(d-1,-1,-1):row=row*steps[s]
            assembled+=weights[d]*row
        value=assembled.dot_product(saved['actual_source174'])
        if value!=F(saved['assembled_target']):raise ArithmeticError('coupled color readout raw target differs from actual old k3-box sum')
        equal=sum(a==b for a,b in zip(assembled,saved['target174']));literal_equalities+=equal;comparisons+=174
        diagnostics.append(dict(k3=saved['k3'],original_guarded_circuit_target=list(map(int,assembled)),
                                literal_existing_chart_equal_coordinates=equal,actual_source_contraction=int(value)))
        print(json.dumps(dict(phase='actual174_factored_target_lattice_replay',k3=saved['k3'],equal_existing_coordinates=equal,
                              actual_source_contraction=int(value),seconds=time.perf_counter()-start)),flush=True)
    total=sum((F(r['actual_source_contraction']) for r in diagnostics),F(0))
    if total!=F(375855):raise ArithmeticError('actual old k3 box target total changed')
    report=dict(status='actual174_raw_target_char0_factored_circuits_retained',variables=['v','N','X3'],
                input_artifacts=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in paths],
                raw_operator_sha256=immutable_sha,raw_integer_rows=len(raw),raw_order=13,
                source_dimension=174,source_blocks=[130,32,12],literal_readout_original44_rational_replays=1,
                color_original_fraction_count=sum(bool(f) for f in C.list()),readout_original_fraction_count=sum(bool(f) for f in readout),
                color_primitive_integer_denominator_factor_count=len(ce.factors),readout_primitive_integer_denominator_factor_count=len(re.factors),
                third_index_primitive_integer_denominator_factor_count=len(te.factors),
                color_integer_common_unit=str(ce.unit),readout_integer_common_unit=str(re.unit),
                third_index_integer_common_unit=str(te.unit),third_index_common_denominator_bound=compact_bound(te.common_bound()),
                second_projection_primitive_integer_denominator_factor_count=len(pe.factors),
                second_projection_common_denominator_bound=compact_bound(pe.common_bound()),
                color_common_denominator_bound=compact_bound(ce.common_bound()),readout_common_denominator_bound=compact_bound(re.common_bound()),
                common_target_denominator_bound=compact_bound(common),raw_common_laurent_clear_exponents=[2*emax,2*jmax],
                target_numerator_degree_max=[max(a['degree'][i] for a in target if a) for i in range(3)],
                target_numerator_L1_mass_bits_max=max(a['mass'].bit_length() for a in target if a),
                target_coordinate_budgets=[compact_bound(a) for a in target],ordered_term_recipes=recipes,
                actual_n2_lattice_coefficient_diagnostics=comparisons,literal_existing_chart_equal_coordinates=literal_equalities,
                actual_n2_old_k3_box_total=int(total),actual_n2_diagnostics=diagnostics,
                both_k2_faces_and_true_color_creation_retained=True,common_denominator_factor_products_not_expanded=True,
                target_polynomial_not_expanded=True,characteristic_zero_exact_circuit_budgets=True,
                actual_domain='old k3 box0<=k3<=n; color products n through n+13 with updated true k2 boxes',
                different_born3_k2_box_and_born23_endpoint_still_required=True,
                full_coupled_target_flux_found=False,kernel_circuit_binding_complete=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact=dict(field=K,original_color174=C,original_readout174=readout,original_readout_second_flux44=readout_flux,
                  original_third_index174=index_matrix,factored_integer_third_index_envelope=te.artifact(),
                  original_second_projection=chart.projection,factored_integer_second_projection_envelope=pe.artifact(),
                  factored_integer_color_envelope=ce.artifact(),factored_integer_readout_envelope=re.artifact(),
                  raw_integer_laurent_cleared_terms=operator_terms,raw_common_laurent_clear_exponents=(2*emax,2*jmax),
                  ordered_row_bounds=row_bounds,target_coordinate_bounds=target,report=report)
    stem='actual_integrated_third_raw_target_circuits_char0';save(artifact,str(OUT/(stem+'.sobj')))
    path=OUT/(stem+'.json');path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['target_coordinate_budgets','actual_n2_diagnostics','ordered_term_recipes','input_artifacts']}),flush=True)


if __name__=='__main__':main()
