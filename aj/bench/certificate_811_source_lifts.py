"""Export physical full16 basis lifts and omitted forcing of local quotients.

Restricted quotient identities are exact only after discarding higher
source sectors. Here each first-axis correction is a real full16 row;
its actual weighted transport produces explicitly retained forcing.
No quotient matrix is silently identified with the complete source law.
"""
import json,sys,time,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT

def main():
    st=time.perf_counter();network=load(str(OUT/'network_flat_state.sobj'))
    positive=load(str(OUT/'component2_cut_quotient.sobj'));negative=load(str(OUT/'component4_quotient_formal.sobj'))
    P=PolynomialRing(QQ,names=('v','N','X1','X2','X3'));K=P.fraction_field();v,N,X,Y,Z=map(K,P.gens());p=1/(v**4*N**2);s=1/v**2
    def actual(f):
        def pol(a):
            if any(c%2 or d%2 or e%2 for aa,b,c,d,e in a.dict()):raise ArithmeticError('actual source incident exponents are odd')
            return P({(int(aa),int(b),int(c)//2,int(d)//2,int(e)//2):z for (aa,b,c,d,e),z in a.dict().items()})
        return K(pol(f.numerator()))/pol(f.denominator())
    def coefficient(f):
        # QQ(v,N,X2,X3) first quotient coefficient field.
        def pol(a):return P({(int(aa),int(b),0,int(c),int(d)):z for (aa,b,c,d),z in a.dict().items()})
        return K(pol(f.numerator()))/pol(f.denominator())
    def nested(f):
        def pol(a):return sum((coefficient(c)*X**i for i,c in enumerate(a.list())),K(0))
        return pol(f.numerator())/pol(f.denominator())
    def shifted(f,direction):
        xs=[v,N,X,Y,Z];xs[[2,3,4,1][direction]]*=v**2 if direction<3 else v
        return K(f.numerator()(*xs))/f.denominator()(*xs)
    transports=[]
    for direction,a in enumerate(network['transports']):
        scale=network['scalar_index_ratios'][direction] if direction<3 else network['scalar_color_ratio']
        transports.append(a.apply_map(lambda f:actual(scale*f)).change_ring(K))
    def physical_basis(states,shapes):
        rows=[]
        for state,shape in zip(states,shapes):
            row=vector(K,16);row[state]=shape;rows.append(row)
        return matrix(K,rows)
    cuts={};exact_restricted=0;nonzero_higher=0
    for name,source,states,shapes,directions in [
        ('positive_middle',positive,[0,0,2,2],[1,1/(X-p),1,1/(X-p)],[1,2]),
        ('negative_middle',negative,[0,0,4,4,4],[1,1/(X-p),1,X,1/(X-p)],[1,2,3])]:
        S=physical_basis(states,shapes);records=[];source_sector=sorted(set(states))
        for d in directions:
            A=source['blocks'][d-1] if name=='positive_middle' else source['connections'][d-1]
            A=A.apply_map(coefficient).change_ring(K)
            for row in range(S.nrows()):
                F=vector(K,16)
                if name=='positive_middle':
                    for rec in source['records']:
                        if rec['direction']==d+1 and rec['source_state']==states[row] and rec['basis_index']==row%2:
                            F[rec['target_state']]+=nested(rec['correction_flux'])
                else:
                    rec=next(r for r in source['records'] if r['direction']==d+1 and r['basis_index']==row)
                    F[0]=nested(rec['lower_flux']);F[4]=nested(rec['upper_flux'])
                original=S.row(row).apply_map(lambda f:shifted(f,d))*transports[d]
                first_difference=F.apply_map(lambda f:shifted(f,0))*transports[0]-F
                retained=A.row(row)*S;higher=original-first_difference-retained
                if any(higher[i] for i in source_sector):raise ArithmeticError('first quotient restricted source binding fails')
                exact_restricted+=len(source_sector)
                active=[i for i,f in enumerate(higher) if f];nonzero_higher+=len(active)
                records.append(dict(direction=['k1','k2','k3','color'][d],basis_index=row,
                    original_full16_row=original,first_axis_correction_flux_full16=F,
                    actual_first_axis_difference_full16=first_difference,
                    retained_full16_row=retained,higher_forcing_full16=higher,
                    omitted_nonzero_original_coordinates=active,exact_restricted_sector_replay=True))
        cuts[name]=dict(basis_full16=S,physical_coordinate_indices=states,records=records,
            source_artifact='component2_cut_quotient.sobj' if name=='positive_middle' else 'component4_quotient_formal.sobj')
    # Every remaining quotient function has a portable physical readout.
    first=cuts['negative_middle']['basis_full16'];second_shapes=[K(1),1/(Y-p),1/(Y-s),1/(Y-s)**2]
    ambient=matrix(K,[a*row for a in second_shapes for row in first.rows()])
    chart=load(str(OUT/'component4_third_chart_formal.sobj'));indices=[chart['kept_indices'][i] for i in chart['actual_invariant_indices']]
    lifted=ambient.matrix_from_rows(indices)
    def second_coefficient(f):
        def pol(a):return P({(int(aa),int(b),0,0,int(c)):z for (aa,b,c),z in a.dict().items()})
        return K(pol(f.numerator()))/pol(f.denominator())
    def second_nested(f):
        def pol(a):return sum((second_coefficient(c)*Y**i for i,c in enumerate(a.list())),K(0))
        return pol(f.numerator())/pol(f.denominator())
    relation_records=[];negative_first_records=cuts['negative_middle']['records']
    for relation in chart['relations']:
        coefficients=vector(K,[second_coefficient(f) for f in relation['coefficients']])
        b=vector(K,[second_nested(f) for f in relation['flux']]);physical_b=b*first
        F=vector(K,16);higher=vector(K,16)
        for i,c in enumerate(b):
            rec=next(r for r in negative_first_records if r['direction']=='k2' and r['basis_index']==i)
            F+=shifted(c,1)*rec['first_axis_correction_flux_full16']
            higher+=shifted(c,1)*rec['higher_forcing_full16']
        physical_difference=physical_b.apply_map(lambda f:shifted(f,1))*transports[1]-physical_b
        first_difference=F.apply_map(lambda f:shifted(f,0))*transports[0]-F
        retained=coefficients*ambient
        if physical_difference-first_difference-retained!=higher:raise ArithmeticError('physical full16 projector relation loses higher forcing')
        relation_records.append(dict(removed_original20_coordinate=int(relation['removed_constant']),
            second_axis_flux_full16=physical_b,first_axis_correction_flux_full16=F,
            ambient_coefficient_row=coefficients,actual_second_axis_difference_full16=physical_difference,
            retained_full16_row=retained,higher_forcing_full16=higher,
            division_guard=second_coefficient(relation['division_guard'])))
    def encoded_poly(a):return [[list(map(int,e)),str(c.numerator()),str(c.denominator())] for e,c in a.dict().items()]
    def encoded(f):return dict(numerator=encoded_poly(f.numerator()),denominator=encoded_poly(f.denominator()))
    def row(f):return [dict(original_tensor_coordinate=i,value=encoded(a)) for i,a in enumerate(f) if a]
    portable_cuts={}
    for name,data in cuts.items():
        portable_cuts[name]=dict(source_artifact=data['source_artifact'],basis_full16=[row(f) for f in data['basis_full16'].rows()],records=[dict(direction=r['direction'],basis_index=r['basis_index'],original_full16_row=row(r['original_full16_row']),first_axis_correction_flux_full16=row(r['first_axis_correction_flux_full16']),actual_first_axis_difference_full16=row(r['actual_first_axis_difference_full16']),retained_full16_row=row(r['retained_full16_row']),higher_forcing_full16=row(r['higher_forcing_full16']),omitted_nonzero_original_coordinates=r['omitted_nonzero_original_coordinates']) for r in data['records']])
    report=dict(knot='8_11',actual_tensor_dimension=16,variables=list(P.variable_names()),
        exact_restricted_sector_coefficient_checks=exact_restricted,retained_nonzero_higher_forcing_coefficients=nonzero_higher,
        original0_4_second_chart_dimension=14,second_chart_original20_indices=indices,
        exact_actual_full16_projector_relations=len(relation_records),
        first_axis_transport_incident_original_coordinates=[0,4,8,12],
        full_source_quotient_identity_without_higher_forcing=False,full16_state_flux_found=False,
        boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-st)
    artifact=dict(schema='JonesRec.source_quotient.full16.lift.v1',variables=list(P.variable_names()),
        coordinate_bits=['positive_leaf','negative_middle','positive_middle','negative_leaf'],
        coordinate_index='8*b0+4*b1+2*b2+b3',identity_convention='shift_direction(S)*actualWeightedM - delta_k1(firstFlux) - quotientRow*S = explicitHigherForcing',
        cuts=portable_cuts,original0_4_second_basis_full16=[row(f) for f in lifted.rows()],
        actual_weighted_transports=[[row(f) for f in A.rows()] for A in transports],
        original0_4_second_ambient_basis_full16=[row(f) for f in ambient.rows()],
        original0_4_second_projector_relations=[dict(removed_original20_coordinate=r['removed_original20_coordinate'],
            second_axis_flux_full16=row(r['second_axis_flux_full16']),first_axis_correction_flux_full16=row(r['first_axis_correction_flux_full16']),
            ambient_coefficient_row=[encoded(f) for f in r['ambient_coefficient_row']],
            actual_second_axis_difference_full16=row(r['actual_second_axis_difference_full16']),
            retained_full16_row=row(r['retained_full16_row']),higher_forcing_full16=row(r['higher_forcing_full16']),
            division_guard=encoded(r['division_guard'])) for r in relation_records],
        second_chart_projection_provenance='component4_third_chart_formal.sobj projector20->17->14; three explicit k2 linear-flux relations with guard2X3-1',
        actual_evaluation_guards='all serialized rational denominators, original actual matrix denominators, strict shifted index domain ki<n; pole faces unresolved',
        report=report)
    save(dict(field=K,cuts=cuts,transports=transports,second_ambient_basis_full16=ambient,second_basis_full16=lifted,projector_relations=relation_records,report=report),str(OUT/'source_quotient_full16_lifts.sobj'))
    temp=OUT/'source_quotient_full16_lifts.new.json';temp.write_text(json.dumps(artifact,indent=2)+'\n');temp.replace(OUT/'source_quotient_full16_lifts.json');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
