"""Closed actual first-incident4 module of the full8_11 state.

First-index shifts preserve incidentstates[0,4,8,12] and every tailsector.
Reduce all four color-source entries with all triangular forcing retained.
Only the first direction is closed; remaining directions will act on all
all lifted functions, never on a projected tail pilot.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,GF,PolynomialRing,load,save,matrix,vector
from certificate_811_axis_reduction import reduce_first_axis
from certificate_811_component4_firstaxis import reduce_top_axis
from certificate_811_local import OUT

def reduce_upper(f,rho,v,N,Y,highest,keep_self,retain_linear=True,double_zero=False):
    L=f.parent();R=L.ring();X=R.gen();K=R.base_ring();x0=v**2*N**2;s=1/v**2;p=1/(v**4*N**2)
    def at(a,z):return a.numerator()(z)/a.denominator()(z)
    def shift(a):return L(a.numerator()(v**2*X))/a.denominator()(v**2*X)
    def delta(a):return shift(a)*rho-a
    def residue(a,z):
        if a.denominator()(z):return K(0)
        q,r=a.denominator().quo_rem(X-z)
        if r or not q(z):raise ArithmeticError('upper moving pole is not simple')
        return a.numerator()(z)/q(z)
    def normalized_pole(C,alpha,m):
        a=L(C)/(X-alpha)**m-C/(x0-alpha)**m
        if double_zero:a+=m*C*(X-x0)/(x0-alpha)**(m+1)
        return a
    t=f;b=L(0);steps=[]
    for j in range(highest,2,-1):
        beta=1/(v**(2*j)*N**2);res=residue(t,beta)
        if not res:continue
        C=v**2*res/at(rho,beta);alpha=v**2*beta;piece=normalized_pole(C,alpha,1)
        t-=delta(piece);b+=piece;steps.append(dict(kind='negative',index=j,coefficient=C))
        if not t.denominator()(beta):raise ArithmeticError('upper negative pole not removed')
    for j in range(highest,1,-1):
        alpha=v**(2*j)*N**2
        while not t.denominator()(alpha):
            denominator=t.denominator();multiplicity=0
            while not denominator(alpha):
                denominator,remainder=denominator.quo_rem(X-alpha)
                if remainder:raise ArithmeticError('positive orbit quotient not exact')
                multiplicity+=1
            C=-at(t*(X-alpha)**multiplicity,alpha)
            piece=normalized_pole(C,alpha,multiplicity)
            t-=delta(piece);b+=piece;steps.append(dict(kind='positive',index=j,multiplicity=multiplicity,coefficient=C))
    if rho.numerator().degree()!=rho.denominator().degree():raise ArithmeticError('upper infinity slope is not zero')
    lam=rho.numerator().leading_coefficient()/rho.denominator().leading_coefficient()
    while t and t.numerator().degree()-t.denominator().degree()>int(retain_linear):
        d=t.numerator().degree()-t.denominator().degree();a=t.numerator().leading_coefficient()/t.denominator().leading_coefficient();C=a/(lam*v**(2*d)-1)
        piece=L(C*(X-x0)**(2 if double_zero else 1)*X**(d-(2 if double_zero else 1)));t-=delta(piece);b+=piece;steps.append(dict(kind='infinity',degree=d,coefficient=C))
    if retain_linear and not double_zero and not t.denominator()(s):
        linear=delta(L(X-x0));multiplicity=2 if keep_self else 1
        res=at(t*(X-s)**multiplicity,s);leading=at(linear*(X-s)**multiplicity,s)
        if res:
            C=res/leading;piece=L(C*(X-x0));t-=delta(piece);b+=piece;steps.append(dict(kind='self',multiplicity=multiplicity,coefficient=C))
    poly,proper=t.numerator().quo_rem(t.denominator())
    if poly.degree()>int(retain_linear):raise ArithmeticError('upper polynomial remainder exceeds declared chart')
    proper=L(proper)/t.denominator();residues=[residue(proper,p)]
    if keep_self:
        c2=at(proper*(X-s)**2,s) if double_zero and not proper.denominator()(s) else K(0)
        c1=residue(proper-L(c2)/(X-s)**2,s)
        residues+=[c1]+([c2] if double_zero else [])
    rebuilt=L(poly)+L(residues[0])/(X-p)
    if keep_self:rebuilt+=L(residues[1])/(X-s)
    if double_zero:rebuilt+=L(residues[2])/(X-s)**2
    if rebuilt!=t:raise ArithmeticError('upper source has an unrecorded pole')
    if f!=delta(b)+rebuilt or b.numerator()(x0):raise ArithmeticError('upper exact source replay/normalization failed')
    face_factor=b/L((X-x0)**(2 if double_zero else 1))
    if not face_factor.denominator()(x0):raise ArithmeticError('flux face factor has pole at upperface')
    if double_zero and at(b.derivative(),x0):raise ArithmeticError('top joint flux upper derivative is nonzero')
    return dict(source=f,flux=b,upper_normalization_order=2 if double_zero else 1,upper_regular_factor=face_factor,remainder=[K(poly[i]) for i in range(1+int(retain_linear))]+residues,steps=steps,exact_identity=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--formal',action='store_true');ap.add_argument('--colors',type=int,default=14);ap.add_argument('--chart',choices=['regular12','boundary13'],default='boundary13');args=ap.parse_args();start=time.perf_counter()
    if args.formal:
        B=PolynomialRing(QQ,names=('v','N','X2'));K=B.fraction_field();v,N,Y=map(K,B.gens())
    else:
        B=PolynomialRing(GF(1000003),'X2');K=B.fraction_field();Y=K(B.gen());v=K(2);N=K(3)
    R=PolynomialRing(K,'X1');X=R.gen();L=R.fraction_field();network=load(str(OUT/'network_flat_state.sobj'));incident=[0,4,8,12]
    def source(f,offset=0):
        def pol(a):
            out=R(0)
            for (aa,b,c,d,e),z in a.dict().items():
                if c%2 or d%2 or e:raise ArithmeticError('firstincident coefficient odd or depends onX3')
                out+=K(z)*v**(aa+offset*b)*N**b*X**(c//2)*Y**(d//2)
            return out
        return L(pol(f.numerator()))/pol(f.denominator())
    actual=network['transports'][0];gauge=network['scalar_index_ratios'][0]
    # Exact fullsource closure: no firstindex transport leaves any incident
    # quartet, and all four tailsectors have the identical4x4 coefficients.
    closure=0
    for tail in range(4):
        sector=[i+tail for i in incident]
        if any(actual[i,j] for i in sector for j in range(16) if j not in sector):raise ArithmeticError('actual firstincident module not closed')
        for a,i in enumerate(incident):
            for b,j in enumerate(incident):
                if actual[i+tail,j+tail]!=actual[i,j]:raise ArithmeticError('actual firstincident tails do not share source law')
                closure+=1
    M=matrix(L,4,4,lambda i,j:source(gauge*actual[incident[i],incident[j]]));C=network['transports'][3]
    def shift(f):return L(f.numerator()(v**2*X))/f.denominator()(v**2*X)
    p=1/(v**4*N**2);s=1/v**2;basis=[1,1/(X-p),1,X,1/(X-p),1,1/(X-p),1/(X-s),1,X,1/(X-p),1/(X-s)]
    states=[0,0,4,4,4,8,8,8,12,12,12,12]
    if args.chart=='boundary13':basis+=[1/(X-s)**2];states+=[12]
    prefix=matrix.identity(L,4);forward=matrix.identity(L,4);fr=L(1);records=[]
    for r in range(args.colors):
        if r:
            fr*=L(v**(2*r)*N**2-X)/(v**(2*r+2)*N**2*X-1)
            Cr=matrix(L,4,4,lambda i,j:source(C[incident[i],incident[j]]/C[0,0],r-1));prefix=Cr*prefix;forward=forward*Cr
        if r in [2,3] and prefix.row(0)==forward.row(0):raise ArithmeticError('actual fullincident color order regression fails')
        original=fr*prefix.row(0);flux=vector(L,4);coeff=[];reductions=[]
        for i,state in enumerate(incident):
            forced=original[i]-sum((shift(flux[j])*M[j,i] for j in range(i)),L(0))
            if i==0:rec=reduce_first_axis(forced,M[i,i],v,N,Y,r+1)
            elif i==1:rec=reduce_top_axis(forced,M[i,i],v,N,r+1)
            else:rec=reduce_upper(forced,M[i,i],v,N,Y,r+1,keep_self=True,retain_linear=i==3,double_zero=i==3 and args.chart=='boundary13')
            flux[i]=rec['flux'];coeff+=list(rec['remainder']);reductions.append(rec)
        restored=vector(L,4)
        for c,b,state in zip(coeff,basis,states):restored[incident.index(state)]+=c*b
        if flux.apply_map(shift)*M-flux+restored!=original:raise ArithmeticError('independent closedfullincident source row replay failed')
        records.append(dict(color=r,original_source=original,flux=flux,remainder_coefficients=coeff,reductions=reductions,exact_fullincident_source_identity=True))
        save(dict(field=K,actual_incident_connection=M,incident_coordinates=incident,basis=list(map(L,basis)),basis_physical_states=states,records=records,partial=True,chart_version=args.chart,all_requested_colors_complete=False,ann_all_proved=False),str(OUT/('fullincident_'+args.chart+'_firstaxis_'+('formal' if args.formal else 'fiber')+'_prefix.sobj')))
        print(json.dumps(dict(phase='closed_fullincident_firstaxis_color',color=r,remainder_dimension=len(coeff),seconds=time.perf_counter()-start)),flush=True)
    report=dict(knot='8_11',actual_closed_incident_coordinates=incident,actual_tail_sectors=4,exact_actual_sector_closure_equalities=closure,
        chart_version=args.chart,firstincident_quotient_dimension=len(basis),full16_firstaxis_lifted_dimension=4*len(basis),colors=len(records),
        positive_leaf_chart='constant/base/self; nonresonant infinity guards X2*v^(2*d)-1 with d>0',
        formal_parameters=['v','N','X1','X2'] if args.formal else ['X1','X2'],characteristic_zero=args.formal,
        all_triangular_source_forcing_retained=True,exact_fullincident_source_column_replays=len(records),
        remaining_full_quotient_transport_laws_proved=False,fixed_Ahat_target_checked=False,
        full16_state_flux_found=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    stem='fullincident_'+args.chart+'_firstaxis_'+('formal' if args.formal else 'fiber')+f'_colors{args.colors}'
    save(dict(field=K,actual_incident_connection=M,incident_coordinates=incident,basis=list(map(L,basis)),basis_physical_states=states,records=records,report=report),str(OUT/(stem+'.sobj')))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)

if __name__=='__main__':main()
