"""Exact GF(p)(X3) fixed RAW Ahat flux search in the complete142 source chart.

Moving-pole elimination retains singular-system freedoms. A finite ansatz
at all remaining declared classes is replayed exactly; failure is only an
ansatz failure. Lower faces and color-birth shells remain source obligations.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector,lcm
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--allow-upperconstant',action='store_true');ap.add_argument('--unrestricted-upper',action='store_true');ap.add_argument('--chart',choices=['regular12','boundary13'],default='boundary13');args=ap.parse_args();family='fullincident_'+args.chart;variant=family+('_unrestricted_third_fixed' if args.unrestricted_upper else '_third_fixed')+('_upperconstant' if args.allow_upperconstant else '');start=time.perf_counter();second=load(str(OUT/(family+'_second'+('_unrestricted_project' if args.unrestricted_upper else '_project')+'_fiber.sobj')));third=load(str(OUT/(family+('_unrestricted_third_transport' if args.unrestricted_upper else '_third_transport')+'_fiber.sobj')));M=third['connection'];L=M.base_ring();R=L.ring();Z=R.gen();F=R.base_ring();v=F(2);N=F(3);dim=M.ncols();x0=v**2*N**2;s=1/v**2;p=1/(v**4*N**2);half=F(1)/2;target=vector(L,second['target_remainder142']);t=vector(L,target);flux=vector(L,dim);pieces=[];negative_freedoms=[]
    def shift(f):return L(f.numerator()(v**2*Z))/f.denominator()(v**2*Z)
    def delta(b):return b.apply_map(shift)*M-b
    def at(f,a):return f.numerator()(a)/f.denominator()(a)
    def residue(f,a):
        if f.denominator()(a):return F(0)
        q,r=f.denominator().quo_rem(Z-a)
        if r or not q(a):raise ArithmeticError('fixed142 source needs higher pole multiplicity')
        return F(f.numerator()(a)/q(a))
    for kind in ['negative','positive']:
        for j in range(14,2 if kind=='negative' else 1,-1):
            a=1/(v**(2*j)*N**2) if kind=='negative' else v**(2*j)*N**2;res=vector(F,[residue(f,a) for f in t])
            if not any(res):continue
            if kind=='negative':
                A=M.apply_map(lambda f:at(f,a)).change_ring(F)
                C=A.transpose().solve_right(v**2*res)
                if C*A!=v**2*res:raise ArithmeticError('fixed142 negative residue rowimage mismatch')
                null=A.left_kernel().basis_matrix();alpha=v**2*a
                if null.nrows():negative_freedoms.append(dict(pole_index=j,basis=null,alpha=alpha))
            else:C=-res;alpha=a
            piece=C.change_ring(L)*(L(1)/(Z-alpha)-1/(x0-alpha));difference=delta(piece);t-=difference;flux+=piece
            if any(not f.denominator()(a) for f in t):raise ArithmeticError('fixed142 moving pole persists')
            pieces.append(dict(kind=kind,index=j,coefficient=C,source_pole=a,flux_pole=alpha,exact_local_rewrite=True))
            print(json.dumps(dict(phase='fixed_raw_Ahat142_moving_pole',kind=kind,index=j,negative_homogeneous_dimension=sum(d['basis'].nrows() for d in negative_freedoms),seconds=time.perf_counter()-start)),flush=True)
    if target!=delta(flux)+t:raise ArithmeticError('fixed RAWAhat142 moving reduction replay')
    save(dict(field=F,connection=M,target=target,moving_flux=flux,remainder=t,pieces=pieces,negative_freedoms=negative_freedoms,raw_Ahat_sha256=second['report']['raw_Ahat_sha256']),str(OUT/(variant+'_moving_fiber.sobj')))
    common=lcm([f.denominator() for f in t]);candidates=[];labels=[]
    shapes=[('constant',L(1))] if args.allow_upperconstant else []
    shapes+=[('zero',L(1)/Z-1/x0),('self',L(1)/(Z-s)-1/(x0-s)),('half',L(1)/(Z-half)-1/(x0-half)),('linear',L(Z-x0))]
    for name,shape in shapes:
        for j in range(dim):
            row=vector(L,dim);row[j]=shape;d=delta(row);candidates.append(dict(flux=row,difference=d));labels.append(dict(kind=name,coordinate=j))
            for f in d:common=lcm(common,f.denominator())
    for free in negative_freedoms:
        shape=L(1)/(Z-free['alpha'])-1/(x0-free['alpha'])
        for row in free['basis'].rows():
            b=row.change_ring(L)*shape;d=delta(b);candidates.append(dict(flux=b,difference=d));labels.append(dict(kind='negative_homogeneous',pole_index=free['pole_index']))
            for f in d:common=lcm(common,f.denominator())
    cleared_target=vector(R,[R(f*common) for f in t]);cleared=[[R(f*common) for f in c['difference']] for c in candidates];degree=max([int(f.degree()) for f in cleared_target]+[int(f.degree()) for row in cleared for f in row]);A=matrix(F,dim*(degree+1),len(candidates));rhs=vector(F,dim*(degree+1))
    for i,f in enumerate(cleared_target):
        for k,c in enumerate(f.list()):rhs[i*(degree+1)+k]=c
    for j,row in enumerate(cleared):
        for i,f in enumerate(row):
            for k,c in enumerate(f.list()):A[i*(degree+1)+k,j]=c
    print(json.dumps(dict(phase='fixed_raw_Ahat142_residual_system',rows=A.nrows(),columns=A.ncols(),common_degree=int(common.degree()),seconds=time.perf_counter()-start)),flush=True)
    # Preserve source/ansatz before any solve so a failed attempt is replayable.
    artifact=dict(field=F,connection=M,target=target,moving_flux=flux,remainder=t,candidates=candidates,candidate_labels=labels,common_denominator=common,matrix=A,rhs=rhs,pieces=pieces,negative_freedoms=negative_freedoms)
    try:solution=A.solve_right(rhs)
    except ValueError:
        rank=int(A.rank());aug=int(A.augment(matrix(F,list(rhs)).transpose()).rank());report=dict(status='finite_ansatz_inconsistent',upper_constant_flux_allowed=args.allow_upperconstant,rows=A.nrows(),columns=A.ncols(),rank=rank,augmented_rank=aug,negative_homogeneous_freedoms_retained=True,actual_full_source_retained=True,quotient_dimension=dim,characteristic_zero=False,nonexistence_claim=False,ann_all_proved=False,seconds=time.perf_counter()-start);artifact['report']=report;save(artifact,str(OUT/(variant+'_fiber.sobj')));(OUT/(variant+'_fiber.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True);return
    if A*solution!=rhs:raise ArithmeticError('actual142 finite solution matrix replay')
    totalflux=vector(L,flux)
    for c,rec in zip(solution,candidates):totalflux+=c*rec['flux']
    if delta(totalflux)!=target:raise ArithmeticError('fixed RAW Ahat142 exact independent rational replay')
    # Retain an upperface audit; this first attempt permits a nonzero derivative.
    report=dict(status='exact_fixed_raw_Ahat142_fiber_flux_found',upper_constant_flux_allowed=args.allow_upperconstant,rows=A.nrows(),columns=A.ncols(),rank=int(A.rank()),kernel_dimension=int(A.ncols()-A.rank()),actual_full_source_retained=True,quotient_dimension=dim,negative_homogeneous_freedoms_retained=True,exact_original_target_rational_replay=True,upper_singlezero=all(at(f,x0)==0 for f in totalflux),lower_flux_nonzero_coordinates=[i for i,f in enumerate(totalflux) if at(f,1)],characteristic_zero=False,source_finite_sum_kernel_bound=False,boundaries_certified=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact.update(solution=solution,totalflux=totalflux,report=report);save(artifact,str(OUT/(variant+'_fiber.sobj')));(OUT/(variant+'_fiber.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
if __name__=='__main__':main()
