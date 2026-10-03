"""Audit omitted endpoint-pole flux indicial equations on actual fibers.

This searches only exact coefficient kernels. A candidate has a singular
flux at k3=n and remains inadmissible until its original source/guard factor
is bound; a vanished endpoint contraction alone never supplies that proof.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,matrix,vector
from certificate_811_local import OUT


def main():
    start=time.perf_counter();results=[];artifacts=[]
    for n,stem in [(2,'actual_integrated_third_coupled_n2'),(3,'actual_integrated_third_source_only_n3')]:
        path=OUT/(stem+'.sobj');data=load(str(path));M=data['coupled_third_transport174'];K=M.base_ring();P=K.ring();F=P.base_ring();Z=P.gen()
        v=F(4);N=v**n;q=v**2;e=N**2;dim=174
        def at(f,x):
            den=f.denominator()(x)
            if not den:raise ArithmeticError('endpoint-orbit indicial original rational guard fails')
            return F(f.numerator()(x))/den
        def shift(f):return K(f.numerator()(q*Z))/f.denominator()(q*Z)
        residue=M.apply_map(lambda f:at(f*(Z-e),e)).change_ring(F)
        preimage=M.apply_map(lambda f:at(f,e/q)).change_ring(F)
        indicial=residue/((q-1)*e)-matrix.identity(F,dim)
        joint=preimage.augment(indicial);basis=joint.left_kernel().basis_matrix()
        if any((basis*joint).list()):raise ArithmeticError('exact endpoint-pole indicial kernel identity fails')
        rp=list(joint.transpose().pivots());cp=list(joint.pivots());pivot=joint.matrix_from_rows_and_columns(rp,cp);inverse=pivot.inverse()
        if inverse*pivot!=matrix.identity(F,len(rp)) or pivot*inverse!=matrix.identity(F,len(rp)):
            raise ArithmeticError('endpoint-orbit exact indicial pivot inverse fails')
        if joint!=joint.matrix_from_columns(cp)*inverse*joint.matrix_from_rows(rp):
            raise ArithmeticError('endpoint-orbit complete indicial image coverage fails')
        candidates=[]
        for i,w in enumerate(basis.rows()):
            flux=w.change_ring(K)/(Z-e);difference=flux.apply_map(shift)*M-flux
            if any(not f.denominator()(x) for f in difference for x in [e,e/q]):
                raise ArithmeticError('endpoint indicial candidate retains an undeclared pole')
            candidates.append(dict(index=i,flux=flux,regular_difference=difference,
                                   original_flux_guard=K(Z-e),admissible_actual_natural_flux=False))
        report=dict(n=n,v=int(v),N=int(N),prime=int(F.characteristic()),source_dimension=174,
                    source_artifact=dict(path=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest()),
                    endpoint_residue_rank=int(residue.rank()),strict_preimage_matrix_rank=int(preimage.rank()),
                    joint_indicial_rank=len(rp),simple_endpoint_pole_flux_kernel_dimension=basis.nrows(),
                    exact_original_kernel_coordinate_replays=basis.nrows()*joint.ncols(),
                    explicit_two_sided_minor_inverse_and_complete_image_coverage=True,
                    flux_guard_singular_at_true_endpoint=True,new_candidates_admitted_to_finite_certificate=False)
        results.append(report);artifacts.append(dict(n=n,field=K,endpoint_residue=residue,strict_preimage=preimage,
                                                     endpoint_indicial=indicial,joint_constraint=joint,basis=basis,
                                                     pivot_rows=rp,pivot_columns=cp,pivot_inverse=inverse,candidates=candidates))
    report=dict(status='actual_third_positive_endpoint_orbit_indicial_audit_replayed',fibers=results,
                original_flux_and_preproduct_guards_retained=True,canonical_singular_flux_extension_not_inferred=True,
                actual_born3_box_and_born23_endpoint_still_required=True,characteristic_zero=False,
                new_actual_coupled_flux_found=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    save(dict(artifacts=artifacts,report=report),str(OUT/'actual_integrated_third_endpoint_orbit_indicial.sobj'))
    (OUT/'actual_integrated_third_endpoint_orbit_indicial.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
