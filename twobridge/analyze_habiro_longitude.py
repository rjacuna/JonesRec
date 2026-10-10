"""Exact universal inverse-Habiro/longitude cancellations and support audit.

sage -python twobridge/analyze_habiro_longitude.py
This analyzes the certificate equations; it does not construct a C recurrence.
"""
import hashlib
from pathlib import Path
from sage.all import QQ, PolynomialRing, prod, matrix, vector
from quantum_longitude import FM, tm, M, K as TXK, eigenvalue_extension, semilinear_apply
from figure_eight_pipeline import RUN as RUN41, immutable_export
from twist52_pipeline import RUN as RUN52
from trefoil_pipeline import DEFAULT_DB
from skein_store import Store, digest


def analyze():
    P = PolynomialRing(QQ,names=('q','s','u')); q,s,u = P.gens()
    K = P.fraction_field()
    rho = K((s-u/q)*(1-q*u)*(1-q**2*u**2)/
            ((1-u)*(1-u**2)*(1-q**2*s*u)))
    def node(n):return K(q**n+q**(-n))
    def weight(k,n):
        if n < 1 or n > k+1:return K(0)
        return 1/prod(node(n)-node(j) for j in range(1,k+2) if j != n)
    # Cleared identities include both lower and moving upper boundaries.
    a = K((s-u/q)*(1-q*u)*(1-q**2*u**2))
    b = K((1-u)*(1-u**2)*(1-q**2*s*u))
    checks = 0
    for k in range(7):
        for n in range(k+4):
            assert b(s=q**k,u=q**n)*weight(k,n+1) == a(s=q**k,u=q**n)*weight(k,n)
            assert (node(n)-node(k+2))*weight(k+1,n) == weight(k,n)
            checks += 2
    # Verify the three-step outer ratio on its common support.
    for k in range(4):
        for n in range(1,k+2):
            for r in range(4):
                assert weight(k+r,n)/weight(k,n) == 1/prod(node(n)-node(k+j+2) for j in range(r))
    # Universal normalization cancellation with q=t^-4, u=M^2.
    ratio = -(tm**-2*M-tm**2/M)/(M-1/M)
    assert ratio == -tm**2*(1-tm**-4*M**2)/(1-M**2)
    PS = PolynomialRing(FM,'s'); sk = PS.gen(); FS = PS.fraction_field()
    qt = tm**-4; um = M**2
    rho_tm = FS((sk-um/qt)*(1-qt*um)*(1-qt**2*um**2)/
                ((1-um)*(1-um**2)*(1-qt**2*sk*um)))
    cancelled = FS(-tm**-2*(sk-um/qt)*(1-qt**2*um**2)/
                   ((1-um**2)*(1-qt**2*sk*um)))
    assert rho_tm/ratio == cancelled
    assert rho_tm*ratio != cancelled  # rejects the wrong normalization direction
    # Use unreduced evaluations, then gauge the remaining [2N] out of G.
    # W/dim_N = [2N] g(k,N), and g(k,N+1)/g(k,N)=kappa.
    qint2 = (M**2-M**-2)/(tm**-2-tm**2)
    qint2_next = ((tm**-2*M)**2-(tm**-2*M)**-2)/(tm**-2-tm**2)
    kappa = FS(tm**-2*(um-qt*sk)/(1-qt**2*sk*um))
    kappa_minus = FS(tm**-2*(1-qt*sk*um)/(um-qt**2*sk))
    assert cancelled == kappa*qint2_next/qint2
    assert (1-qt**2*sk*um)*kappa == tm**-2*(um-qt*sk)
    def meridian_substitute(value, target):
        # s is held fixed; substitute in the coefficient field Q(t,M).
        value = FS(value)
        def sub(poly):return sum(FS(c(M=target))*sk**j for j,c in enumerate(poly.list()))
        return sub(value.numerator())/sub(value.denominator())
    assert kappa_minus == 1/meridian_substitute(kappa,tm**2*M)
    assert meridian_substitute(kappa,1/M) == kappa_minus
    assert qint2(M=1/M) == -qint2
    V = PolynomialRing(QQ,'v').fraction_field(); vv = V.gen()
    def qn(n):return (vv**n-vv**(-n))/(vv-vv**-1)
    def rf(n):return V(0) if n < 0 else 1/prod(qn(j) for j in range(1,n+1))
    def g(k,n):return (-1)**k/(vv-vv**-1)**(2*k)*rf(k+1-n)*rf(k+1+n)
    integer_checks = 0
    for k in range(6):
        for n in range(-k-3,k+4):
            assert g(k,-n) == g(k,n)
            assert (1-vv**(2*(k+n+2)))*g(k,n+1) == vv*(vv**(2*n)-vv**(2*(k+1)))*g(k,n)
            assert (vv**(2*n)-vv**(2*(k+2)))*g(k,n-1) == vv*(1-vv**(2*(k+n+1)))*g(k,n)
            integer_checks += 3
            if 1 <= n <= k+1:
                ww = K(weight(k,n))
                assert ww.numerator()(vv**2,0,0)/ww.denominator()(vv**2,0,0) == (-1)**(n-1)*qn(n)*qn(2*n)*g(k,n)
    store = Store(DEFAULT_DB); audits = {}
    for knot,run in (('4_1',RUN41),('5_2',RUN52)):
        data = store.get(run,'matrix',0)
        E = matrix(FM,[[FM(c) for c in row] for row in data['reduced_E']])
        rank = E.nrows(); e0 = vector(FM,[1]+[0]*(rank-1))
        orbit = [e0]
        for j in range(rank-1):orbit.append(semilinear_apply(E,orbit[-1],-1))
        cyclic_rank = matrix(FM,orbit).transpose().rank()
        assert cyclic_rank == rank
        assert all(E[i,0] for i in range(rank))
        U = matrix(FM,[[eigenvalue_extension(TXK(c),-1) for c in row] for row in data['U']])
        if knot == '5_2':
            from twist52_pipeline import mirror_coefficient
            U = U.apply_map(mirror_coefficient)
        D = matrix(FM,[[FM(c) for c in row] for row in data['skein_D']])
        Dinv = matrix(FM,[[FM(c) for c in row] for row in data['skein_inverse']])
        assert U == D+Dinv
        assert U.apply_map(lambda c: c(M=1/M)) == U
        peripheral_degrees = {}
        for name in ('U','V'):
            degrees = []
            for j in range(rank):
                ref = store.get(run,'reconstruction',f'{name}:{j}')
                raw = store.get(ref['task'],'result',0)
                degrees.append(max(b for e,a,b,c in raw))
            peripheral_degrees[name] = degrees
        audits[knot] = {'dimension':rank,'empty_longitude_nonzero_coordinates':rank,
                        'semilinear_empty_cyclic_rank':cyclic_rank,
                        'matrix_sha256':digest(data),
                        'U_equals_oriented_plus_inverse':True,
                        'U_meridian_inversion_invariant':True,
                        'unreduced_peripheral_degrees':peripheral_degrees,
                        'interpretation':'no proper longitude-stable coefficient-field subspace containing empty; this does not exclude kernel-dependent telescoping cancellations'}
    record = {'schema':'inverse-habiro-longitude-analysis-v1',
              'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              'variables':{'s':'q^k','u':'q^N','q':'t^-4','u_skein':'M^2'},
              'inverse_kernel_color_ratio':str(rho),
              'outer_ratio':'W(k+r,N)/W(k,N) = product(j=0..r-1, 1/(z_N-z_(k+j+2))) on common support',
              'normalization_ratio':str(ratio),
              'cancelled_rho_over_normalization':str(cancelled),
              'quantum_integer_2N':str(qint2),
              'factorial_kernel_color_ratio_kappa':str(kappa),
              'factorial_kernel_backward_ratio':str(kappa_minus),
              'factorial_kernel':'g(k,N)=(-1)^k / ((v-v^-1)^(2k) [k+1-N]! [k+N+1]!), v=t^-2, upper zero extension',
              'gauge_identity':'W(k,N)/dim_N = [2N] g(k,N), dim_N=(-1)^(N-1)[N]',
              'exact_cleared_kernel_checks':checks,
              'exact_symmetric_integer_kernel_checks':integer_checks,
              'integer_transform':'C(k) = (1/2) sum_N_in_Z [2N] g(k,N) f_unreduced(N); extend f(-N)=-f(N), f(0)=0',
              'kernel_boundaries_checked':'N=0 through k+3 for k=0 through 6; universal identities derived from the product denominator and q-factorials',
              'matrix_audits':audits,
              'matrix_free_certificate':'sum_r a_r alpha_r e0^T = lambda R(k,N+1) D_N^T - R(k,N)',
              'gauged_matrix_free_certificate':'[2N] sum_r a_r alpha_r e0^T = kappa S(k,N+1) D_N^T - S(k,N)',
              'U_only_system':'f_unreduced(N+1)+f_unreduced(N-1)=U_N^T f_unreduced(N); f_unreduced(0)=0',
              'U_only_certificate':'[2N] sum_r a_r alpha_r e0^T = kappa_minus S(k,N-1) + kappa_plus S(k,N+1) - S(k,N) U_N^T',
              'global_U_only_certificate':'[2N] sum_r a_r g(k+r,N) e0^T = G(k,N-1)+G(k,N+1)-G(k,N) U_N^T, G(k,N)=g(k,N)S(k,N)',
              'global_boundary_rule':'verify the undivided identity for all integer N and require G finite support and no undefined values; then reindexing finite sums has no boundary terms',
              'U_only_actions_needed':'matrix product U_N S(k,N)^T, equivalently sum_j S_j(k,N) (U b_j) with coefficients outside the peripheral insertion; V and oriented D are unnecessary',
              'coefficient_order_warning':'U is a sum of two semilinear actions; the displayed matrix product is not boundary action on the meridian-weighted input sum_j S_j b_j',
              'parity':'g(k,-N)=g(k,N), unreduced f(-N)=-f(N); choose S odd under M -> M^-1 by antisymmetrizing an interior certificate, with boundary regularity checked separately',
              'gauge_boundaries':'ratio equations are interior/common-support equations; lower boundary and shifted upper-support strips require cleared identities and separate checks',
              'needed_longitude_actions':'D_N applied to the column R(k,N+1)^T; entries outside the span of these vectors are unnecessary for this certificate',
              'C_recurrence_constructed':False,
              'global_boundary_certificate_constructed':False,
              'lean_certified':False}
    task = digest({'schema':record['schema'],'source_sha256':record['source_sha256']})
    store.put(task,'result',0,record)
    print('PASS',checks,'cleared kernel checks; three-step outer ratios; exact normalization cancellation; full cyclic ranks 3 and 4')
    print('Saved',immutable_export('habiro_longitude_analysis',record))
    return record


if __name__ == '__main__':analyze()
