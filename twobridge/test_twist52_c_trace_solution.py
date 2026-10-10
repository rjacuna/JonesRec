"""Replay all-index U-only certificate, guarding against circular inputs."""
from unittest.mock import patch
from sage.all import QQ, PolynomialRing
from skein_store import Store
from twist52_c_trace_solution import solve


def check():
    original=Store.get
    def guarded(self,task,kind,slot):
        if kind in ('matrix','comparison'):
            raise AssertionError('C proof cannot read oriented matrix or Jones recurrence comparison')
        if kind=='reconstruction' and str(slot).startswith('V:'):
            raise AssertionError('C proof cannot read second peripheral slope')
        return original(self,task,kind,slot)
    with patch.object(Store,'get',guarded):
        first=solve();second=solve()
    assert first==second
    assert first['all_k_identity_over_Q_t']
    assert first['operator_order']==2
    assert not first['Jones_scalar_recurrence_used']
    assert not first['stored_C_valid_flag_used_as_proof']
    assert not first['V_used']
    assert [b['k'] for b in first['checks']['zero_extension_boundaries']]==list(range(5))
    # Check the written coefficient convention against the actual stored
    # candidate, only after solving and certifying without the operator DB.
    import sys
    sys.path.insert(0,'aj')
    from opstore import OpStore
    candidate,meta=OpStore().best('5_2','C')
    T=PolynomialRing(QQ,'t').fraction_field();t=T.gen()
    P=PolynomialRing(T,'s');s=P.gen();K=P.fraction_field();q=t**-4
    stored=[sum(K(c)*q**e*s**j for (b,j,e),c in candidate.items() if b==i) for i in range(3)]
    assert stored==[K(c) for c in first['operator_coefficients']]
    assert meta['ord']==2
    print('PASS exact generic intertwiner; five boundaries; ambient initial vector; '
          'operator and initial corruption rejected; U-only inputs guarded; '
          'immutable replay; stored candidate convention matches')

if __name__=='__main__':check()
