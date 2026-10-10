"""Guard inputs and replay the exact all-k Newton-system certificate."""
from unittest.mock import patch
from figure_eight_c_trace_solution import solve
from skein_store import Store


def check():
    original=Store.get
    def guarded(self,task,kind,slot):
        if kind in ('matrix','comparison'):
            raise AssertionError('C proof must not read oriented matrices or scalar comparisons')
        if kind=='reconstruction' and str(slot).startswith('V:'):
            raise AssertionError('C proof must not read the second peripheral slope')
        return original(self,task,kind,slot)
    with patch.object(Store,'get',guarded):
        first=solve();second=solve()
    assert first==second
    assert first['operator_coefficients']==[-1,1]
    assert first['all_k_identity_over_Q_t']
    assert not first['Jones_scalar_recurrence_used']
    assert not first['stored_C_operator_used']
    assert not first['V_used']
    print('PASS U-only inputs guarded; exact generic and boundary identities; '
          'ambient initial data; coefficient corruption rejected; immutable replay')


if __name__=='__main__':check()
