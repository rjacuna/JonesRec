"""Guard the reverse inputs and reject algebraic corruption and proof drift."""
from unittest.mock import patch
import six_three_unboil as U
from skein_store import Store


def check():
    read=U.read_operator
    def only_H(kind):
        if kind!='C':raise AssertionError('construction read stored A')
        return read(kind)
    with patch.object(U,'read_operator',only_H),patch.object(
            Store,'get',side_effect=AssertionError('construction read geometric inputs')):
        lift=U.construct()
    assert lift['system_dimensions']==(12,12)
    assert len(lift['operator'])==13
    for field,changed,message in [
            ('coefficients',[lift['coefficients'][0]+1]+lift['coefficients'][1:],'adjoint'),
            ('forcing',lift['forcing']+1,'endpoint'),
            ('operator',[lift['operator'][0]+1]+lift['operator'][1:],'homogenized')]:
        bad=dict(lift);bad[field]=changed
        try:U.verify_lift(bad)
        except ValueError as error:assert message in str(error)
        else:raise AssertionError('corrupt '+field+' accepted')
    def corrupted_A(kind):
        candidate=read(kind)
        if kind=='A':
            candidate=dict(candidate,coefficients=list(candidate['coefficients'])+[[0,0,0,1]])
        return candidate
    with patch.object(U,'read_operator',corrupted_A):
        try:U.verify_lift(lift)
        except ValueError as error:assert 'divisor' in str(error)
        else:raise AssertionError('corrupt stored A accepted')
    # No verification path may silently obtain the unfinished U/matrix data.
    with patch.object(Store,'get',side_effect=AssertionError('read incomplete geometry')):
        first=U.solve();second=U.solve()
    assert first==second
    checks=first['checks']
    assert checks['stored_A_order']==7 and checks['left_quotient_order']==5
    assert checks['A_Jstar_residual_initial']==['0']*5
    assert len(checks['independent_J_initial'])==7
    assert checks['A_annihilates_seeded_transform_all_indices']
    assert checks['actual_annihilation_assertions_equivalent']
    assert not checks['actual_J_annihilation_proved']
    assert not checks['actual_C_annihilation_proved']
    assert not checks['skein_matrix_read']
    assert not first['stopped_contraction_restarted']
    assert not first['lean_certified']
    print('PASS H-only construction; no geometry read; adjoint, endpoint, '
          'homogenization and stored-A corruption rejected; immutable replay; '
          'actual-knot claims remain explicitly unproved')


if __name__=='__main__':check()
