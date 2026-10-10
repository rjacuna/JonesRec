"""Guard reverse-construction inputs, reject corruption, and replay immutably."""
from unittest.mock import patch
import figure_eight_unboil as U
from skein_store import Store


def check():
    read=U.read_operator
    def only_H(kind):
        if kind!='C':raise AssertionError('construction read the stored Jones operator')
        return read(kind)
    with patch.object(U,'read_operator',only_H),patch.object(
            Store,'get',side_effect=AssertionError('construction read skein data')):
        lift=U.construct()
    checked=U.verify_lift(lift)
    assert checked['empty_skein_residual']==['0','0','0']
    assert checked['matches_stored_A_up_to_coefficient_unit']
    bad=dict(lift,operator=list(lift['operator']))
    bad['operator'][0]+=1
    try:U.verify_lift(bad)
    except ValueError as error:assert 'empty skein' in str(error)
    else:raise AssertionError('corrupt lifted operator accepted')
    try:U.verify_lift(dict(lift,forcing=lift['forcing']+1))
    except AssertionError:pass
    else:raise AssertionError('corrupt endpoint forcing accepted')
    candidate=dict(lift['candidate'],coefficients=[[0,0,0,2],[1,0,0,-1]])
    try:U.construct(candidate)
    except ValueError:pass
    else:raise AssertionError('unsupported C operator accepted')
    first=U.solve();second=U.solve()
    assert first==second
    assert first['all_index_C_annihilation_proved_by_reverse_lift']
    assert not first['construction_reads_skein_data']
    assert not first['construction_reads_stored_A']
    assert not first['new_longitude_matrix_computed']
    print('PASS H-only construction guarded; lifted operator and endpoint '
          'corruption rejected; unsupported H rejected; immutable replay')


if __name__=='__main__':check()
