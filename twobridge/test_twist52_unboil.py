"""Guard reverse inputs, check Ore factors, reject corruption, replay immutably."""
from unittest.mock import patch
import twist52_unboil as U
from skein_store import Store


def check():
    read=U.read_operator
    def only_H(kind):
        if kind!='C':raise AssertionError('construction read stored A')
        return read(kind)
    with patch.object(U,'read_operator',only_H),patch.object(
            Store,'get',side_effect=AssertionError('construction read geometry')):
        lift=U.construct()
    checks=U.verify_lift(lift)
    assert checks['recovered_empty_skein_residual']==['0']*4
    assert checks['stored_A_empty_skein_residual']==['0']*4
    assert checks['left_quotient_order']==2 and checks['stored_A_order']==4
    bad=dict(lift,inhomogeneous=list(lift['inhomogeneous']))
    bad['inhomogeneous'][0]+=1
    try:U.verify_lift(bad)
    except ValueError as error:assert 'adjoint' in str(error)
    else:raise AssertionError('corrupt adjoint accepted')
    try:U.verify_lift(dict(lift,forcing=lift['forcing']+1))
    except ValueError as error:assert 'endpoint' in str(error)
    else:raise AssertionError('corrupt boundary accepted')
    bad=dict(lift,operator=list(lift['operator']));bad['operator'][0]+=1
    try:U.verify_lift(bad)
    except ValueError as error:assert 'empty skein' in str(error)
    else:raise AssertionError('corrupt recovered operator accepted')
    try:U.verify_lift(dict(lift,seed=[U.K(1),lift['seed'][1]+1]))
    except ValueError:pass
    else:raise AssertionError('corrupt seed accepted')
    # Orientation of multiplication matters: E*x=q*x*E.
    assert U.ore_product([0,1],[U.x])==[0,U.q*U.x]
    first=U.solve();second=U.solve()
    assert first==second
    assert not first['construction_reads_skein_data']
    assert not first['construction_reads_stored_A']
    assert not first['new_longitude_matrix_computed']
    assert first['stored_A_annihilation_certified_by_empty_skein']
    assert not first['recovered_equals_stored_A']
    print('PASS guarded H-only construction; exact adjoint, boundary, seed, '
          'and operator corruption rejection; Ore orientation; immutable replay')


if __name__=='__main__':check()
