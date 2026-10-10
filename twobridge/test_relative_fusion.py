"""Exact formal relative-fusion checks, independent cable references and replay."""
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch
from relative_fusion import (R,A,P,xx,xp,yy,KL,jw,vertex,dagger,compose,
                             crossing,braiding_eigenvalue,evaluate,decode_poly)
from le_geometry import peripheral,as_curve
from k811_longitude_first_jet import basis
from graph_bracket import bracket
from skein_store import Store
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_formal_residual import run


def transport(value):
    return P(sum(c*A**e*xx**a*xp**b*yy**d for (e,a,b,d),c in value.d.items()))


def check():
    # JW projection and KL normalization of the actual trivalent morphisms.
    for n in (1,2,3):assert compose(n,n,n,jw(n),jw(n))==jw(n)
    for a,b in ((1,1),(1,2),(2,1),(2,2)):
        for c in range(abs(a-b),a+b+1,2):
            v=vertex(a,b,c)
            norm=compose(c,a+b,c,dagger(c,a+b,v),v)
            expected={k:coefficient*KL.theta(a,b,c)/KL.Delta(c) for k,coefficient in jw(c).items()}
            assert norm==expected,(a,b,c)
    assert crossing(1,1)=={(1,0,3,2):1/A,(3,2,1,0):A}
    for a,b in ((1,2),(2,1)):
        for c in (1,3):assert braiding_eigenvalue(a,b,c)==KL.twist(a,b,c)
    # Full polynomial equality, before x'=x and before meridian extension.
    for slope in (0,1):
        curve=as_curve(peripheral(5,3,slope)[0])
        ordinary=[transport(bracket([curve]+basis(j))) for j in range(3)]
        for color in range(3):
            curves=[curve]+(basis(1) if color else [])
            colors=[1]+([color] if color else [])
            value,stats=evaluate(curves,colors)
            expected=ordinary[color]-(ordinary[0] if color==2 else 0)
            assert value==expected,(slope,color)
            # The colored annular closure has Laurent, not projector, denominators.
            assert all(len(c.denominator().monomials())==1 for c in value.coefficients())
            assert not stats['cable_crossings_generated']
    print('PASS exact JW and trivalent norms; 6j braiding; all six formal 4_1 '
          'kernels match independent cable brackets',flush=True)
    original_get=Store.get
    def guarded_get(self,task,kind,slot):
        if kind in ('matrix','comparison'):
            raise AssertionError('formal residual must not load matrix/comparison data')
        return original_get(self,task,kind,slot)
    with patch.object(Store,'get',guarded_get):result=run()
    assert result['residual']==['0','0','0'] and result['generic_identity_over_Q_t_M']
    assert not result['design']['numerical_probes'] and not result['longitude_matrix_constructed']
    # Resume from an intermediate full frontier in an isolated test store.
    source=Store(DEFAULT_DB); kernel=result['kernel_dependencies']['U:2']
    curves=[as_curve(peripheral(5,3,0)[0]),basis(1)[0]]
    with tempfile.TemporaryDirectory() as directory:
        store=Store(Path(directory)/'test.sqlite')
        store.put(kernel,'input',0,source.get(kernel,'input',0))
        store.put(kernel,'frontier',10,source.get(kernel,'frontier',10))
        value,stats=evaluate(curves,[1,2],store=store,task=kernel)
        expected=source.get(kernel,'result',0)
        assert value==decode_poly(expected['polynomial']) and stats==expected['stats']
    sys.path.insert(0,str(ROOT/'aj'))
    from opstore import OpStore
    operator,meta=OpStore().best('4_1','A')
    changed=dict(operator);changed[0,0,0]=changed.get((0,0,0),0)+1
    negative=run(operator_override=(changed,dict(meta,test_only_operator_mutation='constant coefficient plus one')))
    assert negative['residual']==['1','0','0'] and not negative['generic_identity_over_Q_t_M']
    print('PASS exact generic stored-operator residual; matrix reads forbidden; '
          'intermediate checkpoint replay; changed coefficient rejected',flush=True)


if __name__=='__main__':check()
