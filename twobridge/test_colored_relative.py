"""Independent checks for mixed-color, relative KL recoupling and the residual."""
import sys
from unittest.mock import patch
from sage.all import GF
from colored_relative import KLField,FusionState,compile_tangle,evaluate
from le_geometry import as_curve,peripheral,F
from graph_bracket import bracket
from k811_longitude_first_jet import basis
from figure_eight_fused_residual import run
from trefoil_pipeline import ROOT


def check():
    rules=KLField(GF(1000003),2)
    sys.path.insert(0,str(ROOT/'skein'))
    import recoupling as reference
    for labels in ((1,1,0,1,1,2),(2,3,3,2,3,3),(4,2,4,2,4,4)):
        value=reference.recouple(*labels)
        expected=rules.field(value.numerator()(2))/rules.field(value.denominator()(2))
        assert rules.F(*labels)==expected
    # Insertion followed by removal of a colored cup gives Delta_color.
    for a,b,total in ((1,2,1),(2,2,2),(2,3,3)):
        for n in (1,2,3):
            for k in range(3):
                state=FusionState(rules,[a,b],total)
                state.cup(k,n); state.cap(k)
                assert state.colors==[a,b]
                assert state.states=={(a,total):rules.delta(n)}
    # The braid relation with different external colors tests both F moves
    # and the required permutation of external strand colors.
    for middle in (1,3):
        total=2
        if not rules.admissible(middle,3,total):
            continue
        tree=(1,middle,total)
        answers=[]
        for word in ((0,1,0),(1,0,1)):
            state=FusionState(rules,[1,1],0)
            state.colors=[1,2,3]; state.states={tree:rules.field(1)}
            for k in word:
                state.cross(k,1)
            answers.append((state.colors,state.states))
        assert answers[0]==answers[1]
    # Essential-loop eigenvalues for individual probes and their total channel.
    rectangle=[(F(1,2),F(1,2),0),(F(3,2),F(1,2),0),
               (F(3,2),F(3,2),0),(F(1,2),F(3,2),0)]
    for curve,color in ((as_curve(rectangle),2),(basis(1)[0],3)):
        value,_=evaluate(compile_tangle([curve]),[1],(2,3),3,rules)
        assert value==-(rules.A**(2*color+2)+rules.A**(-2*color-2))
    # Independent exact uncolored cable brackets: S2=y^2-1, S3=y^3-2y.
    for slope in (0,1):
        peripheral_curve=as_curve(peripheral(5,3,slope)[0])
        compiled=compile_tangle([peripheral_curve,basis(1)[0]])
        powers=[]
        xm=-(rules.A**6+rules.A**-6)
        for j in range(4):
            p=bracket([peripheral_curve]+basis(j))
            powers.append(sum(c*rules.A**e*xm**(a+b+d) for (e,a,b,d),c in p.d.items()))
        for color,expected in ((1,powers[1]),(2,powers[2]-powers[0]),(3,powers[3]-2*powers[1])):
            value,_=evaluate(compiled,[1,color],(2,2),2,rules)
            assert value==expected,(slope,color,value,expected)
    print('PASS mixed-color cups/caps and braid relation; essential probe loops; '
          '4_1 colors 1,2,3 agree with independent cable brackets',flush=True)
    record=run()
    assert record['residual']==[0,0,0]
    assert not record['longitude_matrix_constructed']
    assert not record['design']['all_q_annihilation_proved']
    # Reevaluate the actual pipeline with a changed constant coefficient.
    # Independent colored evaluations are reused; the new target is separate.
    sys.path.insert(0,str(ROOT/'aj'))
    from opstore import OpStore
    op,meta=OpStore().best('4_1','A')
    changed=dict(op); changed[0,0,0]=changed.get((0,0,0),0)+1
    negative_meta=dict(meta,test_only_operator_mutation='constant coefficient plus one')
    with patch.object(OpStore,'best',return_value=(changed,negative_meta)):
        negative=run()
    assert negative['residual']==[1,0,0] and not negative['zero']
    print('PASS direct fused residual zero; changed stored coefficient rejected',flush=True)


if __name__=='__main__':
    check()
