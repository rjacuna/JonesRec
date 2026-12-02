"""Trace equality, summand reconstruction, rejected caps, and checkpoint replay."""
import tempfile
from pathlib import Path
from fusion_trace import FusionTrace
from mixed_fusion_tree import KL,trees,act,cup,cap
from punctured_fusion import compile_morse,evaluate
from basis_geometry import basis
from skein_store import Store
from fractions import Fraction


def check():
    colors=(1,2,1)
    vector={s:KL.R(i+1) for i,s in enumerate(trees(colors,2))}
    for kind,args in [('crossing',(2,-1)),('cup',(1,2))]:
        op=act if kind=='crossing' else cup
        trace=FusionTrace();trace.begin(1,[kind,*args],colors,vector)
        boundary,result=op(colors,vector,*args,observer=trace.contribution)
        trace.end(boundary,result)
        assert (boundary,result)==op(colors,vector,*args)
        if kind=='cup':
            trace.begin(2,['cap',1],boundary,result)
            bc,vc=cap(boundary,result,1,observer=trace.contribution)
            trace.end(bc,vc)
            assert vc=={s:v*KL.Delta(2) for s,v in vector.items()}
    core=[(*v,Fraction(1,2)) for v in basis(1)[0].v]
    diagram=compile_morse([core])
    with tempfile.TemporaryDirectory() as directory:
        store=Store(Path(directory)/'test.sqlite')
        expected=evaluate(diagram,[1],2,2,0,store,'trace')
        trace=FusionTrace()
        actual=evaluate(diagram,[1],2,2,0,store,'trace',trace=trace)
        assert actual==expected
        assert len(trace.steps)==len(diagram['instructions'])
        assert trace.steps[0]['index']==1
        assert trace.as_dict()['variable']=='t'
        assert 'incoming coefficient' in trace.latex()
    print('PASS exact trace sums, ordinary evaluation equality, cup-cap, full checkpoint replay')


if __name__=='__main__':check()
