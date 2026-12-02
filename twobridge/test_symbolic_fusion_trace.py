"""Symbolic trefoil traces, exact character descent, integer specialization."""
import json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'symbolic_fusion_runtime'))
import generic as G
from descent import descend
from fusion_trace import FusionTrace
from mixed_fusion_tree import KL,act,cup,cap


def check():
    words=json.loads((HERE/'fixtures/trefoil_slide_words.json').read_text())
    t,u,v=G.A,G.u,G.v
    alpha=-(t**2*u**2+t**-2*u**-2)
    gamma=-(t**2*v**4+t**-2*v**-4)
    expected={'L':t*gamma+t**-1*alpha**2,
              'R':-t**7*gamma**2-t**5*alpha**2*gamma+t**7-2*t**3*alpha**2+t**3+t**-1*alpha**2}
    expected_rows={'L':{(1,0,0,1):1,(-1,2,0,0):1},
                   'R':{(7,0,0,2):-1,(5,2,0,1):-1,(7,0,0,0):1,
                        (3,2,0,0):-2,(3,0,0,0):1,(-1,2,0,0):1}}
    for name,events in words.items():
        colors=(G.aa,G.aa);values={(G.bb+G.bb,):G.F(1)}
        # Away from the chamber walls, compare every symbolic accumulator.
        a,b=12,4;ic=(a,a);iv={(2*b,):KL.R(1)}
        trace=FusionTrace(label_names=('a','b'))
        def specialize(f):
            return f.numerator()(KL.A,KL.A**a,KL.A**b)/f.denominator()(KL.A,KL.A**a,KL.A**b)
        for n,event in enumerate(events,1):
            ev=event[:2] if event[0]=='cup' else event
            trace.begin(n,ev,colors,values)
            ordinary=G.serial_step(colors,values,ev)
            colors,values=G.serial_step(colors,values,ev,observer=trace.contribution)
            trace.end(colors,values)
            assert (colors,values)==ordinary
            if ev[0]=='cup':ic,iv=cup(ic,iv,ev[1],1)
            elif ev[0]=='cap':ic,iv=cap(ic,iv,ev[1])
            else:ic,iv=act(ic,iv,*ev[1:])
            specialized={tuple(x*a+y*b+z for x,y,z in state):specialize(value)
                         for state,value in values.items() if value}
            assert specialized==iv,(name,n)
        value=values[(G.bb+G.bb,)]
        assert value==expected[name]
        assert descend(value)==expected_rows[name]
        assert 'a-1' in trace.text()
        json.dumps(trace.as_dict())
    print('PASS both symbolic trefoil words, every integer-specialized accumulator, exact character descent')


if __name__=='__main__':check()
