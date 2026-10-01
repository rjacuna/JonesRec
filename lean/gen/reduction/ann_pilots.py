"""Generate complete constructive annihilator certificates (run under Sage)."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'aj'))
from holonomic_state import State,certify,q,Q


def cases():
    return {
        'SingularPrefix': (State([[q,0],[0,2]],[1,0],[1,1]),
            {(1,1,0):1,(1,0,0):-1,(0,1,1):-1,(0,0,1):1}),
        'FiniteSupport': (State.hypergeometric(Q-q**3), {(0,0,0):1}),
        'Constructed': (State([[q,0],[0,2]],[1,0],[1,1]),
            {(2,0,0):1,(1,0,1):-1,(1,0,0):-1,(0,0,1):1}),
        'PrefixSum': (State.hypergeometric(q).prefix_sum(),
            {(2,0,0):1,(1,0,1):-1,(1,0,0):-1,(0,0,1):1}),
        'Tensor': (State.hypergeometric(Q).product(State.hypergeometric(2)),
            {(1,0,0):1,(0,1,0):-2}),
        'WeightedShift': (State.hypergeometric(q).shift(2).weight(Q),
            {(1,0,0):1,(0,0,2):-1}),
        'LaurentState': (State.hypergeometric(1/q),
            {(1,0,0):1,(0,0,-1):-1}),
        'Fibonacci': (State([[0,1],[1,1]],[0,1],[1,0]),
            {(2,0,0):1,(1,0,0):-1,(0,0,0):-1}),
    }


if __name__=='__main__':
    out=ROOT/'lean/JonesRec/Ore/Check/Ann'
    out.mkdir(parents=True,exist_ok=True)
    for name,(s,G) in cases().items():
        result,source=certify(s,G,'Ann'+name)
        assert source is not None,result
        (out/(name+'.lean')).write_text(source)
        print(name,result['source_order'],result['window_length'],flush=True)
