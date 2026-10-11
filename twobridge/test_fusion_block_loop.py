"""Check mixed-color F inverses, polynomial weights, and explicit core closure."""
from fractions import Fraction as F
from sage.all import PolynomialRing
from mixed_fusion_tree import KL,trees
from fusion_block_loop import apply_loop,colored_weight
from punctured_fusion import compile_morse,evaluate
from le_geometry import peripheral
from k811_longitude_first_jet import basis
from six_three_core_moments import run


def check():
    P=PolynomialRing(KL.R,'w');w=P.gen()
    for colors in [(1,1,1,1,1),(2,1,2,1,2),(1,2,1,1,2),(3,1,1,2,1)]:
        for s in trees(colors):
            vector={s:KL.R(1)}
            assert apply_loop(colors,vector,1,4,weight=lambda d:KL.R(1))==vector
            moments=apply_loop(colors,vector,1,4,weight=lambda d:w**d)
            for j in (0,1,2):
                evaluated={state:sum(co*colored_weight(j,d) for d,co in P(value).dict().items())
                           for state,value in moments.items()}
                evaluated={state:co for state,co in evaluated.items() if co}
                assert evaluated==apply_loop(colors,vector,1,4,color=j)
    result=run(0,0)
    core=[(*v,F(1,2)) for v in basis(1)[0].v]
    diagram=compile_morse([peripheral(13,5,0)[0],core])
    value,stats=evaluate(diagram,[1,2],0,0,0,max_states=500000)
    value*=(-KL.A**3)**(-9-diagram['writhes'][0])
    value*=KL.A**(-8*diagram['writhes'][1])
    assert value==KL.R(result['colored_pairings'][2])
    print('PASS exact F inverses; polynomial moments; explicit color-two core equals diagonal-loop evaluation')


if __name__=='__main__':check()
