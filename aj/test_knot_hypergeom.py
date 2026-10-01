import unittest
from itertools import combinations
from sage.all import QQ
from knot_sum import Compiler,var,qfac,node
from knot_hypergeom import Term

class Hypergeom(unittest.TestCase):
    def test_ratios_from_factorials(self):
        c=Compiler();n=var('n');k=c.fresh('k')
        root=c.summation(k,0,n+1,1,
            node('sign',n+k)*node('Apow',n*k)*qfac(n+k)/qfac(n-k))
        t=Term(root);env={'n':7,k.args[0]:2}
        for name in t.names:
            shifted=dict(env);shifted[name]+=2
            self.assertEqual(t.evaluate_ratio(name,env,QQ(2)),
                t.scalar_value(shifted,QQ(2))/t.scalar_value(env,QQ(2)))
        self.assertTrue(t.compatible(*t.names))
    def test_89_shift_system(self):
        t=Term(Compiler().compile([2,2,2,-1,2,-1,-1,2],4))
        self.assertEqual(len(t.names),21)
        self.assertEqual(len(t.factorials),100)
        for a,b in combinations(t.names,2): self.assertTrue(t.compatible(a,b),(a,b))
    def test_813_shift_system(self):
        t=Term(Compiler().compile([2,2,-1,2,-1,2,2,2],4))
        for a,b in combinations(t.names,2): self.assertTrue(t.compatible(a,b),(a,b))

if __name__=='__main__': unittest.main()
