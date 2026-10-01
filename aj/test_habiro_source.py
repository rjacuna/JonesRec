import unittest
from sage.all import QQ,PolynomialRing
from knot_sum import Compiler,evaluate,expr
from habiro_source import compile_habiro,kernel
from knot_hypergeom import Term

class HabiroSource(unittest.TestCase):
    def test_inverse_kernel(self):
        R=PolynomialRing(QQ,'A');A=R.fraction_field().gen();q=A**(-4)
        for k in range(7):
            for i in range(k+1):
                xi=q**(i+1)+q**(-i-1)
                den=R.fraction_field()(1)
                for j in range(k+1):
                    if j!=i: den*=xi-q**(j+1)-q**(-j-1)
                self.assertEqual(evaluate(kernel(expr(k),expr(i)),0,A),1/den)

    def test_presentations(self):
        for word in [[2,2,-1,-1,2],[2,2,2,-1,2,-1,-1,2],
                     [2,2,-1,2,-1,2,2,2]]:
            root=compile_habiro(word,4);jones=Compiler().compile(word,4)
            A=QQ(2);q=A**(-4);cs=[]
            for k in range(3):
                x=q**(k+1)+q**(-k-1);b=QQ(1);previous=QQ(0)
                for j,c in enumerate(cs):
                    previous+=c*b;b*=x-q**(j+1)-q**(-j-1)
                cs.append((evaluate(jones,k,A)-previous)/b)
                self.assertEqual(evaluate(root,k,A),cs[-1])
            term=Term(root).unit_lattice()
            for name in term.names:
                if name!='n': self.assertTrue(term.compatible('n',name,1))

    def test_active_local_gauge(self):
        t=Term(compile_habiro([2,2,2,-1,2,-1,-1,2],4)).unit_lattice()
        active=t.active_part(['z18'])
        self.assertEqual(t.ratio('z18',1),active.ratio('z18',1))
        self.assertEqual(len(active.factorials),5)
        self.assertTrue(active.compatible('e17','z18',1))

if __name__=='__main__': unittest.main()
