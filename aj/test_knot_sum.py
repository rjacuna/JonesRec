"""Test generated sums on non-formula inputs against the braid evaluator."""
import sys,unittest
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from sage.all import QQ,GF
from knot_sum import Compiler,evaluate,plat_writhe,serialize
from skein.recoupling import A,markov_closure,plat_closure,qint

class KnotSum(unittest.TestCase):
    def check_word(self,word,m,closure,colors):
        root=Compiler().compile(word,m,closure)
        w=plat_writhe(word,m) if closure=='plat' else sum(1 if l>0 else -1 for l in word)
        for N in colors:
            n=N-1
            bracket=(plat_closure if closure=='plat' else markov_closure)(word,m,n)
            expected=(-1)**(n*(w+1))*A**(-w*n*(n+2))*bracket/qint(N)
            actual=evaluate(root,n,QQ(2))
            self.assertEqual(actual,expected(2),(word,N))
    def test_symbolic_variable(self):
        word=[2,2,2,-1,2,-1,-1,2]
        w=plat_writhe(word,4)
        expected=(-1 if (w+1)%2 else 1)*A**(-3*w)*plat_closure(word,4,1)/qint(2)
        self.assertEqual(evaluate(Compiler().compile(word,4),1,A),expected)
    def test_89_plat(self):
        self.check_word([2,2,2,-1,2,-1,-1,2],4,'plat',[1,2,3])
    def test_813_plat(self):
        # continued fraction 29/11 = [2,1,1,1,3]
        self.check_word([2,2,-1,2,-1,2,2,2],4,'plat',[1,2,3])
    def test_markov(self):
        self.check_word([1,1,1,2,2,1,-2],3,'markov',[1,2])
    def test_generic_compilation(self):
        for m,w in [(4,[2,1,3,2]),(6,[2,4,1,3,5,2,4])]:
            # Explicit writhe lets compilation represent link closures too.
            root=Compiler().compile(w,m,'plat',writhe=0)
            data=serialize(root)
            self.assertTrue(any(x['op']=='sum' for x in data['nodes']))
            self.assertTrue(any(x['op']=='var' and x['args']==['n'] for x in data['nodes']))
    def test_equal_letter_run_collapse(self):
        for word in ([2,2,-1,-1,2], [2,2,-1,2,2,-1,-1,2],
                     [-2,-2,1,1,1,-2], [2,2,1,3,2]):
            plain=Compiler().compile(word,4,writhe=0)
            fused=Compiler().compile(word,4,writhe=0,collapse_runs=True)
            self.assertLess(len(serialize(fused)['nodes']),len(serialize(plain)['nodes']))
            for n in (0,1,2):
                self.assertEqual(evaluate(fused,n,QQ(2)),evaluate(plain,n,QQ(2)))
    def test_exact_support_reductions(self):
        from knot_hypergeom import Term
        for word,expected in (([2,2,-1,-1,2],3),([2,2,-1,2,2,-1,-1,2],7)):
            fused=Compiler().compile(word,4,collapse_runs=True)
            reduced=Compiler().compile(word,4,collapse_runs=True,simplify_support=True)
            self.assertEqual(len(Term(reduced).domains),expected)
            # Guarded singleton sums and the terminal channel are eliminated.
            self.assertTrue(any(x['op']=='le' for x in serialize(reduced)['nodes']))
            for n in (0,1,2):
                self.assertEqual(evaluate(reduced,n,QQ(2)),evaluate(fused,n,QQ(2)))
        for m,word,closure in ((6,[2,4,1,3,5,2,4],'plat'),
                               (3,[1,1,1,2,2,1,-2],'markov')):
            plain=Compiler().compile(word,m,closure,writhe=0)
            reduced=Compiler().compile(word,m,closure,writhe=0,simplify_support=True)
            for n in (0,1):
                self.assertEqual(evaluate(reduced,n,QQ(2)),evaluate(plain,n,QQ(2)))
    def test_validation(self):
        with self.assertRaises(ValueError): Compiler().compile([4],4)
        with self.assertRaises(ValueError): Compiler().compile([1],3,'plat')
        with self.assertRaises(ValueError): Compiler().compile([],4,'plat')

if __name__=='__main__': unittest.main()
