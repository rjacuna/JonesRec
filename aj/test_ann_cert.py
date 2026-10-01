"""Constructive residual recurrences; Sage arithmetic, independent exact products."""
import unittest
from ann_cert import residual_recurrence,plan
from reduce_window import multiply,prepare_reduction
from holonomic_state import State,certify,q,Q


class AnnCert(unittest.TestCase):
    def test_arbitrary_candidate(self):
        P={(2,0,0):1,(1,0,1):-1,(1,0,0):-2,(0,0,1):2}
        G=dict(P); G[1,0,0]+=1; G[0,0,1]-=1
        T,U=residual_recurrence(P,G)
        self.assertEqual(multiply(T,G),multiply(U,P))
        self.assertGreater(max(b for b,j,e in U),0)
        self.assertEqual(prepare_reduction(P,T,G,{0:{0:1},1:{1:1},2:{2:1}},multiplier=U)['status'],'conditional_zero_tail')

    def test_state_closures(self):
        a,b=State.hypergeometric(q),State.hypergeometric(2)
        self.assertEqual(a.add(b).values(3),{0:{0:2},1:{1:1,0:2},2:{2:1,0:4}})
        self.assertEqual(a.product(b).values(3)[2],{2:4})
        self.assertEqual(a.shift(2).values(1)[0],{2:1})
        self.assertEqual(a.prefix_sum().values(3)[2],{0:1,1:1})
        self.assertEqual(a.weight(Q).values(3)[2],{4:1})

    def test_constructed_window(self):
        s=State([[q,0],[0,2]],[1,0],[1,1])
        result,source=certify(s,{(1,0,0):1,(0,0,1):-1})
        self.assertEqual(result['window_length'],1)
        self.assertIn('theorem source_recurrence',source)
        failed,source=certify(s,{(1,0,0):1,(0,0,0):-2})
        self.assertEqual(failed['status'],'window_failed')
        self.assertIsNone(source)

    def test_initial_shift_singularity(self):
        result,source=certify(State.hypergeometric(0),{(0,0,0):1})
        self.assertEqual(result['window_start'],1)
        self.assertEqual(result['status'],'constructed_certificate')
        self.assertFalse(result['pointwise'])
        self.assertEqual(result['prefix_nonzero_indices'],[0])
        self.assertNotIn('theorem certified_pointwise',source)

    def test_pointwise_singular_prefix(self):
        s=State([[q,0],[0,2]],[1,0],[1,1])
        G={(1,1,0):1,(1,0,0):-1,(0,1,1):-1,(0,0,1):1}
        result,source=certify(s,G)
        self.assertGreater(result['window_start'],0)
        self.assertTrue(result['pointwise'])
        self.assertEqual(result['prefix_nonzero_indices'],[])
        self.assertIn('theorem certified_pointwise',source)

    def test_zero_candidate(self):
        result,source=certify(State.hypergeometric(q),{})
        self.assertTrue(result['pointwise'])
        self.assertIn('zero annihilates',result['premise'])

    def test_zero_sequence_arbitrary_operator(self):
        # A scalar reference recurrence and a higher-order candidate must
        # work too; no first-order or proper-factor condition is appropriate.
        s=State([[q,Q],[0,2]],[1,2],[0,0])
        G={(5,2,-3):7,(2,1,0):-4,(0,0,1):3}
        result,source=certify(s,G)
        self.assertEqual(result['source_order'],0)
        self.assertTrue(result['pointwise'])
        self.assertIn('theorem certified_pointwise',source)

    def test_singular_start(self):
        s=State.hypergeometric(Q-q**3)
        result,source=certify(s,{(0,0,0):1})
        self.assertEqual(result['window_start'],4)
        self.assertEqual(result['status'],'constructed_certificate')
        self.assertFalse(result['pointwise'])

if __name__=='__main__': unittest.main()
