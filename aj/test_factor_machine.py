import unittest
from factor_machine import classify_factor, reduce_pointwise, lean_pointwise_chain
from reduce_window import multiply

B = {(1, 0, 0): 1, (0, 0, 1): -1}
T = {(1, 0, 0): 1, (0, 0, 0): -2}

class Machine(unittest.TestCase):
    def test_exact_lazy_rejection(self):
        calls = []
        def value(n):
            calls.append(n)
            return {n: 1}
        rejected = classify_factor(multiply(T, B), B, T, value)
        self.assertEqual(rejected['status'], 'rejected')
        self.assertEqual(rejected['index'], 0)
        self.assertEqual(calls, [1, 0])

    def test_prefix_cannot_be_skipped(self):
        singular_T = multiply({(0, 1, 0): 1, (0, 0, 3): -1}, T)
        # Zero tail, nonzero early residual. Eventual evidence is insufficient.
        check = classify_factor(multiply(singular_T, B), singular_T, B,
                                lambda n: {0: 1} if n == 0 else {})
        self.assertEqual(check['status'], 'rejected')
        self.assertEqual(check['index'], 0)

    def test_chain_and_cache(self):
        mid = multiply(T, B)
        L = {(1, 0, 0): 1, (0, 0, 0): -3}
        P = multiply(L, mid)
        def oracle(op):
            if op == P: yield L, mid
            elif op == mid: yield T, B
        calls = []
        def value(n):
            calls.append(n)
            return {n: 1}
        r = reduce_pointwise(P, value, oracle)
        self.assertEqual(r['result'], B)
        self.assertEqual(len(r['steps']), 2)
        self.assertEqual(len(calls), len(set(calls)))
        self.assertEqual(r['minimality'], 'not_certified')
        self.assertIn('pointwise_annihilates', lean_pointwise_chain(r))

    def test_exhaustion_is_not_minimality(self):
        r = reduce_pointwise(multiply(T, B), lambda n: {n: 1}, lambda _: [])
        self.assertEqual(r['minimality'], 'not_certified')

    def test_prefix_repair_keeps_pointwise_semantics(self):
        # F is supported at1; (Q−1)E annihilates it. Identity does not,
        # but Q−q does, and is a proper order-zero reduction.
        T = {(1,1,0):1,(1,0,0):-1}
        B = {(0,0,0):1}
        f = lambda n: {0:1} if n==1 else {}
        r = reduce_pointwise(T,f,lambda _: [(T,B)],repair_prefix=True)
        self.assertEqual(r['result'], {(0,1,0):1,(0,0,1):-1})
        self.assertTrue(r['steps'][0]['prefix_repaired'])
        self.assertEqual(r['attempts'][0]['status'],'rejected')

    def test_missing_value(self):
        def missing(n): raise LookupError(n)
        r = reduce_pointwise(multiply(T, B), missing, lambda _: [(T, B)])
        self.assertEqual(r['status'], 'needs_values')

if __name__ == '__main__': unittest.main()
