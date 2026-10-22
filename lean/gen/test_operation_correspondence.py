import unittest
from check_operation_correspondence import RUNTIME, check, check_source


class OperationCorrespondence(unittest.TestCase):
    def test_production_source(self):
        self.assertIn('operations', check())

    def reject(self, old, new):
        source = (RUNTIME / 'run.py').read_text()
        self.assertIn(old, source)
        with self.assertRaises(ValueError):
            check_source(source.replace(old, new, 1))

    def test_wrong_norm_factor(self):
        self.reject('theta(previous,a,terminal)', 'theta(previous,a,a)')

    def test_wrong_normalization_root(self):
        self.reject('mul(delta(bb+bb))', 'mul(delta(aa+aa))')

    def test_wrong_pairing_operand(self):
        self.reject('value*right[state]*fused_norm', 'value*left[state]*fused_norm')

    def test_wrong_framing_sign(self):
        self.reject("(-A**3)**d['framing']", "(-A**3)**(-d['framing'])")

    def test_wrong_meridian_power(self):
        self.reject('1/G.power(ch+ch+2))**j', '1/G.power(ch+ch+2))**(j+1)')

    def test_missing_intersection_guard(self):
        self.reject('if state in right:', 'if state in left:')

    def test_wrong_initial_channel(self):
        self.reject('states={(bb+bb,):F(1)}', 'states={(aa+aa,):F(1)}')

    def test_extra_weight_mutation(self):
        self.reject('return decode_columns(rows)',
                    'weights = {}\n  return decode_columns(rows)')


if __name__ == '__main__':
    unittest.main()
