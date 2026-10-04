"""Coordinate and object-lifetime regressions for bounded restoration."""
import unittest
import weakref
from consuming_flat_rows import restore_row_into, restore_tensor_into


class Value:
    def __init__(self, value):
        self.value = value


class ConsumingRowsTest(unittest.TestCase):
    def test_tensor_order_and_consumed_pair_lifetime(self):
        left = [Value(i + 1) for i in range(4)]
        right = [Value(20 + i) for i in range(4)]
        refs = [(weakref.ref(x), weakref.ref(y)) for x, y in zip(left, right)]
        visits = []
        def leaf(x, y):
            j = x.value - 1
            self.assertEqual(len(left), j)
            self.assertEqual(len(right), j)
            for a, b in refs[j + 1:]:
                self.assertIsNone(a())
                self.assertIsNone(b())
            visits.append(j)
            return x, y
        answer = [None] * 8
        self.assertIs(restore_tensor_into(answer, left, right, leaf,
            lambda x: x.value), answer)
        self.assertEqual(answer, [1, 20, 2, 21, 3, 22, 4, 23])
        self.assertEqual(visits, [3, 2, 1, 0])
        self.assertEqual((left, right), ([], []))
        self.assertTrue(all(a() is None and b() is None for a, b in refs))

    def test_flat_order_and_lifetime(self):
        values = [Value(i) for i in range(5)]
        refs = [weakref.ref(x) for x in values]
        answer = [None] * 5
        restore_row_into(answer, values, lambda x: x.value)
        self.assertEqual(answer, list(range(5)))
        self.assertEqual(values, [])
        self.assertTrue(all(r() is None for r in refs))

    def test_dimensions_rejected_before_consuming(self):
        a, b = [1, 2], [3]
        with self.assertRaises(ValueError):
            restore_tensor_into([0] * 4, a, b, lambda x, y: (x, y), int)
        self.assertEqual((a, b), ([1, 2], [3]))
        with self.assertRaises(ValueError):
            restore_row_into([0], a, int)
        self.assertEqual(a, [1, 2])

    def test_empty_rows(self):
        self.assertEqual(restore_row_into([], [], int), [])
        self.assertEqual(restore_tensor_into([], [], [], lambda x, y: (x, y), int), [])


if __name__ == '__main__':
    unittest.main()
