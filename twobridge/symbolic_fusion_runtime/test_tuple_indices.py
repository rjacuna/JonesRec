"""Regression tests for runtime guards; universal laws are checked in Lean."""
import unittest

import tuple_indices as T


class TupleIndexTests(unittest.TestCase):
    def test_invalid_events_are_rejected_before_indexing(self):
        colors = (1, 1)
        for event in (('crossing', -1, 1), ('crossing', 0, 1),
                      ('crossing', 2, 1), ('crossing', 1, 0),
                      ('crossing', True, 1), ('cap', -1), ('cap', 1),
                      ('cup', -1), ('cup', 3), ('cup', 0, 1), ('unknown', 0)):
            with self.subTest(event=event), self.assertRaises(ValueError):
                T.event_layout(colors, event)
        with self.assertRaises(ValueError):
            T.event_layout((1, 2), ('cap', 0))

    def test_malformed_states_are_rejected(self):
        for state in ((), (0, 1)):
            with self.assertRaises(ValueError):
                T.crossing_context((1, 1), state, 1)
            with self.assertRaises(ValueError):
                T.cap_context((1, 1), state, 0)
        with self.assertRaises(ValueError):
            T.cup_head((), (0,), 0)

    def test_empty_boundary_and_terminal_cap(self):
        self.assertEqual(T.cup_head((), (), 0), (0,))
        self.assertEqual(T.cap_remove((1, 1), (0,), 0), ())
        self.assertEqual(T.next_colors((1, 1), 'cap', 0, 1), ())
        self.assertEqual(T.event_layout((1, 1), ('cup', 0), True), ('cap', [0]))
        self.assertEqual(T.event_layout((), ('cap', 0), True), ('cup', [0]))

    def test_splices_preserve_the_other_entries(self):
        state = tuple(range(12))
        for k in range(len(state)):
            result = T.replace(state, k, 'new')
            self.assertEqual(result[k], 'new')
            self.assertEqual(result[:k], state[:k])
            self.assertEqual(result[k+1:], state[k+1:])
        for p in range(1, len(state)+2):
            expanded = T.cup_insert(state, p, 'i', 'x')
            colors = (1,) * (len(expanded)+1)
            self.assertEqual(T.cap_remove(colors, expanded, p), state)

    def test_all_boundary_positions_and_block_sizes(self):
        for width in range(2, 18):
            colors = tuple(('color', i) for i in range(width))
            state = tuple(('state', i) for i in range(width-1))
            for p in range(1, width):
                for n in range(1, width-p+1):
                    layout = T.BlockLayout(colors, p, n)
                    prefix, local, suffix = layout.split(state)
                    self.assertEqual(layout.join(prefix, local, suffix), state)
                    self.assertEqual((len(prefix), len(local), len(suffix)),
                                     (p-1, n-1, width-p-n+1))
                    first, pre, blockfirst, block, terminal, post = layout.norm_parts(state)
                    self.assertEqual(first, colors[0])
                    self.assertEqual(len(list(pre)), p-1)
                    self.assertEqual(blockfirst, colors[p])
                    self.assertEqual(len(list(block)), n-1)
                    self.assertEqual(terminal, state[p+n-2])
                    self.assertEqual(len(list(post)), width-p-n)
                    self.assertEqual(layout.channel(state), colors[p] if n == 1 else state[p+n-3])
                    for stage in range(n-1):
                        u, prev, old, following, end = layout.parameters(prefix, local, suffix, stage)
                        self.assertEqual(u, state[p-2] if p > 1 else colors[0])
                        self.assertEqual(prev, colors[p] if stage == 0 else local[stage-1])
                        self.assertEqual(old, state[p+stage-1])
                        self.assertEqual(following, colors[p+stage+1])
                        self.assertEqual(end, state[p+stage])
                        local = T.replace(local, stage, ('new', stage))

    def test_bad_block_or_worker_group_is_rejected(self):
        for p, n in ((0, 1), (-1, 2), (1, 0), (1, 3), (True, 1)):
            with self.assertRaises(ValueError):
                T.BlockLayout((1, 1, 1), p, n)
        layout = T.BlockLayout((1, 1, 1), 1, 2)
        with self.assertRaises(ValueError):
            layout.split(())
        with self.assertRaises(ValueError):
            layout.parameters((), (0,), (), 0)
        with self.assertRaises(ValueError):
            layout.parameters((), (0,), (0,), 1)


if __name__ == '__main__':
    unittest.main()
