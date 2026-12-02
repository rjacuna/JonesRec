"""The pipe view retains the positive meridian marked in the planar source."""
from copy import deepcopy
import json
from math import atan2, pi
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from jonesrec import Knot


def winding(steps):
    """Signed winding of the transverse profile around the closing strand."""
    angles = [atan2(x * yy - y * xx, x * xx + y * yy)
              for (_, x, y), (_, xx, yy) in zip(steps, steps[1:])]
    return sum(angles) / (2 * pi)


class PipeMeridianTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.box = Knot('3_1').plot_diagrams(
            basis=1, colors={'longitude': 'blue', 'meridian': 'magenta'})
        cls.data = cls.box.data

    def test_added_positive_turn_follows_the_common_negative_longitude(self):
        from jonesrec.visualization.box._box_stills import _closing_profile
        profiles = {side: _closing_profile(self.data, side, .04)
                    for side in ('U', 'V')}
        u, ur = profiles['U']
        v, vr = profiles['V']
        split = .75
        self.assertEqual([p for p in u if p[0] <= split],
                         [p for p in v if p[0] <= split])
        self.assertAlmostEqual(winding(u), -4)
        self.assertAlmostEqual(winding(v), -3)
        self.assertAlmostEqual(winding([p for p in v if p[0] >= split]), 1)
        self.assertEqual(set(ur), {'U'})
        self.assertEqual(len(ur), len(u) - 1)
        self.assertEqual(len(vr), len(v) - 1)
        self.assertEqual(set(vr), {'U', 'meridian'})
        for a, b, role in zip(v, v[1:], vr):
            self.assertEqual(role, 'meridian' if a[0] >= split else 'U')
            if role == 'meridian':
                self.assertGreaterEqual(b[0], split)

    def test_pipe_marking_agrees_with_the_planar_source(self):
        from jonesrec.visualization.box._box_stills import _closing_profile
        from jonesrec._worker import setup, peripheral_connectivity
        setup()
        spec = peripheral_connectivity({'geometry': self.data, 'side': 'V'})
        planar_roles = {role for _, _, runs in spec['strand_coloring']['arcs']
                        for _, role in runs}
        _, pipe_roles = _closing_profile(self.data, 'V', .04)
        self.assertEqual(set(pipe_roles), {'U', 'meridian'})
        self.assertTrue(set(pipe_roles) <= planar_roles)
        marking = self.data['meridian_marking']
        self.assertEqual(marking['added_turns'], 1)
        self.assertTrue(all(self.data['segment_roles']['V'][i] == 'meridian'
                            for i in marking['segments']))
        self.assertEqual(self.data['curves']['V'][:len(self.data['curves']['U'])],
                         self.data['curves']['U'])

    def test_role_reporting_preserves_layout_and_source_data(self):
        import numpy as np
        from jonesrec.visualization.box._box_stills import _projection_layout
        before = deepcopy(self.data)
        for side in ('U', 'V'):
            plain = _projection_layout(self.data, side)
            marked = _projection_layout(self.data, side, with_roles=True)
            self.assertEqual(len(plain), 7)
            self.assertEqual(len(marked), 8)
            for old, new in zip(plain, marked[:7]):
                np.testing.assert_allclose(old, new)
            self.assertEqual(len(marked[-1]), len(marked[1]) - 1)
            self.assertEqual(set(marked[-1]),
                             {'U'} if side == 'U' else {'U', 'meridian'})
        self.assertEqual(self.data, before)

    def test_marked_pipe_curves_have_the_requested_linking_numbers(self):
        from jonesrec.visualization.box._box_stills import _projection_layout
        from jonesrec.visualization.box._parallel_layout import intersection, cross, sub
        for side, expected in (('U', 0), ('V', 1)):
            core, curve, core_depth, curve_depth, *_ = _projection_layout(self.data, side)
            crossing_sum = 0
            for i, (a, b) in enumerate(zip(core, core[1:])):
                for j, (c, d) in enumerate(zip(curve, curve[1:])):
                    hit = intersection(a, b, c, d)
                    if hit is None:
                        continue
                    t, u = hit
                    depth = (core_depth[i] + t * (core_depth[i + 1] - core_depth[i])
                             - curve_depth[j] - u * (curve_depth[j + 1] - curve_depth[j]))
                    crossing_sum += 1 if cross(sub(b, a), sub(d, c)) * depth > 0 else -1
            self.assertEqual(crossing_sum, 2 * expected)

    def test_public_still_colors_both_views_and_reports_the_same_roles(self):
        from jonesrec.visualization.box._pipe_stills import draw_pipes
        before = deepcopy(self.box.data)
        with tempfile.TemporaryDirectory() as folder:
            for side in ('U', 'V'):
                path = Path(folder) / (side + '.png')
                with patch('jonesrec.visualization.box._pipe_stills.draw_pipes', wraps=draw_pipes) as draw:
                    self.box.save_still(path, which=side, dpi=60, min_clearance=.3)
                self.assertTrue(path.read_bytes().startswith(b'\x89PNG\r\n\x1a\n'))
                self.assertEqual(draw.call_count, 2)
                report = json.loads(path.with_suffix('.png.rendering.json').read_text())
                fields = ('insertion_segment_roles', 'closing_detail_segment_roles')
                for call, field in zip(draw.call_args_list, fields):
                    points, _, _, colors = call.args[1][1]
                    self.assertEqual(len(colors), len(points) - 1)
                    self.assertEqual(colors, [report['colors'][r] for r in report[field]])
                    expected = {'#0000ff'} if side == 'U' else {'#0000ff', '#ff00ff'}
                    self.assertEqual(set(colors), expected)
                self.assertGreaterEqual(report['minimum_parallel_track_clearance_px'], .3)
        self.assertEqual(self.box.data, before)


class EdgeRoleTransportTests(unittest.TestCase):
    def test_shallow_crossing_subdivision_inherits_the_parent_edge_role(self):
        from jonesrec.visualization.box._parallel_layout import parallel_crossing_transition
        paths = [[(-2, 0), (2, 0)], [(-2, -.2), (2, .2)]]
        depths = [[1, 1], [0, 0]]
        expected_paths, expected_depths = parallel_crossing_transition(paths, depths)
        changed, changed_depths, roles = parallel_crossing_transition(
            paths, depths, edge_roles=[['U'], ['meridian']])
        self.assertEqual(changed, expected_paths)
        self.assertEqual(changed_depths, expected_depths)
        self.assertEqual(roles[0], ['U'])
        self.assertEqual(roles[1], ['meridian'] * 3)


if __name__ == '__main__':
    unittest.main()
