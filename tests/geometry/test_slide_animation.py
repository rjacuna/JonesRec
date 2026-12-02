"""Regression for the figure-eight ribbon and its fixed versus moving pipe widths."""
import unittest
from fractions import Fraction
from unittest.mock import patch

import numpy as np


class SlideAnimationTest(unittest.TestCase):
    def test_figure_eight_uses_one_world_radius_on_both_sides(self):
        from sage.all import point3d
        from jonesrec import _backend
        from jonesrec.visualization.box._pipe_stills import clearance_radius
        from jonesrec.visualization.slides._slide_animation import slide_animation

        data = _backend.call('slide_ribbon', {'presentation': [5, 3]})
        arcs = [np.array([[float(Fraction(v)) for v in p] for p in data[key]])
                for key in ('left_arc', 'right_arc', 'connector')]
        left, right, connector = arcs
        connector = np.vstack((left[-1], connector, left[0]))
        colors = {'left': 'red', 'right': 'blue', 'connector': 'green'}
        radius = data['pipe_radius']
        self.assertEqual(radius, .014)
        self.assertGreaterEqual(clearance_radius([(a, None) for a in (left,right,connector)], 1), radius)
        for side, fixed, moving_color in [('left', left, '#0000ff'), ('right', right, '#ff0000')]:
            with patch('jonesrec.visualization.box._box_interactive.sage_pipe', return_value=point3d((0,0,0))) as pipe:
                slide_animation(data, side, colors=colors)
            calls = [call.args for call in pipe.call_args_list]
            np.testing.assert_allclose(calls[0][0], fixed)
            self.assertEqual({r for _,_,r in calls}, {radius})
            moving = [p for p,color,_ in calls if color == moving_color]
            self.assertEqual(len(moving), 30)
            for path in moving:
                endpoints = path[[0,-1]]
                if np.linalg.norm(endpoints[0]-left[0]) > 1e-8:
                    endpoints = endpoints[::-1]
                np.testing.assert_allclose(endpoints, left[[0,-1]], atol=1e-8)

    def test_three_views_keep_disk_geometry_when_gamma_is_hidden(self):
        from jonesrec import _backend
        from jonesrec.visualization.slides._slide_animation import slide_animation

        data = _backend.call('slide_ribbon', {'presentation': [3, 1]})
        with patch('jonesrec.visualization.slides._slide_three_views.three_panel_view',
                   side_effect=lambda scene, record: record):
            for side in ('left', 'right'):
                options = dict(three_views=True, record_knot='3_1',
                               gamma_width=4.2, gamma_height=.3)
                hidden = slide_animation(data, side, show_gamma=False, **options)
                shown = slide_animation(data, side, show_gamma=True, **options)
                self.assertEqual(hidden['curves'], shown['curves'][:1])
                self.assertEqual(hidden['insertion_disk'], shown['curves'][1])
                self.assertEqual(hidden['insertion_disk'], shown['insertion_disk'])
