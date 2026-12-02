import unittest

import numpy as np
from matplotlib.transforms import Bbox

from jonesrec.visualization.box._pipe_stills import _rasterize_pipe_faces, clearance_radius


class PipeDepthTest(unittest.TestCase):
    def test_overlapping_faces_exchange_visibility_along_their_length(self):
        sloping = np.array([(0, 0, -1), (8, 0, 1), (8, 4, 1), (0, 4, -1)])
        flat = sloping.copy()
        flat[:, 2] = 0
        faces = np.array([sloping, flat])
        colors = np.array([(1, 0, 0), (0, 0, 1)])
        for order in ([0, 1], [1, 0]):
            _, pixels = _rasterize_pipe_faces(faces[order], colors[order], Bbox.from_extents(0, 0, 8, 4))
            self.assertEqual(tuple(pixels[2, 1]), (255, 0, 0, 255))
            self.assertEqual(tuple(pixels[2, 6]), (0, 0, 255, 255))

    def test_clearance_uses_interiors_of_skew_segments(self):
        paths = [(np.array([[-3,0,0], [3,0,0]]), 'red'),
                 (np.array([[0,-3,1], [0,3,1]]), 'blue', 2)]
        radius = clearance_radius(paths, 1.)
        # Distance minus both radii leaves the larger diameter.
        self.assertAlmostEqual(1 - 3*radius, 4*radius)
