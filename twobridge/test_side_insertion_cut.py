"""Rotated side-view cuts checked against independently inserted diagrams."""
import unittest
from fractions import Fraction as F
from side_insertion_cut import find_side_insertion_cut
from slide_geometry import slide
from basis_geometry import basis_polygon
from punctured_fusion import compile_morse, evaluate as direct_value
from u_moment_engine import evaluate, colors
from mixed_fusion_tree import KL


class SideInsertionCutTests(unittest.TestCase):
    def test_geometry_and_explicit_insertion(self):
        for presentation in ((3,1),(5,3),(7,3)):
            for side,curve in enumerate(slide(*presentation)):
                with self.subTest(presentation=presentation,side=side):
                    d=find_side_insertion_cut([curve])
                    self.assertEqual(d['projection']['kind'],'rotated-side')
                    self.assertEqual(d['horizontal_shear'],'0')
                    self.assertEqual(d['cut']['block_length'],2)
                    cert=d['block_loop_certificate']
                    self.assertTrue(cert['certified'])
                    points=[tuple(map(F,p)) for p in cert['physical_slice_points']]
                    self.assertEqual([points[i] for i in cert['contiguous_indices']],[(1,1),(5,1)])
                    # Normalize to the original unsheared blackboard diagram.
                    plain=compile_morse([curve])
                    d['original_bracket_writhe']=plain['writhes'][0]
                    moments,_=evaluate(d,2,1)
                    inserted=colors(moments,1)
                    for j in (0,1):
                        explicit=compile_morse([curve]+[basis_polygon(i) for i in range(j)])
                        expected,_=direct_value(explicit,[1]*(j+1),2,2,2)
                        self.assertEqual(inserted[j],expected)

    def test_retry_reduces_rotation(self):
        from unittest.mock import patch
        calls=[]
        def retry(*args,**kwargs):
            calls.append(kwargs['side_tangent'])
            if len(calls)==1: raise ValueError('coincident Morse events')
            return compile_morse(*args,**kwargs)
        with patch('side_insertion_cut.compile_morse',side_effect=retry):
            d=find_side_insertion_cut([slide(3,1)[0]])
        self.assertEqual(calls,[F(1,4),F(1,8)])
        self.assertEqual(d['side_view_search']['attempts'],2)

    def test_invalid_options(self):
        with self.assertRaises(ValueError): find_side_insertion_cut([slide(3,1)[0]],attempts=0)
        with self.assertRaises(ValueError): compile_morse([slide(3,1)[0]],side_tangent=0)
        with self.assertRaises(ValueError): compile_morse([slide(3,1)[0]],side_tangent=F(1,4),horizontal_shear=1)

if __name__=='__main__':unittest.main()
