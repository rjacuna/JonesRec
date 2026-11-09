"""Boundary round trips and exact framing for relative Morse simplification."""
import unittest
import tangle_words as T
from production_geometry import ProductionGeometry
from peripheral_cutouts import compile_family,enhance_family
from mixed_fusion_tree import KL
from punctured_fusion import evaluate


def value(word,a,c):
    events=[e+[0] if e[0]=='cup' and len(e)==2 else e for e in word]
    d={'instructions':events,'peak_objects':100,'geometric_perturbation_certified':True}
    return evaluate(d,[1],a,a,c)[0]


class OpenTangleTests(unittest.TestCase):
    def test_identity_and_curl_framing(self):
        self.assertEqual(T.simplify([],max_states=1,pickup=False)['instructions'],[])
        for sign in (-1,1):
            word=[['cup',1],['crossing',2,sign],['cap',1]]
            out=T.simplify(word,max_states=1,pickup=False)
            self.assertEqual(out['after_crossings'],0)
            for a,c in [(1,0),(1,2),(2,2)]:
                self.assertEqual(value(word,a,c),(-KL.A**3)**out['framing_shift']*value(out['instructions'],a,c))

    def test_fixed_gamma_marker_is_not_simplified_away(self):
        word=[['cup',1],['block_loop',1,2],['cap',1]]
        out=T.simplify(word,0,1,max_states=1,pickup=False)
        self.assertEqual(out['output_colors'],['a','1','1','a'])
        with self.assertRaisesRegex(ValueError,'fixed gamma cut'):
            T.simplify(word,max_states=1,pickup=False)

    def test_preserve_cut_reassembles_and_retains_framing(self):
        curl=[['cup',1],['crossing',2,1],['cap',1]]
        word=curl+[['block_loop',0,2]]+curl
        out=T.simplify_preserving_cut(word,max_states=1,pickup=False)
        self.assertEqual(out['instructions'][out['cut']],['block_loop',0,2])
        self.assertEqual(out['cut_colors'],['a','a'])
        self.assertEqual(out['framing_shift'],out['left']['framing_shift']+out['right']['framing_shift'])
        self.assertNotEqual(out['framing_shift'],0)
        plain=[e for e in out['instructions'] if e[0]!='block_loop']
        for a,c in [(1,0),(1,2),(2,2)]:
            self.assertEqual(value(curl+curl,a,c),(-KL.A**3)**out['framing_shift']*value(plain,a,c))

    def test_trefoil_side_view_preserves_slide_channel_weights(self):
        from fractions import Fraction
        from slide_geometry import slide
        from u_moment_engine import compile_curve, evaluate

        # x + 10*y orders points as a horizontal side view rotated about z.
        for side, curve in zip(('left', 'right'), slide(3, 1)):
            with self.subTest(side=side):
                diagram, _ = compile_curve(curve, shear=Fraction(10))
                simplified = T.simplify_preserving_cut(diagram['instructions'])
                self.assertEqual(simplified['cut_colors'], ['1', 'a', 'a', '1'])
                marker = ['block_loop', 1, 2]
                self.assertEqual(diagram['instructions'][simplified['source_cut']], marker)
                self.assertEqual(simplified['instructions'][simplified['cut']], marker)
                self.assertLess(len(simplified['instructions']), len(diagram['instructions']))
                shorter = dict(diagram, instructions=simplified['instructions'])
                correction = (-KL.A**3)**simplified['framing_shift']
                for a, b in ((1, 0), (2, 1)):  # total color c = 2b
                    before, _ = evaluate(diagram, a, b)
                    after, _ = evaluate(shorter, a, b)
                    self.assertEqual(before, correction * after)

    def test_preserve_cut_validates_marker(self):
        for word in ([],[['block_loop',0,2],['block_loop',0,2]], [['block_loop',1,2]]):
            with self.assertRaises(ValueError):T.simplify_preserving_cut(word,max_states=1,pickup=False)

    def test_closed_components_belong_to_their_own_piece(self):
        loop=[['cup',1],['cap',1]]
        first=T.simplify(loop+loop,0,2,max_states=1,pickup=False)
        second=T.simplify(loop+loop,2,4,max_states=1,pickup=False)
        for result in (first,second):
            self.assertEqual(result['instructions'],[['cup',0],['cap',0]])
            self.assertEqual(value(result['instructions'],1,0),value(loop,1,0))

    def test_puncture_colours_and_boundary_are_preserved(self):
        word=[['crossing',1,1],['crossing',1,-1]]
        out=T.simplify(word,max_states=8,pickup=False)
        self.assertEqual(out['input_colors'],['a','a'])
        self.assertEqual(out['output_colors'],['a','a'])
        self.assertEqual(out['after_crossings'],0)
        for a,c in [(1,0),(1,2),(2,4)]:self.assertEqual(value(word,a,c),value(out['instructions'],a,c))

    def test_shared_meridian_and_half_roundtrip(self):
        family=compile_family(ProductionGeometry.construct(3,1));parts=family['cutouts']
        self.assertEqual(parts['common_middle'],[])
        self.assertEqual(len(parts['meridian']),2)
        for side in ('U','V'):
            expected=parts['common_prefix']+(parts['meridian'] if side=='V' else [])+[parts['gamma']]+parts['common_right']
            self.assertEqual(family['designs'][side]['diagram']['instructions'],expected)
        word=[e for e in family['designs']['U']['diagram']['instructions'] if e[0]!='block_loop']
        cut=len(parts['common_prefix'])
        for start,stop in [(0,cut),(cut,len(word))]:
            spec,inside,_,bottom,top=T.marked_graph(word,start,stop)
            emitted=T.to_word(spec,inside,bottom,top,T.graph(word[:start])['output_colors'])
            rebuilt=word[:start]+emitted+word[stop:]
            for a,c in [(1,0),(1,2)]:self.assertEqual(value(word,a,c),value(rebuilt,a,c))

    def test_family_simplification_and_framing(self):
        g=ProductionGeometry.construct(3,1);source=compile_family(g);result=enhance_family(g,max_states=32,pickup=False)
        for side in ('U','V'):
            a=source['designs'][side];b=result['designs'][side]
            wa=[e for e in a['diagram']['instructions'] if e[0]!='block_loop']
            wb=[e for e in b['diagram']['instructions'] if e[0]!='block_loop']
            for colour,channel in [(1,0),(1,2)]:
                self.assertEqual((-KL.A**3)**a['framing']*value(wa,colour,channel),
                                 (-KL.A**3)**b['framing']*value(wb,colour,channel))


if __name__=='__main__':unittest.main()
