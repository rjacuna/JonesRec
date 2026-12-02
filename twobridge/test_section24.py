"""Projection, relative-move and shared-slot checks for the §2.4 construction."""
import unittest
from fractions import Fraction as F

from production_geometry import ProductionGeometry
from punctured_fusion import compile_morse
from section24 import projection_cells, sample, select_slide, select_longitude, simplify_at_gamma
from tangle_words import graph


class Section24Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.geometry = ProductionGeometry.construct(3, 1)

    def test_first_valid_cut_skips_all_rotations_if_the_original_view_works(self):
        from unittest.mock import Mock
        from section24 import first_projection
        diagram = {'block_loop_certificate': {'pierced_edges': [(-1, 0), (-2, 0)]}}
        compile_candidate = Mock(return_value=(diagram, [['block_loop', 1, 2]]))
        selected, record = first_projection(2, compile_candidate)
        compile_candidate.assert_called_once_with(None)
        self.assertIs(selected, diagram)
        self.assertIsNone(record['side_tangent'])

    def test_length_bound_against_full_compiler_in_every_trefoil_right_slide_cell(self):
        polygon = self.geometry.right
        lengths = []
        for count, lo, hi in projection_cells(polygon, 2):
            slope = sample(lo, hi)
            if not slope:
                continue
            try:
                word = compile_morse([polygon],side_tangent=-1/slope,loop_slice=F(1,2))
            except ValueError:  # A nongeneric representative is inadmissible.
                continue
            length = len(word['instructions']) - 1
            self.assertEqual(length, count)
            lengths.append(length)
        chosen, search = select_slide(polygon, shortest=True)
        self.assertGreater(len(set(lengths)), 1)
        self.assertEqual(search['initial_letters'], min(lengths))
        self.assertEqual(len(chosen['instructions'])-1, min(lengths))

    def test_slide_cut_and_framing_survive_relative_moves(self):
        diagram, _ = select_slide(self.geometry.left)
        entry = simplify_at_gamma(self.geometry.left, diagram, 1)
        result = entry['simplification']
        self.assertEqual((result['source_cut'],len(result['source_instructions'])),(3,12))
        self.assertEqual((result['cut'],len(result['instructions'])),(3,7))
        self.assertEqual(result['source_instructions'][3],result['instructions'][3])
        self.assertEqual([result[s]['framing_shift'] for s in ('left','right')],[0,-1])
        self.assertEqual(entry['framing'], -1)

    def test_four_strand_disk_and_algebraic_meridian_at_same_longitude_cut(self):
        diagram, search = select_longitude(self.geometry)
        cut = diagram['instructions']
        i, = [i for i,e in enumerate(cut) if e[0]=='block_loop']
        prefix = [e[:2] if e[0]=='cup' else e for e in cut[:i]]
        colors = graph(prefix)['output_colors']
        _, start, width = cut[i]
        self.assertEqual(sorted(colors[start:start+width]), ['1','1','a','a'])
        pos = diagram['meridian_position']-1
        self.assertEqual(sorted(colors[pos:pos+2]), ['1','a'])
        self.assertEqual(search['initial_letters'],len(cut)-1)

    def test_algebraic_gamma_matches_drawn_loop_after_relative_moves(self):
        from basis_geometry import basis_polygon
        from punctured_fusion import evaluate as direct
        from u_moment_engine import colors, evaluate
        from section24 import prepare

        design = prepare(self.geometry)
        for side, entry in design['designs'].items():
            with self.subTest(side=side):
                polygon = self.geometry.polygon(side)
                reference = compile_morse([polygon])
                source = design['designs']['U'] if side=='V' else entry
                diagram = dict(source['diagram'], original_bracket_writhe=reference['writhes'][0],
                               peak_objects=source['diagram']['source_diagram']['peak_objects'])
                if side=='V':
                    self.assertNotIn('diagram', entry)
                    cut = source['simplification']['cut']
                    position = design['transported_meridian']['position']
                    word = diagram['instructions']
                    diagram['instructions'] = word[:cut]+[['crossing',position,-1]]*2+word[cut:]
                values, _ = evaluate(diagram, 2, 1)
                explicit = compile_morse([polygon, basis_polygon(0)])
                expected, _ = direct(explicit, [1,1], 2,2,2)
                self.assertEqual(colors(values,1)[1], expected)

    def test_published_trefoil_word_and_its_framings(self):
        """Read the exhibited 12+14 word and compare both slopes with drawn loops."""
        import json
        from pathlib import Path
        from basis_geometry import basis_polygon
        from punctured_fusion import evaluate as direct
        from u_moment_engine import colors, evaluate

        word = json.loads((Path(__file__).parent/'fixtures/trefoil-longitude-section24.json').read_text())
        left, right = word['words']
        from unittest.mock import patch
        with patch('section24.projection_cells', side_effect=AssertionError('unexpected optimization')):
            original, _ = select_longitude(self.geometry)
        reduced = simplify_at_gamma(self.geometry.u, original, 1)['simplification']
        self.assertEqual(reduced['instructions'], left + [['block_loop', *word['block']]] + right)
        self.assertEqual([len(left), len(right)], [12, 14])
        for side in ('U','V'):
            reference = compile_morse([self.geometry.polygon(side)])
            twist = [['crossing',word['meridian_position'],word['meridian_sign']]] * (2 if side=='V' else 0)
            diagram = dict(instructions=left+twist+[['block_loop',*word['block']]]+right,
                           writhes=[word['writhe']],original_bracket_writhe=reference['writhes'][0],peak_objects=8)
            result, _ = evaluate(diagram, 2, 1)
            for j in (0,1):
                curves = [self.geometry.polygon(side)]+[basis_polygon(k) for k in range(j)]
                exact, _ = direct(compile_morse(curves),[1]*len(curves),2,2,2)
                self.assertEqual(colors(result,1)[j],exact)
