import json
import unittest
from check_le_construction import ROOT, CONTRACT, check_sources


class LeConstructionCorrespondence(unittest.TestCase):
    def sources(self):
        return {name: (ROOT/'twobridge'/name).read_text()
                for name in json.loads(CONTRACT.read_text())['module_ast_sha256']}

    def test_current_sources(self):
        self.assertGreater(len(check_sources()['bindings']), 30)

    def test_formatting_is_not_semantics(self):
        sources = self.sources()
        sources['le_geometry.py'] = sources['le_geometry.py'].replace('turns=slope-lk', 'turns = slope - lk')
        check_sources(sources)

    def test_reject_constructor_mutations(self):
        changes = [
            ('slide_geometry.py', "u,_=arc(p,m,'u')", "u,_=arc(p,m,'v')"),
            ('le_geometry.py', 'u+list(reversed(v))', 'u+v'),
            ('slide_geometry.py', 'omega[i:j+1]', 'omega[i:j]'),
            ('slide_geometry.py', 'omega[j:]+omega[:i+1]', 'omega[j:]+omega[:i]'),
            ('slide_geometry.py', 'b+list(reversed(connector))', 'b+connector'),
            ('slide_geometry.py', 'end[2]<F(3,4)', 'end[2]<F(1,4)'),
            ('slide_geometry.py', '(1-depth)*X+3*depth', '(1-depth)*X+2*depth'),
            ('slide_geometry.py', 'framings[0]!=framings[1]', 'False'),
            ('le_geometry.py', 'turns=slope-lk', 'turns=lk-slope'),
            ('le_geometry.py', 'abs(turns)*4', 'abs(turns)*3'),
            ('le_geometry.py', '(j if turns>0 else -j)%4', '(j if turns<0 else -j)%4'),
            ('basis_geometry.py', '1000 + 16*index', '1000 - 16*index'),
            ('basis_geometry.py', 'range(count)', 'range(count+1)'),
            ('basis_geometry.py', '10**11*(i+1)*(i+2)', '10**11'),
            ('production_geometry.py', 'peripheral_with_certificate(core, 0)', 'peripheral_with_certificate(core, 1)'),
            ('production_geometry.py', "reference-diagram['writhes'][0]", "reference+diagram['writhes'][0]"),
            ('k811_longitude_first_jet.py', '[as_curve(curve)]+basis(k)', '[as_curve(curve)]'),
            ('vertex_perturbation.py', 'str(F(coordinate))', 'str(F(0))'),
        ]
        for name, old, new in changes:
            with self.subTest(source=name, mutation=old):
                sources = self.sources()
                self.assertIn(old, sources[name])
                sources[name] = sources[name].replace(old,new,1)
                with self.assertRaises(ValueError):
                    check_sources(sources)

    def test_rebinding_rejected(self):
        sources = self.sources()
        sources['slide_geometry.py'] += '\nclose_pair = lambda a, b: (a, b)\n'
        with self.assertRaises(ValueError):
            check_sources(sources)


if __name__ == '__main__':
    unittest.main()
