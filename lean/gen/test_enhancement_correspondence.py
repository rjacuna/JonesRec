import json
import unittest
from check_enhancement_correspondence import CONTRACT, ROOT, check_sources


class EnhancementCorrespondence(unittest.TestCase):
    def sources(self):
        return {name: (ROOT / 'twobridge' / name).read_text()
                for name in json.loads(CONTRACT.read_text())['module_ast_sha256']}

    def test_current_source(self):
        self.assertGreater(len(check_sources()['operations']), 20)

    def reject(self, name, old, new):
        sources = self.sources()
        self.assertIn(old, sources[name])
        sources[name] = sources[name].replace(old, new, 1)
        with self.assertRaises(ValueError):
            check_sources(sources)

    def test_r1_wrong_sign(self):
        self.reject('graph_bracket.py', '-3 if a_loop else 3', '3 if a_loop else -3')

    def test_r1_double_loop(self):
        self.reject('graph_bracket.py', 'loops.remove((0,0))', 'pass')

    def test_initial_wrong_sign(self):
        self.reject('relative_fusion.py', 'Poly.const(-1,exponent)', 'Poly.const(1,exponent)')

    def test_initial_color_guard_removed(self):
        self.reject('relative_fusion.py', 'if metadata[h[0]]!=(1,1):continue', 'if False:continue')

    def test_r2_parity_removed(self):
        self.reject('graph_bracket.py', 'and h[1]%2==dest[1]%2', '')

    def test_r3_marked_guard_removed(self):
        self.reject('graph_bracket.py', 'or w!=(0,0):continue', ':continue')

    def test_r3_boundary_port_changed(self):
        self.reject('graph_bracket.py', 'new=[H(A,a),H(B,b+1)', 'new=[H(A,a+1),H(B,b+1)')

    def test_reconnect_wrong_orientation(self):
        self.reject('graph_bracket.py', 'out[dest]=(start,inverse(total))', 'out[dest]=(start,total)')

    def test_potential_wrong_sign(self):
        self.reject('graph_bracket.py', 'neg(pot.get(dest[0],(0,0)))', 'pot.get(dest[0],(0,0))')

    def test_initial_factor_overwritten(self):
        self.reject('u_laurent_engine.py', 'factor = factor*extra', 'factor = extra')

    def test_search_factor_overwritten(self):
        self.reject('structural_envelope.py', "G.Poly(U.decode(spec['factor']))*extra", 'extra')

    def test_replay_guard_removed(self):
        self.reject('structural_burden.py', 'assert face in G.r3_faces(e)', 'assert True')

    def test_global_rebinding_rejected(self):
        sources = self.sources()
        sources['graph_bracket.py'] += '\nr3 = lambda edges, face: edges\n'
        with self.assertRaises(ValueError):
            check_sources(sources)


if __name__ == '__main__':
    unittest.main()
