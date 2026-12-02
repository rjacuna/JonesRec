"""Stored crossings, disconnected components, and markings survive plotting."""
import json
from pathlib import Path
import tempfile
import unittest

from jonesrec import ConnectivityDiagram


def trefoil_spec():
    from spherogram import Link
    link = Link('3_1')
    ids = {c: i for i, c in enumerate(link.crossings)}
    return dict(edges=[[ids[c], h, ids[u], k, 0, 0]
                       for c in link.crossings for h, (u, k) in enumerate(c.adjacent)],
                loops=[], factor=[[0, 0, 0, 0, 1]], order=[2, 0, 1])


class ConnectivityTests(unittest.TestCase):
    def test_layout_and_export_preserve_crossings_and_markings(self):
        spec = trefoil_spec()
        spec['edges'][0][-2:] = [2, -1]
        diagram = ConnectivityDiagram(spec)
        self.assertEqual(sorted(c[3] for c in diagram.layout()['crossings']), [0, 1, 2])
        self.assertEqual(diagram.spec, spec)
        with tempfile.TemporaryDirectory() as directory:
            path = diagram.export(Path(directory)/'diagram.json')
            restored = ConnectivityDiagram.from_file(path)
            self.assertEqual(restored.spec, spec)
            svg = diagram.save(Path(directory)/'diagram.svg', indexed=True).read_text()
            self.assertIn('<svg', svg)

    def test_disconnected_crossing_graphs(self):
        spec = trefoil_spec()
        spec['edges'] += [[v+3, h, u+3, k, a, b] for v, h, u, k, a, b in list(spec['edges'])]
        spec['order'] += [5, 3, 4]
        self.assertEqual(len(ConnectivityDiagram(spec).layout()['crossings']), 6)

    def test_crossing_free_components_are_drawn(self):
        diagram = ConnectivityDiagram(dict(edges=[], order=[], loops=[[1, 0], [0, 1]], factor=[]))
        self.assertEqual(len(diagram.plot().axes[0].patches), 2)

    def test_bad_port_pairing_is_rejected(self):
        spec = trefoil_spec()
        spec['edges'][0][2:4] = [100, 0]
        with self.assertRaisesRegex(ValueError, 'reciprocally'):
            ConnectivityDiagram(spec)

    def test_repeated_processing_entry_is_rejected(self):
        spec = trefoil_spec()
        spec['order'] = [0, 0, 1, 2]
        with self.assertRaisesRegex(ValueError, 'exactly once'):
            ConnectivityDiagram(spec)


if __name__ == '__main__':
    unittest.main()
