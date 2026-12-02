"""Notebook MIME rendering and physically sized paper exports."""
import base64
import io
import re
import tempfile
import unittest
from pathlib import Path
from PIL import Image
from jonesrec import Knot


class NotebookBoxOutputsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.insertion=Knot('5_2').longitude(2)

    def test_inline_picture_formats(self):
        for fmt,signature in (('png',b'\x89PNG'),('jpeg',b'\xff\xd8')):
            net=self.insertion.box_net(format=fmt,dpi=72)
            markup=net._repr_html_()
            raw=base64.b64decode(markup.split('base64,')[1].split('"')[0])
            self.assertTrue(raw.startswith(signature))
            picture=Image.open(io.BytesIO(raw))
            self.assertGreater(picture.width,picture.height)
            self.assertIsNone(net._repr_svg_())
        self.assertTrue(self.insertion.box_net()._repr_svg_().startswith('<svg'))

    def test_pdf_links_and_actual_paper_sizes(self):
        for paper,expected in [('A4',(297,210)),('letter',(279.4,215.9))]:
            net=self.insertion.box_net(format='pdf',paper=paper)
            markup=net._repr_html_()
            self.assertIn('download=',markup)
            raw=base64.b64decode(markup.split('base64,')[1].split('"')[0])
            self.assertTrue(raw.startswith(b'%PDF-'))
            size=re.search(rb'/MediaBox\s*\[\s*0\s+0\s+([\d.]+)\s+([\d.]+)',raw)
            self.assertIsNotNone(size)
            for actual,mm in zip(size.groups(),expected):
                self.assertAlmostEqual(float(actual),mm*72/25.4,places=3)
            with tempfile.TemporaryDirectory() as d:
                self.assertTrue(net.save(Path(d)/'net.pdf').read_bytes().startswith(b'%PDF-'))
        with self.assertRaises(ValueError):self.insertion.box_net(paper='unknown')
        with self.assertRaises(ValueError):self.insertion.box_net(format='gif')

    def test_native_sage_scene_and_inline_dispatch(self):
        from sage.plot.plot3d.base import Graphics3d
        from sage.structure.sage_object import SageObject
        from unittest.mock import Mock,patch
        model=self.insertion.plot3D()
        self.assertIsInstance(model,SageObject)
        self.assertIsInstance(self.insertion.box_net(),SageObject)
        native=model.sage()
        self.assertIsInstance(native,Graphics3d)
        # Both viewers are built from the same source coordinates.
        original=model.data
        self.assertEqual(model._geometry()['which'],'U')
        with tempfile.TemporaryDirectory() as d:
            native.save(str(Path(d)/'scene.html'),online=True)
            self.assertIn('three', (Path(d)/'scene.html').read_text().lower())
        renderer=Mock();manager=object()
        with patch.object(model,'sage',return_value=renderer):
            model._rich_repr_(manager)
        renderer._rich_repr_.assert_called_once_with(manager,viewer='threejs',frame=False,aspect_ratio=[1,1,1])
        self.assertEqual(model.data,original)


if __name__=='__main__':unittest.main()
