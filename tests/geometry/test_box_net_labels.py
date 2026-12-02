"""Box-net annotations are optional in every public route and export."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree

from jonesrec import Knot
from jonesrec.visualization.box._box_net import PaperNet
from jonesrec import box_net_gallery


class BoxNetLabelsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.directory=tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.directory.cleanup)
        cls.knot=Knot.two_bridge(3,1,operator_db=Path(cls.directory.name)/'operators.sqlite')
        cls.box=cls.knot.plot_diagrams(basis=1)

    def annotations(self,net):
        return set(net.geometry['faces']) | {s['label'] for s in net.geometry['seams']} | {'Fold back'}

    def assert_annotations(self,net,enabled,texts=None):
        if texts is None:texts={p['text'] for p in net.primitives() if p['kind']=='text'}
        annotations=self.annotations(net)
        self.assertEqual(annotations & set(texts),annotations if enabled else set())
        self.assertIn('Glue matching '+('letters.' if enabled else 'edges.')+
                      ' The dark segments on the end faces close the knot.',texts)

    def test_default_and_opt_in_preserve_all_geometry_and_other_annotations(self):
        for side in ('knot','U','V'):
            plain=PaperNet(self.box.data,which=side)
            labeled=PaperNet(self.box.data,which=side,face_labels=True)
            self.assert_annotations(plain,False)
            self.assert_annotations(labeled,True)
            self.assertEqual(plain.data,labeled.data)
            self.assertEqual(plain.geometry,labeled.geometry)
            self.assertEqual(plain.parallel_layout,labeled.parallel_layout)
            self.assertEqual(plain.page_size,labeled.page_size)
            self.assertEqual([p for p in plain.primitives() if p['kind']!='text'],
                             [p for p in labeled.primitives() if p['kind']!='text'])
            def other_text(net):
                return [p for p in net.primitives() if p['kind']=='text'
                        and p['text'] not in self.annotations(net)
                        and not p['text'].startswith('Glue matching ')]
            self.assertEqual(other_text(plain),other_text(labeled))

    def test_public_methods_and_families_route_the_option(self):
        routes=[self.box.faces,self.box.net,
                lambda **kw:self.box.panel('V',view='net',**kw),
                lambda **kw:self.knot.box_net(basis=1,**kw),
                lambda **kw:self.knot.plot('le',view='net',basis=1,**kw),
                lambda **kw:self.knot.plot_diagram('U',view='faces',basis=1,**kw),
                self.knot.longitude(1).box_net,self.knot.longitude_plus_meridian(1).box_net]
        for route in routes:
            self.assert_annotations(route(),False)
            self.assert_annotations(route(face_labels=True),True)
        for family in (self.box.net_family,self.knot.box_nets):
            for options in ({},{'face_labels':True}):
                nets=list(family(count=2,**options))
                self.assertEqual([(side,power) for side,power,_ in nets],
                                 [('U',0),('U',1),('V',0),('V',1)])
                for _,_,net in nets:self.assert_annotations(net,bool(options))
        # The net flag is not passed into the 3D model's label settings.
        with patch.object(self.box,'interactive',return_value='3d') as interactive:
            self.assertEqual(self.box.panel(view='3d'),'3d')
            interactive.assert_called_once_with('knot')

    def test_svg_raster_and_pdf_use_the_same_annotation_setting(self):
        from matplotlib.axes import Axes
        from reportlab.pdfgen.canvas import Canvas
        for enabled in (False,True):
            net=PaperNet(self.box.data,which='V',face_labels=enabled,dpi=30)
            with tempfile.TemporaryDirectory() as directory:
                directory=Path(directory)
                root=ElementTree.fromstring(net.save(directory/'net.svg').read_text())
                self.assert_annotations(net,enabled,{node.text for node in root.iter() if node.tag.endswith('}text')})
                for fmt,signature in (('png',b'\x89PNG'),('jpeg',b'\xff\xd8')):
                    with patch.object(Axes,'text',autospec=True,side_effect=Axes.text) as draw:
                        raw=net.save(directory/('net.'+fmt)).read_bytes()
                    self.assertTrue(raw.startswith(signature))
                    self.assert_annotations(net,enabled,{call.args[3] for call in draw.call_args_list})
                with patch.object(Canvas,'drawString',autospec=True,side_effect=Canvas.drawString) as left, \
                     patch.object(Canvas,'drawCentredString',autospec=True,side_effect=Canvas.drawCentredString) as center, \
                     patch.object(Canvas,'drawRightString',autospec=True,side_effect=Canvas.drawRightString) as right:
                    raw=net.save(directory/'net.pdf').read_bytes()
                self.assertTrue(raw.startswith(b'%PDF-'))
                texts={call.args[3] for draw in (left,center,right) for call in draw.call_args_list}
                self.assert_annotations(net,enabled,texts)

    def test_gallery_export_and_cli_route_default_and_opt_in(self):
        for options in ({},{'face_labels':True}):
            enabled=bool(options)
            with tempfile.TemporaryDirectory() as directory, \
                 patch.object(self.knot,'box_nets',wraps=self.knot.box_nets) as family:
                box_net_gallery.export_box_nets(self.knot,directory,count=1,previews=False,**options)
                family.assert_called_once_with(count=1,scale=25,face_labels=enabled)
                manifest=json.loads((Path(directory)/'manifest.json').read_text())
                self.assertEqual(manifest['face_labels'],enabled)
                net=PaperNet(self.box.data,which='U')
                root=ElementTree.fromstring((Path(directory)/'U_00_net.svg').read_text())
                self.assert_annotations(net,enabled,{node.text for node in root.iter() if node.tag.endswith('}text')})
            arguments=['3_1','--count','2','--output','nets']+(['--face-labels'] if enabled else [])
            with patch.object(box_net_gallery,'export_box_nets',return_value=Path('nets/index.html')) as export:
                box_net_gallery.main(arguments)
            export.assert_called_once_with('3_1',Path('nets'),count=2,face_labels=enabled)


if __name__=='__main__':unittest.main()
