"""Punctures and their labels reserve actual empty squares in the grid."""
import unittest
from jonesrec.visualization.planar._punctured_layout import reserve_puncture_squares,rectangle_clearance


class PunctureClearanceTests(unittest.TestCase):
    def test_narrow_face_opens_only_as_far_as_required(self):
        points=[[0,0],[10,0],[10,10],[0,10]]
        dots=[{'id':1,'point':[5,5]}]
        opened,marks=reserve_puncture_squares(points,dots)
        square=marks[0]['keepout']
        self.assertEqual(max(p[0] for p in opened)-min(p[0] for p in opened),48)
        self.assertEqual(max(p[1] for p in opened)-min(p[1] for p in opened),48)
        for a,b in zip(opened,opened[1:]+opened[:1]):
            self.assertEqual(rectangle_clearance(a,b,square),4)
        self.assertEqual(marks[0]['label'],'0')
        self.assertEqual(points,[[0,0],[10,0],[10,10],[0,10]])

    def test_two_punctures_in_one_face_get_disjoint_obstacles(self):
        points=[[0,0],[10,0],[10,10],[0,10]]
        dots=[{'id':1,'point':[4,5]},{'id':2,'point':[6,5]}]
        opened,marks=reserve_puncture_squares(points,dots)
        self.assertLess(marks[0]['keepout'][2],marks[1]['keepout'][0])
        self.assertEqual([d['label'] for d in marks],['0','0′'])
        for d in marks:
            for a,b in zip(opened,opened[1:]+opened[:1]):
                self.assertGreater(rectangle_clearance(a,b,d['keepout']),0)

    def test_unpunctured_grid_is_unchanged(self):
        points=[[0,0],[10,0],[10,10],[0,10]]
        self.assertEqual(reserve_puncture_squares(points,[]),(points,[]))

    def test_longitude_preserves_graph_and_checks_label_ink(self):
        from jonesrec import Knot
        diagram=Knot.two_bridge(5,1).longitude(0).diagram(enhanced=False)
        original=diagram.spec
        layout=diagram.layout()
        self.assertEqual(diagram.spec,original)
        self.assertEqual(len(layout['crossings']),len(original['order']))
        for dot in layout['punctures']:
            for a,b in layout['arrows']:
                self.assertGreater(rectangle_clearance(layout['points'][a],layout['points'][b],dot['keepout']),0)
        figure=diagram.plot(figsize=(5,5),dpi=200,linewidth=.8,min_clearance=2)
        report=figure.jonesrec_rendering
        self.assertTrue(report['passed'])
        self.assertEqual({d['label'] for d in report['punctures']},{'0','0′'})
        self.assertTrue(all(d['label_inside'] and d['strand_clearance_px']>2 for d in report['punctures']))
        figure.clear()


if __name__=='__main__':unittest.main()
