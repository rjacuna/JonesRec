"""The plotted word must preserve every crossing and close every component."""
from copy import deepcopy
import unittest
from jonesrec.morse_comparison import MorseDiagram


class Drawing:
    title='test'

    def __init__(self, crossings):
        self.spec={'order':[row[3] for row in crossings], 'loops':[],
                   'factor':[[0,0,0,0,1]]}
        self.data={'points':[[-2,-2],[2,2],[-2,2],[2,-2]],
                   'arrows':[[0,1],[1,2],[2,3],[3,0]],
                   'arrow_roles':['U']*4,'crossings':crossings}

    def layout(self):
        return deepcopy(self.data)


class MorseComparisonTests(unittest.TestCase):
    def test_exact_crossing_and_sign(self):
        a=MorseDiagram(Drawing([[2,0,False,7]]))
        b=MorseDiagram(Drawing([[0,2,False,7]]))
        ca=[e for e in a.events if e['kind']=='crossing']
        cb=[e for e in b.events if e['kind']=='crossing']
        self.assertEqual(len(ca),1)
        self.assertEqual(ca[0]['crossing'],7)
        self.assertEqual(ca[0]['sign'],-cb[0]['sign'])
        self.assertEqual(a.counts['cup'],a.counts['cap'])
        self.assertEqual(a.events[0]['before'],[])
        self.assertEqual(a.events[-1]['after'],[])
        self.assertEqual(a.compare(a).matched,len(a.events))
        self.assertLess(a.compare(b).matched,len(a.events))

    def test_missing_crossing_is_rejected(self):
        with self.assertRaisesRegex(ValueError,'crossings do not match'):
            MorseDiagram(Drawing([]))

    def test_free_basis_component_and_source_preservation(self):
        d=Drawing([[2,0,False,7]])
        d.spec['loops']=[[1,1]]
        d.spec['loop_roles']=['basis:0']
        source=deepcopy(d.spec)
        m=MorseDiagram(d)
        self.assertTrue(any(e.get('role')=='basis:0' and e['kind']=='cup' for e in m.events))
        self.assertEqual(d.spec,source)
        self.assertEqual(m.export()['marked_spec'],source)
        self.assertEqual(m.counts['crossing'],1)

    def test_virtual_crossing_is_rejected(self):
        with self.assertRaisesRegex(ValueError,'Virtual'):
            MorseDiagram(Drawing([[2,0,True,7]]))

    def test_puncture_is_drawn_without_becoming_an_instruction(self):
        d=Drawing([[2,0,False,7]])
        old=d.layout
        d.layout=lambda:dict(old(),punctures=[{'id':1,'point':[-1,-1.5]}])
        m=MorseDiagram(d)
        dots=[e for e in m.events if e['kind']=='puncture']
        self.assertEqual(len(dots),1)
        self.assertEqual(dots[0]['before'],dots[0]['after'])
        self.assertTrue(all(e[0]!='puncture' for e in m.instructions))
        fig=m.compare(m).plot()
        self.assertEqual([t.get_text() for t in fig.axes[0].texts].count('P1'),1)
        import matplotlib.pyplot as plt
        plt.close(fig)


if __name__=='__main__':
    unittest.main()
