"""Rendering retains the runtime's exact cut and crossing conventions."""
import json
from pathlib import Path
import unittest
from jonesrec.morse_diagram import MorseSplit


class MorseDiagramTests(unittest.TestCase):
    def test_production_halves_reassemble_exactly(self):
        design=json.loads((Path(__file__).resolve().parents[2]/'twobridge/data/symbolic_fusion/5_2.json').read_text())
        for side in ('U','V'):
            original=design['designs'][side]
            split=MorseSplit(dict(original,side=side),title=side,power=2)
            self.assertEqual(split.left+[split.instructions[split.cut]]+split.right[::-1],
                             original['diagram']['instructions'])
            self.assertEqual(split._boundaries[split.cut],split._boundaries[split.cut+1])
            self.assertEqual(len(split._boundaries[split.cut]),8)
            self.assertEqual(split.block,(2,4))
            self.assertEqual(original,design['designs'][side])

    def test_plot_has_matching_cut_endpoints_and_underpass_gap(self):
        import matplotlib.pyplot as plt
        split=MorseSplit({'side':'V','diagram':{'instructions':[
            ['cup',1],['crossing',2,1],['block_loop',1,2],['cap',1]]}},title='test',power=2)
        fig=split.plot()
        self.assertEqual(len(fig.axes),3)
        # At a positive crossing the strand initially on the left passes over.
        # The two partial underpass segments leave an actual gap around y=1.5.
        segments=[line for line in fig.axes[0].lines if line.get_color()=='#009e73']
        self.assertTrue(any(list(line.get_ydata())==[1,2] for line in segments))
        self.assertTrue(any(list(line.get_ydata())==[1,1.37] for line in segments))
        self.assertEqual([t.get_text() for t in fig.axes[2].texts[:4]],['C0','C1','C2','C3'])
        left_labels=[t.get_text() for t in fig.axes[1].texts]
        self.assertEqual(left_labels[:6],[r'$\gamma_{1}$',r'$\gamma_{2}$','C0','C1','C2','C3'])
        self.assertFalse(any(t.get_text().startswith(r'$\gamma_') for t in fig.axes[2].texts))
        # The y action is inside the lower half, below its sole cut.
        cut_line=[l for l in fig.axes[1].lines if l.get_linestyle()=='--']
        self.assertEqual(len(cut_line),1)
        cut_height=cut_line[0].get_ydata()[0]
        self.assertTrue(all(t.get_position()[1]<cut_height for t in fig.axes[1].texts if t.get_text().startswith(r'$\gamma_')))
        plt.close(fig)

    def test_linewidth_control_on_split(self):
        split=MorseSplit({'side':'V','diagram':{'instructions':[
            ['cup',1],['crossing',2,1],['block_loop',1,2],['cap',1]]}},title='test',power=1)
        fig=split.plot(figsize=(6,4),linewidth=2.5,reference_width=2)
        self.assertEqual(list(fig.get_size_inches()),[6,4])
        colored=[line for line in fig.axes[0].lines if line.get_color()=='#009e73']
        fixed=[line for line in fig.axes[0].lines if line.get_color()=='#223b5b']
        self.assertTrue(colored and fixed)
        self.assertTrue(all(line.get_linewidth()==2.5 for line in colored))
        self.assertTrue(all(line.get_linewidth()==5 for line in fixed))
        with self.assertRaises(ValueError):split.plot(reference_width=0)

    def test_invalid_word_rejected(self):
        for instructions in ([['block_loop',0,2],['cap',0]],
                             [['block_loop',0,3]],
                             [['crossing',1,0],['block_loop',0,2]]):
            with self.assertRaises(ValueError):
                MorseSplit({'side':'U','diagram':{'instructions':instructions}},title='invalid')


if __name__=='__main__':unittest.main()
