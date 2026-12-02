"""Notebook dispatch and durable identity for relative enhancement."""
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch
from jonesrec import Diagram


class TangleAPITests(unittest.TestCase):
    def test_cache_and_production_enhanced_input(self):
        spec = {'edges': [], 'order': [], 'loops': [[1,1]],
                'factor': [[0,0,0,0,1]], 'loop_roles': ['basis:0']}
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp)/'test.sqlite'
            result = {'spec': spec, 'enhancement': {'source_spec': spec, 'relative_tangle': {
                'schema': 'relative-tangle-v3', 'all_crossings': True, 'max_states': 17,
                'max_extra_crossings': 2, 'pickup': True}}}
            with patch('jonesrec._backend.call', return_value=result) as call:
                d = Diagram(spec, database=db)
                d._enhancement = {'production_plan': {}}
                out = d.enhance(method='tangle', max_states=17)
                self.assertIs(out.enhance(method='tangle', max_states=17), out)
                again = Diagram(spec, database=db).enhance(method='tangle', max_states=17)
                self.assertEqual(again.spec, spec)
                call.assert_called_once_with('enhance_tangle',
                    {'spec': spec, 'movable': None, 'max_states': 17, 'max_extra_crossings': 2, 'pickup': True},
                    timeout=None, verbose=False)
                d.enhance(method='tangle', movable=[], max_states=17)
                self.assertEqual(call.call_count, 2)

    def test_default_search_budget(self):
        spec = {'edges': [], 'order': [], 'loops': [], 'factor': [[0,0,0,0,1]]}
        with tempfile.TemporaryDirectory() as tmp:
            with patch('jonesrec._backend.call', return_value={'spec': spec, 'enhancement': {}}) as call:
                Diagram(spec, database=Path(tmp)/'test.sqlite').enhance(method='tangle')
                self.assertEqual(call.call_args.args[1]['max_states'], 3113)

    def test_cut_preserving_dispatch(self):
        from jonesrec import Tangle
        word=[['block_loop',0,2]]
        with tempfile.TemporaryDirectory() as tmp:
            with patch('jonesrec._backend.call',return_value={'instructions':word,'framing_shift':0}) as call:
                obj=Tangle.from_morse(word,database=Path(tmp)/'test.sqlite')
                self.assertEqual(obj.simplify(preserve_cut=True).instructions,word)
                self.assertTrue(call.call_args.args[1]['preserve_cut'])
                with self.assertRaises(ValueError):
                    Tangle.from_morse(word,stop=0).simplify(preserve_cut=True)

    def test_open_tangle_dispatch(self):
        from jonesrec import Tangle
        word=[['cup',1],['crossing',2,1],['cap',1]]
        result={'instructions':[['cup',0],['cap',0]],'framing_shift':-1}
        with tempfile.TemporaryDirectory() as tmp:
            with patch('jonesrec._backend.call',return_value=result) as call:
                t=Tangle.from_morse(word,database=Path(tmp)/'test.sqlite')
                simplified=t.simplify()
                self.assertEqual(simplified.instructions,result['instructions'])
                self.assertEqual(t.instructions,word)
                self.assertEqual(call.call_args.args[0],'simplify_morse_tangle')
                self.assertEqual(call.call_args.args[1]['max_states'],3113)

    def test_options_are_explicit(self):
        d = Diagram({'edges': [], 'order': [], 'loops': [], 'factor': [[0,0,0,0,1]]})
        with self.assertRaises(ValueError): d.enhance(method='not-a-method')
        with self.assertRaises(ValueError): d.enhance(movable=[])
        for n in (0, -1, True):
            with self.assertRaises(ValueError): d.enhance(method='tangle', max_states=n)


if __name__ == '__main__': unittest.main()
