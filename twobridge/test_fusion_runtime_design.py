import copy
import json
import hashlib
from unittest.mock import patch
import tempfile
from pathlib import Path
import unittest
from fusion_certification import runtime_design,prepare,construct,CATALOG


class RuntimeDesignTests(unittest.TestCase):
    def test_single_component_lowering(self):
        design={'designs':{'U':{'diagram':{'instructions':[
            ['cup',2,0],['crossing',2,-1],['block_loop',1,2],['cap',2]]}}}}
        saved=copy.deepcopy(design)
        result=runtime_design(design)
        self.assertEqual(result['designs']['U']['diagram']['instructions'][0],['cup',2])
        self.assertEqual(result['designs']['U']['diagram']['instructions'][1:],
                         design['designs']['U']['diagram']['instructions'][1:])
        self.assertEqual(design,saved)
        self.assertEqual(runtime_design(result),result)

    def test_catalog_six_three_is_lowered_after_original_digest_check(self):
        source=(CATALOG/'6_3.json').read_bytes()
        with tempfile.TemporaryDirectory() as directory:
            result=prepare('6_3',{'presentation':[13,5]},Path(directory))
            self.assertTrue(all(len(event)==2 for data in result['designs'].values()
                                for event in data['diagram']['instructions'] if event[0]=='cup'))
            origin=json.loads((Path(directory)/'presentation.json').read_text())['origin']
            self.assertEqual(origin['sha256'],__import__('hashlib').sha256(source).hexdigest())
            self.assertIn('runtime_lowering',origin)
        self.assertEqual((CATALOG/'6_3.json').read_bytes(),source)

    def test_corrected_run_does_not_overwrite_old_inputs_or_reuse_worker_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory)
            original=(CATALOG/'6_3.json').read_bytes()
            (root/'design.json').write_bytes(original)
            attempts=[]
            def worker(command,**kwargs):
                run=Path(command[command.index('--out')+1]);attempts.append(run)
                self.assertEqual(run.parent,root.resolve()/'runs')
                data=json.loads((run/'design.json').read_text())
                self.assertTrue(all(len(e)==2 for d in data['designs'].values()
                                    for e in d['diagram']['instructions'] if e[0]=='cup'))
                result=run/'results';result.mkdir(exist_ok=True)
                for side in ('U','V'):
                    raw=json.dumps([['1' if i==j else '0' for j in range(7)] for i in range(7)]).encode()
                    path=result/(side+'_matrix.json');path.write_bytes(raw)
                    path.with_name(path.name+'.receipt.json').write_text(json.dumps(
                        {'sha256':hashlib.sha256(raw).hexdigest(),'identity':'test-result'}))
            with patch('fusion_certification.subprocess.run',side_effect=worker):
                for workers in (1,1,2):
                    value=construct('6_3',root,{'presentation':[13,5]},workers=workers)
                    self.assertEqual(len(value['U']),7)
            self.assertEqual(attempts[0],attempts[1])
            self.assertNotEqual(attempts[0],attempts[2])
            self.assertEqual((root/'design.json').read_bytes(),original)

    def test_other_component_rejected(self):
        with self.assertRaisesRegex(ValueError,'single cup component'):
            runtime_design({'designs':{'U':{'diagram':{'instructions':[['cup',2,1]]}}}})


if __name__=='__main__':unittest.main()
