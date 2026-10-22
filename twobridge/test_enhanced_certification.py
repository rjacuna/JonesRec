import gzip,json,tempfile,unittest
from unittest.mock import patch
import enhanced_certification
from pathlib import Path
from enhanced_certification import export,require_u,score,as_y
from skein_store import Store
from quantum_longitude import K,t,x,Y

class EnhancedCertificationTests(unittest.TestCase):
    def test_production_compiler_uses_shared_connectivity_preparation(self):
        import u_laurent_engine as U
        from le_geometry import as_curve,peripheral
        curves=[as_curve(peripheral(3,1,0)[0])]
        with patch.object(U,'prepare_connectivity',wraps=U.prepare_connectivity) as prepare:
            spec,_=U.compile_diagram(curves,r3=200,beam=50)
        self.assertEqual(prepare.call_count,1)
        self.assertEqual(prepare.call_args.kwargs,{'r3':200,'beam':50})
        raw=prepare.call_args.args[0]
        self.assertEqual(raw['factor'],[[0,0,0,0,1]])
        self.assertGreaterEqual(raw['original_crossings'],len(spec['order']))

    def test_cli_replay_is_opt_in(self):
        with patch.object(enhanced_certification,'run') as run:
            enhanced_certification.main(['--knot','5_2','--directory','unused'])
            run.assert_called_once_with('5_2','unused','A',replay=False,backend='fusion',workers=2)
        with patch.object(enhanced_certification,'run') as run:
            enhanced_certification.main(['--knot','5_2','--directory','unused','--replay'])
            run.assert_called_once_with('5_2','unused','A',replay=True,backend='fusion',workers=2)

    def test_u_gate_requires_durable_matching_export_without_hhat(self):
        with tempfile.TemporaryDirectory() as d:
            store=Store(Path(d)/'store.sqlite');u={'matrix':[['1']]}
            with self.assertRaises(ValueError):require_u(store,'task',d)
            store.put('task','matrix','U',u)
            with self.assertRaises(ValueError):require_u(store,'task',d)
            export(Path(d)/'U.json.gz',u);require_u(store,'task',d)
            self.assertEqual(store.slots('task','H_certificate'),[])
    def test_immutable_export_is_idempotent_and_rejects_conflicts(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'a.json.gz';export(p,{'n':1});before=p.read_bytes();export(p,{'n':1})
            self.assertEqual(p.read_bytes(),before)
            with self.assertRaises(ValueError):export(p,{'n':2})
            self.assertEqual(json.loads(gzip.decompress(p.read_bytes())),{'n':1})
    def test_laurent_conversion_retains_negative_exponents_and_cancellation(self):
        data={(-3,2,1,2):7,(-3,3,0,2):-7,(2,-2,0,1):3,(-1,0,0,0):-2}
        self.assertEqual(as_y(data),3*K(t)**2/K(x)**2*Y.gen()-2/K(t))
    def test_complete_probe_beats_unfinished_prefix(self):
        self.assertLess(score({'complete':True,'updates':9999,'peak':99}),
                        score({'complete':False,'layer':1000,'peak':1}))

if __name__=='__main__':unittest.main()
