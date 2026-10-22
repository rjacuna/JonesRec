"""Recover the last global layer when only one newer shard was published."""
import tempfile,unittest,json,shutil
from pathlib import Path
from resident import Resident

class ResidentTests(unittest.TestCase):
 def test_partial_reduce_cannot_publish_released_inputs(self):
  with tempfile.TemporaryDirectory() as tmp:
   r=Resident(tmp,{},2,reserve=1)
   try:
    r.contract('U-left',[['cup',1]],False,{})
    expected=r.all(op='digest',key='U-left');directory=r.directory()
    r.all(op='map',key='U-left',directory=str(directory),kind='event',event=['cup',1],reverse=False)
    r.all(op='release_input',key='U-left');r.released.add('U-left')
    r.connections[0].send({'op':'reduce','key':'U-left','directory':str(directory),'kind':'event'})
    self.assertTrue(r.connections[0].recv()['ok'])
    with self.assertRaisesRegex(ValueError,'incomplete reduced'):r.checkpoint('U-left',False)
   finally:r.close()
   resumed=Resident(tmp,{},2,reserve=1)
   try:
    resumed.restore('U-left');self.assertEqual(resumed.all(op='digest',key='U-left'),expected)
   finally:resumed.close()
 def test_planned_stop_saves_retained_frontier_without_rewriting_it(self):
  import checkpoints as C
  with tempfile.TemporaryDirectory() as tmp:
   r=Resident(tmp,{},2,reserve=1)
   try:
    r.contract('U-left',[['cup',1]],False,{})
    directory=r.directory()
    r.all(op='map',key='U-left',directory=str(directory),kind='event',event=['cup',1],reverse=False)
    r.all(op='reduce',key='U-left',directory=str(directory),kind='event');shutil.rmtree(directory)
    r.phases['U-left']['index']=2
    C.STOP=True
    with self.assertRaises(SystemExit):r.all(op='map',key='U-left',directory='unused',kind='event',event=['cup',1],reverse=False)
    manifest=Path(tmp)/'U-left.manifest.json';self.assertEqual(json.loads(manifest.read_text())['index'],2)
    before=manifest.stat().st_mtime_ns;r.checkpoint('U-left',False)
    self.assertEqual(manifest.stat().st_mtime_ns,before)
   finally:C.STOP=False;r.close()
 def test_worker_count_change_rejected(self):
  with tempfile.TemporaryDirectory() as tmp:
   r=Resident(tmp,{},2,reserve=1);r.close()
   with self.assertRaisesRegex(ValueError,'worker count/source changed'):Resident(tmp,{},1,reserve=1)
 def test_direct_chunk_import_matches_serial_next_event(self):
  import checkpoints as C
  import generic as G
  with tempfile.TemporaryDirectory() as tmp:
   root=Path(tmp);source=C.Store(root/'source',{})
   colors,states=G.serial_step((G.aa,G.aa),{(G.bb+G.bb,):G.F(1)},['cup',1],False)
   source.save('U-left',{'colors':[list(c) for c in colors],'states':states,'index':1,'complete':False});source.close()
   r=Resident(root/'resident',{},2,reserve=1)
   try:
    self.assertEqual(sum(x['states'] for x in r.import_external('U-left',root/'source')),len(states))
    r.contract('U-left',[['cup',1],['cup',1]],False,{})
    expected_colors,expected=G.serial_step(colors,states,['cup',1],False)
    for rank in range(2):
     store=C.Store(root/'resident'/'actors'/str(rank)/'checkpoints',{},lock=False)
     try:actual=store.load('U-left@2')['states']
     finally:store.close()
     from resident import owner
     self.assertEqual(actual,{s:c for s,c in expected.items() if owner(s,2)==rank})
   finally:r.close()
 def test_partial_next_layer_keeps_previous_global_checkpoint_resumable(self):
  with tempfile.TemporaryDirectory() as tmp:
   root=Path(tmp);r=Resident(root,{},2,reserve=1)
   try:
    r.contract('U-left',[['cup',1]],False,{})
    original=r.all(op='digest',key='U-left')
    directory=r.directory();r.all(op='map',key='U-left',directory=str(directory),kind='event',event=['cup',1],reverse=False)
    r.all(op='reduce',key='U-left',directory=str(directory),kind='event');shutil.rmtree(directory)
    # Crash-equivalent: one new immutable head, no global layer publication.
    r.connections[0].send({'op':'checkpoint','key':'U-left','complete':True})
    self.assertTrue(r.connections[0].recv()['ok'])
   finally:r.close()
   restored=Resident(root,{},2,reserve=1)
   try:
    restored.restore('U-left');self.assertEqual(restored.all(op='digest',key='U-left'),original)
    path=root/'U-left.manifest.json';data=json.loads(path.read_text());data['index']=200;path.write_text(json.dumps(data))
    with self.assertRaisesRegex(ValueError,'manifest hash'):restored.restore('U-left')
   finally:restored.close()
 def test_restart_never_reuses_incomplete_shuffle(self):
  with tempfile.TemporaryDirectory() as tmp:
   r=Resident(tmp,{},1,reserve=1)
   try:
    directory=r.directory();(directory/'0-0.bin').write_bytes(b'partial stale data')
   finally:r.close()
   # Reproduce the previous numeric scratch directory as well.
   old=Path(tmp)/'shuffle'/'1';old.mkdir();(old/'0-0.bin').write_bytes(b'old partial data')
   resumed=Resident(tmp,{},1,reserve=1)
   try:
    fresh=resumed.directory()
    self.assertNotEqual(fresh,directory);self.assertNotEqual(fresh,old)
    self.assertEqual(list(fresh.iterdir()),[])
    resumed.contract('U-left',[['cup',1]],False,{})
   finally:resumed.close()
 def test_exclusive_coordinator(self):
  with tempfile.TemporaryDirectory() as tmp:
   r=Resident(tmp,{},1,reserve=1)
   try:
    with self.assertRaisesRegex(RuntimeError,'another coordinator'):Resident(tmp,{},1,reserve=1)
   finally:r.close();r.close()
if __name__=='__main__':unittest.main()
