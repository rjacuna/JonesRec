"""Single serialized controller for remaining local gates and exact readbacks."""
import subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
for c in [38,40,42,30]:
 gate=ROOT/f'out/qholo/skein_811_second_local{c:02}_lean_receipt.json'
 script='skein_811_second_local_split_gate.py' if c==30 else 'skein_811_second_local_kernel_gate.py'
 if not gate.exists():
  with open(f'/tmp/skein_811_second_local{c:02}'+('_split' if c==30 else '')+'_kernel.log','w') as log:
   subprocess.run([sys.executable,str(ROOT/'aj/bench'/script),str(c)],cwd=ROOT,stdout=log,stderr=subprocess.STDOUT,check=True)
 reader=ROOT/f'out/holonomic_source/parallel_811/skein_811_second_local{c:02}_independent_readback.json'
 if not reader.exists():
  with open(f'/tmp/skein_811_second_local{c:02}_independent_readback.log','w') as log:
   subprocess.run([sys.executable,str(ROOT/'aj/bench/skein_811_second_local_readback.py'),str(c)],cwd=ROOT,stdout=log,stderr=subprocess.STDOUT,check=True)
 print('DONE',c,flush=True)
