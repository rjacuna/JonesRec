"""Kernel checks and adversarial controls for pointwise factor certificates."""
from pathlib import Path
import subprocess
import tempfile
from factor_machine import *

ROOT = Path(__file__).resolve().parents[1]
B={(1,0,0):1,(0,0,1):-1}
T={(1,0,0):1,(0,0,0):-2}
L={(1,0,0):1,(0,0,0):-3}
mid=multiply(T,B); P=multiply(L,mid)
def oracle(op):
    if op == P: yield L,mid
    elif op == mid: yield T,B
chain=lean_pointwise_chain(reduce_pointwise(P, lambda n:{n:1}, oracle))
S=multiply({(0,1,0):1,(0,0,3):-1},T)
singular=lean_pointwise_chain(reduce_pointwise(multiply(S,B),lambda n:{n:1},
                            lambda op: [(S,B)] if order(op)>1 else []),'Singular')
a=classify_factor(multiply(T,B),B,T,lambda n:{n:1}); a['B']=T
rejection=lean_rejection(a)
repairT={(1,1,0):1,(1,0,0):-1}
repair=lean_pointwise_chain(reduce_pointwise(repairT,lambda n:{0:1} if n==1 else {},
                          lambda _: [(repairT,{(0,0,0):1})]),'Repair')
# Alter only the declared sample; the independently checked nonzero proof must fail.
bad_rejection=rejection.replace('then ((1 : RatFunc ℚ) * (q ^ 1))',
                                 'then ((2 : RatFunc ℚ) * (q ^ 0))',1)
assert bad_rejection != rejection
with tempfile.TemporaryDirectory(prefix='jr-factor-test-') as tmp:
    for name,source,expected in [('chain',chain,True),('singular',singular,True),
                                 ('rejection',rejection,True),('repair',repair,True),('bad_rejection',bad_rejection,False)]:
        path=Path(tmp)/(name+'.lean');path.write_text(source)
        proc=subprocess.run(['lake','env','lean',str(path)],cwd=ROOT/'lean',
                            capture_output=True,text=True,timeout=180)
        log=proc.stdout+proc.stderr
        passed=proc.returncode==0 and 'sorryAx' not in log
        if passed != expected: raise AssertionError(name+'\n'+log)
        print(name+': '+('kernel accepted' if passed else 'kernel rejected'),flush=True)
