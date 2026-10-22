"""Run via sage -python. Check live producer exports with the Lean kernel."""
from copy import deepcopy
import hashlib
import json
import os
import signal
import sys
from pathlib import Path
import subprocess
import time
import export_affine as ex

g=ex.g
ROOT=ex.ROOT
OUT=ROOT/'lean/.lake/affine-export-tests'
OUT.mkdir(parents=True,exist_ok=True)
checks=[]


def check(name,data,expected):
    path=OUT/(name+'.lean')
    path.write_text(ex.lean_source(data,name))
    (OUT/(name+'.json')).write_text(json.dumps(data,sort_keys=True))
    start=time.monotonic()
    process=subprocess.Popen(['lake','env','lean','-j','1','-DmaxSynthPendingDepth=3','-M','12288',str(path)],cwd=ROOT/'lean',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,start_new_session=True)
    try: text,_=process.communicate(timeout=180)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid,signal.SIGKILL)
        text,_=process.communicate()
        (OUT/(name+'.log')).write_text(text+'\nTIMEOUT\n')
        raise AssertionError(name+': exceeded 180-second verification limit')
    code=process.returncode
    (OUT/(name+'.log')).write_text(text)
    ok=code==0 and 'sorryAx' not in text
    if ok!=expected: raise AssertionError(f'{name}: expected {expected}, got {ok}\n{text[:5000]}')
    checks.append({'name':name,'accepted':ok,'seconds':round(time.monotonic()-start,3)})

r=g.Rat();r.fact(g.L(1,0,2)).fact(g.L(1,0,0),-1)
base=ex.export_counter(r)
check('affineCounter',base,True)
r=g.Rat();r.parity=g.L(0,0,-3);r.fact(3).fact(1,-2)
check('constantCounter',ex.export_counter(r),True)
r=g.Rat();r.fact(g.L(0,2,1)).fact(g.L(0,2,0),-1);r.fact(2).fact(2,-1)
check('mixedCounter',ex.export_counter(r),True)
zero=ex.export_recouple([[0,0,0]]*6)
check('zeroRacah',zero,True)
constant=ex.export_recouple([[0,0,1],[0,0,1],[0,0,0],[0,0,1],[0,0,1],[0,0,0]])
check('constantRacah',constant,True)
affine=ex.export_recouple([[2,0,0],[2,0,0],[0,0,0],[2,0,0],[2,0,0],[0,0,0]])
check('affineRacah',affine,True)
if '--extended' in sys.argv:
    check('affineTwoTerm',ex.export_recouple([[2,0,0],[2,0,0],[0,0,2],[2,0,0],[2,0,0],[0,0,2]]),True)

bad=deepcopy(base);bad['certificate']['reported']['numerator'][0][1][0]+=1
check('badCoefficient',bad,False)
bad=deepcopy(base);bad['certificate']['reported']['denominator']=[]
check('zeroDenominator',bad,False)
bad=deepcopy(base);bad['parity'][2]=1
check('wrongMetadata',bad,False)
bad=deepcopy(affine);bad['programs'][0]['parity'][2]+=1
check('wrongRacahProgram',bad,False)
bad=deepcopy(affine);bad['count']+=1
check('missingSummand',bad,False)
bad=deepcopy(base);bad['certificate']['children'].pop()
try: ex.lean_source(bad)
except ValueError: checks.append({'name':'missingChild','accepted':False})
else: raise AssertionError('missing child accepted')
for name,r in [('unbalanced',g.Rat().fact(g.aa)),('negative',None),('oddParity',g.Rat())]:
    try:
        if name=='negative': g.Rat().fact(-1)
        else:
            if name=='oddParity': r.parity=g.aa
            ex.export_counter(r)
    except ValueError: checks.append({'name':name,'accepted':False})
    else: raise AssertionError(name+' accepted')

sources=[Path(__file__),Path(ex.__file__),ROOT/'twobridge/symbolic_fusion_runtime/generic.py']
sources+=list((ROOT/'lean/JonesRec/SkeinUV').glob('*[Ee]xport*.lean'))
sources += [ROOT/'lean/JonesRec/SkeinUV'/name for name in ['RationalReplay.lean','RationalExpression.lean','SparseLaurent.lean','AffineExpression.lean','AffineCertificate.lean']]
report={'status':'passed','checks':checks,'source_hashes':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'scope':'Exact scalar Counter and full Racah exports checked by Lean kernel. Does not certify whole Python serial execution or final matrix export.'}
(ROOT/'lean/validation/skeinuv-affine-export-2026-10-20.json').write_text(json.dumps(report,indent=2)+'\n')
print('AFFINE_EXPORT_PASS',len(checks),'checks')
