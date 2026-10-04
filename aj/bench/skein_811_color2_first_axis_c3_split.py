"""Split unchanged C3 arithmetic after guard stop; no cap increase or resampling."""
from pathlib import Path
import json,re,hashlib
R=Path(__file__).resolve().parents[2];D=R/'lean/JonesRec/Skein/K811Color2FirstAxisPacked'
p=D/'FULLINCIDENT_N_1_C3.lean';s=p.read_text();old='JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3';ns=old+'Split';out=D/'FULLINCIDENT_N_1_C3Split';out.mkdir(exist_ok=True)
head=s[:s.index('theorem cross_zero')].replace(old,ns)
items=s[s.index('theorem cross_zero'):s.index('theorem cleared_sum_zero')]
checks=re.findall(r'^  · exact (check_sound .+)$',items,re.M);assert len(checks)==19
rows=[]
def save(n,t):
 q=out/(n+'.lean')
 if q.exists():assert q.read_text()==t,'Split source drift'
 else:q.write_text(t)
 rows.append(dict(module='JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.'+n,path=str(q.relative_to(R)),sha256=hashlib.sha256(t.encode()).hexdigest()))
save('Data',head+'end '+ns+'\n')
for i,c in enumerate(checks):
 proof=('  change eval xs (crossTerm p7 p17 originalCommon p7)=0\n  simp [crossTerm,p7,eval]' if i in [6,7,8,9,10,11,12,13,15] else '  exact '+c)
 t=f'''import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Data
namespace {ns}
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000
theorem cross{i:02d} {{K : Type*}} [CommRing K] (xs : Fin 4 → K) :
    eval xs (crossTerm (originalNumeratorCircuits {i})
      (originalDenominatorCircuits {i}) originalCommon (originalClearedCircuits {i}))=0 := by
{proof}
#print axioms cross{i:02d}
end {ns}
'''
 save(f'Cross{i:02d}',t)
sumtext=s[s.index('theorem cleared_sum_zero'):s.index('theorem original_rational_algebra')]
save('Sum',f'import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Data\nnamespace {ns}\nopen Recon.PolynomialCircuit Recon.ClearedRationalIdentity\nset_option maxRecDepth 100000\nset_option maxHeartbeats 2000000\nset_option exponentiation.threshold 100000000\n'+sumtext+'#print axioms cleared_sum_zero\nend '+ns+'\n')
imports='\n'.join('import '+r['module']for r in rows if not r['module'].endswith('.Data'))
assembly=s[s.index('theorem original_rational_algebra'):s.index('#print axioms cross_zero')]
t=imports+f'\nnamespace {ns}\nopen Recon.PolynomialCircuit Recon.ClearedRationalIdentity\n'+'''theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 4 → K) :
    ∀ i, eval xs (crossTerm (originalNumeratorCircuits i)
      (originalDenominatorCircuits i) originalCommon (originalClearedCircuits i))=0 := by
  intro i
  fin_cases i
'''+''.join(f'  · exact cross{i:02d} xs\n'for i in range(19))+assembly+'#print axioms cross_zero\n#print axioms original_rational_algebra\nend '+ns+'\n'
save('Assembly',t)
(out/'manifest.json').write_text(json.dumps(dict(schema='811.color2.first.axis.c3.split.v1',original_source=dict(path=str(p.relative_to(R)),sha256=hashlib.sha256(p.read_bytes()).hexdigest()),original_oom_log='/tmp/K811Color2FirstAxisPacked_N1_C3.log',original_guard_status='out/memory_guard.jsonl.0fd2d8dc-0921-4f21-829e-ea65d3e37bf0.status.json',modules=rows,kernel_passed=False,ann_all_proved=False),indent=2)+'\n')
print(json.dumps(dict(modules=len(rows),path=str(out))))
