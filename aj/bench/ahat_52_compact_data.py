"""Emit semantic fixed 5_2 Ahat coefficients/fluxes and kernel algebra.

The finite-sum theorem is in A52Compact.lean; its identification with the
actual plat-defined Jones sequence is a separate obligation. Each weighted
summand is normalized before a shared-denominator polynomial check. This
avoids clearing all denominators in the entire source identity at once.

Replay: sage -python aj/bench/ahat_52_compact_data.py
"""
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
DEST=ROOT/'lean/JonesRec/Ore/Check/Ann'
def write_changed(path,text):
    path=Path(path)
    if not path.exists() or path.read_text()!=text: path.write_text(text)

from sage.all import *
from bench.ahat_52_symbolic import setup
from rational_identity import flatten_terms
s,a,u=setup()
rel,_=s.p.relative(4);D=s.R.gen()**2*lcm([r.denominator() for r in rel])
res=s.search_fixed(a,5,[D,D])
if res is None: raise ArithmeticError('fixed Ahat certificate not found')
flat=flatten_terms([s.L(c) for c in a]+res['flux']);S=flat[0].parent().ring()
def poly(p):
 cs=[]
 for es,c in sorted(p.dict().items()):
  es=tuple(es);bits=[f'({c.numerator()} : K)']+[v if e==1 else f'{v}^{e}' for v,e in zip(['q','Q','V'],es) if e]
  if c.denominator()!=1: bits[0]=f'({bits[0]} / {c.denominator()})'
  cs.append(' * '.join(bits))
 def bal(cs):
  if not cs:return '(0 : K)'
  if len(cs)==1:return cs[0]
  m=len(cs)//2;return '('+bal(cs[:m])+' + '+bal(cs[m:])+')'
 return '('+bal(cs)+')'
def fact(p):
 f=p.factor();return ' * '.join([f'({f.unit()} : K)']+[f'({poly(g)})^{e}' for g,e in f])
code='''import JonesRec.Ore.Check.Ann.TwistKernel
namespace JonesRec.Ore.Check.A52Data
open TwistKernel
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
variable {K : Type*} [Field K]
-- Stored operator: 5_2 Ahat, 262 terms, F(n)=J(n+1), Q=q^n.
'''
for i,f in enumerate(flat):
 name='a'+str(i) if i<5 else 'b'+str(i-5)
 code+=f'def {name} (q Q V : K) : K := ({fact(f.numerator())}) / ({fact(f.denominator())})\n'
code+='''def r4 (q Q V : K) : K := 1
def r3 (q Q V : K) : K := backward q (q^3*Q) V
def r2 (q Q V : K) : K := backward q (q^2*Q) V * r3 q Q V
def r1 (q Q V : K) : K := backward q (q*Q) V * r2 q Q V
def r0 (q Q V : K) : K := backward q Q V * r1 q Q V
def rho (q Q V : K) : K := ratio q (q^4*Q) V
def alpha (q V : K) : K := 1+q-q^2*V+q^4*V^2
def beta (q V : K) : K := -q+q^2*V
'''
hyp='''(hq : q ≠ 0) (hQ : Q ≠ 0) (hV : V ≠ 0)
    (hu : ∀ s : ℕ, 1 ≤ s → s ≤ 4 → 1-q^s*Q ≠ 0)
    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 6 → 1-q^s*Q*V ≠ 0)'''
unfold='a0 a1 a2 a3 a4 b0 b1 r0 r1 r2 r3 r4 backward rho ratio alpha beta'
proof='''  have u1 := hu 1 (by omega) (by omega)
  have u2 := hu 2 (by omega) (by omega)
  have u3 := hu 3 (by omega) (by omega)
  have u4 := hu 4 (by omega) (by omega)
  have v2 := hv 2 (by omega) (by omega)
  have v3 := hv 3 (by omega) (by omega)
  have v4 := hv 4 (by omega) (by omega)
  have v5 := hv 5 (by omega) (by omega)
  have v6 := hv 6 (by omega) (by omega)
  have w2 : q^2*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v2))
  have w3 : q^3*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v3))
  have w4 : q^4*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v4))
  have w5 : q^5*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v5))
  have w6 : q^6*Q*V-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp v6))
'''
from rational_identity import lean_identity

proof += '  simp only [pow_one] at u1\n'
for k in range(2,7):
 proof+=f'  have z{k} : -1+q^{k}*Q*V ≠ 0 := by convert w{k} using 1 <;> ring\n'
 proof+=f'  have vm{k} : 1+ -(q^{k}*Q*V) ≠ 0 := by simpa only [sub_eq_add_neg] using v{k}\n'
for k in range(4):
 qexpr='Q' if k==0 else 'q*Q' if k==1 else f'q^{k}*Q'
 proof+=f'  have ul{k} : 1-q*({qexpr}) ≠ 0 := by convert u{k+1} using 1 <;> ring\n'
 proof+=f'  have vl{k} : 1-q^2*({qexpr})*V ≠ 0 := by convert v{k+2} using 1 <;> ring\n'
for k in range(2,6):
 proof+=f'  have zl{k} : -1+q^{k}*Q*(q*V) ≠ 0 := by convert z{k+1} using 1 <;> ring\n'
rel,rho=s.p.relative(4);bb=res['flux'];sk=s.p.sk[0]
sets=[([s.L(ai)*ri for ai,ri in zip(a,rel)]+[-rho[0]*sk(bb[1])*s.M[1,0],s.L(bb[0])],
       [f'a{i} q Q V*r{i} q Q V' for i in range(5)]+['-(rho q Q V*b1 q Q (q*V)*beta q V)','b0 q Q V']),
      ([rho[0]*sk(bb[0]),rho[0]*sk(bb[1])*s.M[1,1],-s.L(bb[1])],
       ['rho q Q V*b0 q Q (q*V)','rho q Q V*b1 q Q (q*V)*alpha q V','-b1 q Q V'])]
code += """theorem rho_closed (q Q V : K) (hq : q ≠ 0) (hQ : Q ≠ 0) :
    rho q Q V = q*(1-q^6*Q*V)*(q^4*Q-V)/(q^4*Q) := by
  unfold rho ratio
  field_simp
  <;> ring
"""
for ci,(terms,expressions) in enumerate(sets):
 ns='A52Proof'+str(ci);flat_terms=flatten_terms(terms)
 alg=lean_identity(flat_terms,ns)
 alg=alg.replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false')
 write_changed(DEST/(ns+'.lean'),alg)
 code='import JonesRec.Ore.Check.Ann.'+ns+'\n'+code
 # definitions needed in denominator proofs
 import re
 defs=re.findall(r'^def (f\d+) ',alg,re.M)
 for j,ex in enumerate(expressions):
  code+=f'theorem normalize{ci}_{j} (q Q V : K) {hyp} :\n    {ex} = {ns}.n{j} q Q V / {ns}.d{j} q Q V := by\n'+proof
  more=re.findall(r'^def (\w+) ',alg,re.M)
  to_unfold=[name for name in more if name.startswith('nf'+str(j)+'_') or name in ('n'+str(j),'d'+str(j)) or name.startswith('f')]
  code+='  try simp only [rho_closed q Q V hq hQ]\n'
  code+='  simp only ['+', '.join(x for x in unfold.split() if x not in ('rho','ratio'))+', '+', '.join(ns+'.'+x for x in to_unfold)+']\n'
  code+='  try simp only [div_div,div_one, ← mul_div_mul_comm, div_mul_eq_mul_div, ← mul_div_assoc, ← neg_div]\n'
  if ci==0 and j==4: code+='  ring\n'
  else: code+='  apply (div_eq_div_iff ?_ ?_).2\n  all_goals first | (simp_all [mul_ne_zero_iff,sub_eq_add_neg,add_comm]; done) | ring\n'
 # common factors are V and q^s Q V - 1 up to sign; simp normalizes constants
 code+=f'theorem coordinate{ci} (q Q V : K) {hyp} :\n'
 if ci==0:code+='    '+' + '.join(expressions[:5])+' = rho q Q V*b1 q Q (q*V)*beta q V-b0 q Q V := by\n'
 else:code+='    rho q Q V*b0 q Q (q*V)+rho q Q V*b1 q Q (q*V)*alpha q V-b1 q Q V = 0 := by\n'
 code+=proof
 for j in range(len(expressions)):
  code+=f'  have d{j} : {ns}.d{j} q Q V ≠ 0 := by\n'
  code+='    simp ['+ns+'.d'+str(j)+', '+', '.join(ns+'.'+name for name in defs)+',hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]\n'
 code+=f'  have dc : {ns}.common q Q V ≠ 0 := by\n'
 code+='    simp ['+ns+'.common, '+', '.join(ns+'.'+name for name in defs)+',hq,hQ,hV,z2,z3,z4,z5,z6,v2,v3,v4,v5,v6,vm2,vm3,vm4,vm5,vm6,sub_eq_add_neg,add_comm]\n'
 code+=f'  have hz := {ns}.algebra q Q V '+' '.join('d'+str(j) for j in range(len(expressions)))+' dc\n'
 code+='  rw ['+', '.join('← normalize'+str(ci)+'_'+str(j)+' q Q V hq hQ hV hu hv' for j in range(len(expressions)))+'] at hz\n'
 code+='  linear_combination hz\n'
bottom=' (q Q : K) (hq : q ≠ 0) (hQ : Q ≠ 0)\n    (hv : ∀ s : ℕ, 2 ≤ s → s ≤ 5 → 1-q^s*Q ≠ 0) :\n    b0 q Q 1+b1 q Q 1*(1+q^2) = 0 := by\n  have hp : ((((((1 : K) * (1 : K) + (1 : K) * q * (1 : K)) + ((-2 : K) * q * (1 : K)^2 + ((-1 : K) * q^2 * (1 : K)^2 + (2 : K) * q^2 * (1 : K)^3))) + (((-1 : K) * q^2 * Q * (1 : K)^2 + ((-1 : K) * q^3 * (1 : K)^4 + (-1 : K) * q^3 * Q * (1 : K)^2)) + ((2 : K) * q^3 * Q * (1 : K)^3 + ((-1 : K) * q^4 * Q + (1 : K) * q^4 * Q * (1 : K)^3)))) + ((((-2 : K) * q^4 * Q * (1 : K)^4 + ((1 : K) * q^5 * Q * (1 : K) + (1 : K) * q^5 * Q * (1 : K)^5)) + ((1 : K) * q^6 * Q * (1 : K) + ((-2 : K) * q^6 * Q * (1 : K)^2 + (1 : K) * q^6 * Q^2 * (1 : K)))) + (((1 : K) * q^7 * Q * (1 : K)^3 + ((1 : K) * q^7 * Q^2 * (1 : K) + (-2 : K) * q^7 * Q^2 * (1 : K)^2)) + ((-1 : K) * q^8 * Q^2 * (1 : K)^2 + ((2 : K) * q^8 * Q^2 * (1 : K)^3 + (-1 : K) * q^9 * Q^2 * (1 : K)^4)))))) = ((-1 : K) * ((((-1 : K) + (1 : K) * q)))^1 * ((((1 : K) + (1 : K) * q^2)))^1 * ((((-1 : K) + (1 : K) * q^2 * Q)))^1 * ((((-1 : K) + (1 : K) * q^4 * Q)))^1) := by ring\n  have z2 := hv 2 (by omega) (by omega)\n  have z3 := hv 3 (by omega) (by omega)\n  have z4 := hv 4 (by omega) (by omega)\n  have z5 := hv 5 (by omega) (by omega)\n  have d2 : -1+q^2*Q ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using (neg_ne_zero.mpr z2)\n  have d3 : -1+q^3*Q ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using (neg_ne_zero.mpr z3)\n  have d4 : -1+q^4*Q ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using (neg_ne_zero.mpr z4)\n  have d5 : -1+q^5*Q ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using (neg_ne_zero.mpr z5)\n  simp only [b0,b1]\n  rw [hp]\n  simp only [one_mul,mul_one,one_pow,pow_one]\n  rw [show (1 : K) + -1*q^4*Q = -(-1+q^4*Q) by ring]\n  generalize hd2 : -1+q^2*Q = D2 at d2 ⊢\n  generalize hd3 : -1+q^3*Q = D3 at d3 ⊢\n  generalize hd4 : -1+q^4*Q = D4 at d4 ⊢\n  generalize hd5 : -1+q^5*Q = D5 at d5 ⊢\n  generalize ht0 : 1+q^2*Q = T0\n  generalize ht1 : 1+q^3*Q = T1\n  generalize ht2 : 1+q^4*Q = T2\n  generalize ht3 : -1+q^3*Q^2 = T3\n  generalize ht4 : -1+q^5*Q^2 = T4\n  generalize ht5 : -1+q^7*Q^2 = T5\n  generalize ht6 : -1+q^9*Q^2 = T6\n  field_simp [d2,d3,d4,d5]\n  <;> ring\n#print axioms coordinate0\n#print axioms coordinate1\n#print axioms bottom\nend\nend JonesRec.Ore.Check.A52Data\n'
code+='theorem bottom'+bottom
code=code.replace('variable {K : Type*} [Field K]','variable {K : Type*} [Field K] [CharZero K]').replace('set_option linter.unusedVariables false','set_option linter.unusedVariables false\nset_option linter.unusedSimpArgs false')
write_changed(DEST/'A52Data.lean',code)
print('fast generated',len(code))

# Match the fixed data to the repository pointwise polynomial-operator action.
op_code='import JonesRec.Ore.Check.Ann.A52Compact\nimport JonesRec.Ore.PolyAction\nnamespace JonesRec.Ore.Check.A52Operator\nopen A52Data TwistKernel\nvariable {K : Type*} [Field K] [CharZero K]\nnoncomputable section\n'
for i,f in enumerate(flat[:5]):
 assert f.denominator()==1
 value=fact(f.numerator()).replace(': K',': Polynomial K').replace(' * q', ' * (Polynomial.C q)').replace(' * Q',' * (Polynomial.X : Polynomial K)')
 op_code+=f'def c{i} (q : K) : Polynomial K := {value}\n'
 op_code+=f'@[simp] theorem eval_c{i} (q Q : K) : (c{i} q).eval Q = a{i} q Q 1 := by\n  simp [c{i},a{i}]\n'
op_code+='def op (q : K) : PolyAction.Op K :=\n  [(0,c0 q),(1,c1 q),(2,c2 q),(3,c3 q),(4,c4 q)]\n/-- Pointwise action of the fixed stored operator on the compact source.\nThe compact-to-plat equality remains a separate proof obligation. -/\ntheorem annihilates_compact (q : K) (hq : q ≠ 0)\n    (hn : ∀ m : ℕ, 0 < m → q^m ≠ 1) (n : ℕ) :\n    PolyAction.act q (op q) (source q) n = 0 := by\n  simp only [op,PolyAction.act_cons,PolyAction.act_nil,PolyAction.termAct,\n    eval_c0,eval_c1,eval_c2,eval_c3,eval_c4,Nat.add_zero,add_zero]\n  linear_combination A52Compact.annihilates_compact q hq hn n\n#print axioms annihilates_compact\nend\nend JonesRec.Ore.Check.A52Operator\n'
write_changed(DEST/'A52Operator.lean',op_code)
