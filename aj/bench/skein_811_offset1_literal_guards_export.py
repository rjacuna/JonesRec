"""Original pinned denominator factors; all-Nat regularity, no source/Ann claim."""
import json
from pathlib import Path
from skein_811_offset1_representative_scalar import pin,ROOT,OUT

def poly(ts):
 terms=[]
 for e,n,d in ts:
  t=f'({n} : K)'
  if int(d)!=1:t=f'({t}/({d}:K))'
  for v,i in zip(['v','N','Z'],e):
   if i:t=f'({t}*{v}^{i})'
  terms.append(t)
 return '('+' + '.join(terms)+')' if terms else '(0:K)'
def main():
 p=pin(OUT/'actual_physical_e0_pullback_char0_recipe.json','2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff')
 ids=sorted(set(dict(p['vectors']['original_C174_physical_row']).values())|set(dict(p['vectors']['generic_old_main_moment1068']).values()))
 factors={str(f['polynomial']):f['polynomial'] for i in ids for f in p['exact_signed_denominator_factor_recipes'][p['literal_fraction_catalog'][i]['denominator_product_id']]['factors']}
 names={str(t):f'f{i}' for i,t in enumerate(factors.values())}
 lines=['import JonesRec.Skein.K811PhysicalOffset1Literals','import JonesRec.Holonomic.ThirdSourceGuard811','namespace JonesRec.Skein.K811PhysicalOffset1LiteralGuards','open K811PhysicalOffset1Literals','set_option maxHeartbeats 0','set_option maxRecDepth 100000','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','local instance : CharZero K := algebraRat.charZero K','structure OriginalRegular (v N Z : K) : Prop where']
 for s,t in factors.items():lines.append(f'  {names[s]} : {poly(t)} ≠ 0')
 # Bind the factor list to the existing guard inventory plus two positive-vexponent guards.
 lines += ['theorem original_regular_at (v : K) (hv : Transcendental ℚ v) (n k : ℕ) : OriginalRegular v (v^n) (v^(2*k)) := by','  have hp := Holonomic.ThirdSourceGuard811.projection_regular_at v hv n k']
 for s,t in factors.items():
  name=names[s];exps=[(e,int(c),int(d)) for e,c,d in t]
  lines.append(f'  have h_{name} : {poly(t).replace("N^", "(v^n)^").replace("Z^", "(v^(2*k))^")} ≠ 0 := by')
  if len(exps)==1:
   lines.append('    simpa using '+('hp.N_ne' if exps[0][0]==[0,1,0] else 'hp.v_ne'))
  elif t==[[[0,0,0],'-1','1'],[[0,0,1],'2','1']]:lines.append('    simpa [mul_comm,sub_eq_add_neg,add_comm] using hp.frame')
  elif len(exps)==2 and exps[0][0]==[0,0,0] and exps[1][0][2]==0:
   a,b,c=exps[1][0];d=exps[0][1]
   lines.append(f'    simpa [mul_comm,add_comm] using Holonomic.ThirdSourceGuard811.monomial_add_ne v hv {a} {b} 0 (by decide) ({d}) n k')
  elif len(exps)==2:
   a,b,c=exps[1][0];d=exps[0][1]
   lines.append(f'    simpa [mul_comm,add_comm,pow_mul,Nat.mul_comm] using Holonomic.ThirdSourceGuard811.monomial_add_ne v hv {a} {b} {2*c} (by decide) ({d}) n k')
  else:
   # Exactly the existing two dominant-exponent extra polynomials.
   dominant=exps[-1];others=exps[:-1]
   key=lambda e:f'(({e[0]},{e[1]}),{2*e[2]})'
   rest=', '.join(f'({key(e)},{c})' for e,c,d in others)
   lines += [f'    have h := Holonomic.DominantExponentCone.value_ne_zero v hv ({key(dominant[0])},{dominant[1]}) [{rest}] (by decide) n k','    convert h using 1 <;> simp [Holonomic.DominantExponentCone.value] <;> ring']
 lines.append('  exact ⟨'+','.join('h_'+names[s] for s in factors)+'⟩')
 for i in ids:
  recipe=p['exact_signed_denominator_factor_recipes'][p['literal_fraction_catalog'][i]['denominator_product_id']]
  expression=f'({recipe["unit_numerator"]} : K) / ({recipe["unit_denominator"]} : K)'
  hn='(by norm_num : '+expression+' ≠ 0)'
  for f in recipe['factors']:hn=f'(mul_ne_zero {hn} (pow_ne_zero {f["multiplicity"]} h.{names[str(f["polynomial"])]}))'
  lines += [f'theorem denominator_nonzero_{i} (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.eval ![v,N,Z] denominator{i} ≠ 0 := by',f'  have hn := {hn}',f'  simp only [denominator{i},Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]','  convert hn using 1 <;> ring',f'theorem fraction_regular_{i} (v N Z : K) (h : OriginalRegular v N Z) : Recon.RationalCircuit.Regular ![v,N,Z] fraction{i} := by',f'  simpa [fraction{i},numerator{i},denominator{i},Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using denominator_nonzero_{i} v N Z h']
 lines += ['#print axioms original_regular_at',f'#print axioms fraction_regular_{ids[-1]}','end','end JonesRec.Skein.K811PhysicalOffset1LiteralGuards','']
 path=ROOT/'lean/JonesRec/Skein/K811PhysicalOffset1LiteralGuards.lean'
 if path.exists():raise FileExistsError(path)
 path.write_text('\n'.join(lines))
if __name__=='__main__':main()
