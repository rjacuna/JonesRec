"""Produce sparse L9 Frobenius chains from actual saved orbit residues.

The untrusted producer supplies a quotient over F_p, lifts coefficients to
integers, and splits the p-multiple correction. Lean checks one carry-free Nat
packed equality per step, then maps the exact integer identity to F_p. A partial
step budget is not an irreducibility certificate; full chains include Rabin
Bézout conditions and still require actual rational-orbit scaling bindings.
"""
import argparse,json
from pathlib import Path
from sage.all import GF,PolynomialRing,ZZ


def produce(data,modular_source,steps=None):
    bank=data['bank'];p=data['prime'];e=data['degree'];steps=e if steps is None else steps
    if not 1<=steps<=e:raise ValueError('step budget outside actual orbit degree')
    finite=PolynomialRing(GF(p),'X');integers=PolynomialRing(ZZ,'X');Y=integers.gen()
    fn=[int(c)%p for c in data['integral_coefficients']];f=finite(fn);fz=integers(fn)
    ns='JonesRec.Ore.Check.K811.KernelOrbitSparse'+bank
    lines=['import JonesRec.Ore.Sys.FrobeniusNatStep',
      'set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace '+ns,
      'open JonesRec.Ore.Native JonesRec.Ore.Sys','def fn : List ℕ := '+str(fn),
      'def M : List (ZMod %d) := fn.map (Nat.cast : ℕ → ZMod %d)'%(p,p),
      'instance : Fact (Nat.Prime %d) := ⟨by decide +kernel⟩'%p,
      'theorem monic : MonicL M %d := by decide +kernel'%e,
      'def rn0 : List ℕ := [0,1]','def r0 : List (ZMod %d) := rn0.map (Nat.cast : ℕ → ZMod %d)'%(p,p),
      'theorem power0 : phiM M r0 = phiM M [0,1] ^ (%d ^ 0) := by simp [r0,rn0]'%p]
    records=[]
    for j in range(1,steps+1):
        a=[0,1] if j==1 else data['residues'][j-1]
        remainder=data['residues'][j]
        sparse=sum(integers(c)*Y**(i*p) for i,c in enumerate(a))
        q,r=finite(sparse.list()).quo_rem(f)
        if r != finite(remainder):raise ValueError('saved Frobenius residue disagrees with sparse division')
        qn=[int(c) for c in q.list()];rz=integers(remainder)
        difference=sparse-integers(qn)*fz-rz
        if any(int(c)%p for c in difference.list()):raise ValueError('correction is not a p-multiple')
        correction=[int(c)//p for c in difference.list()]
        hp=[max(c,0) for c in correction];hm=[max(-c,0) for c in correction]
        # Nonnegative residue lifts make the positive correction usually zero.
        # Do not retain ten thousand trailing zero constructors in that case.
        while hp and hp[-1]==0: hp.pop()
        while hm and hm[-1]==0: hm.pop()
        mass_left=sum(a)+p*sum(hm);mass_right=sum(qn)*sum(fn)+sum(remainder)+p*sum(hp)
        base=max(mass_left,mass_right)+1
        if base<=1:base=2
        def pack(values,b):
            z=0
            for c in reversed(values):z=z*b+int(c)
            return z
        if pack(a,base**p)+p*pack(hm,base) != pack(qn,base)*pack(fn,base)+pack(remainder,base)+p*pack(hp,base):
            raise ValueError('packed integer identity failed')
        lines+=['def rn%d : List ℕ := '%j+str(remainder),
          'def r%d : List (ZMod %d) := rn%d.map (Nat.cast : ℕ → ZMod %d)'%(j,p,j,p),
          'def qn%d : List ℕ := '%j+str(qn),
          'def q%d : List (ZMod %d) := qn%d.map (Nat.cast : ℕ → ZMod %d)'%(j,p,j,p),
          'def hp%d : List ℕ := '%j+str(hp),'def hm%d : List ℕ := '%j+str(hm),
          'theorem integer%d : Polynomial.expand ℤ %d (liftedNatPoly rn%d) = liftedNatPoly qn%d * liftedNatPoly fn + liftedNatPoly rn%d + Polynomial.C (%d : ℤ) * (liftedNatPoly hp%d - liftedNatPoly hm%d) := by'%(j,p,j-1,j,j,p,j,j),
          '  exact sparse_integer_identity_of_packed %d %d rn%d fn rn%d qn%d hp%d hm%d (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)'%(p,base,j-1,j,j,j,j),
          '#print axioms integer%d'%j,
          'theorem step%d : Polynomial.expand (ZMod %d) %d (polyL r%d) = polyL q%d * polyL M + polyL r%d := by'%(j,p,p,j-1,j,j),
          '  exact sparse_mod_of_nat_integer_identity rn%d fn rn%d qn%d hp%d hm%d integer%d'%(j-1,j,j,j,j,j),
          'theorem power%d : phiM M r%d = phiM M [0,1] ^ (%d ^ %d) := phiM_sparse_frobenius_step power%d step%d'%(j,j,p,j,j-1,j)]
        records.append(dict(j=j,base=base,quotient=qn,correction_plus=hp,correction_minus=hm))
    if steps==e:
        old=modular_source
        tail=old[old.index('theorem final_residue'):old.index('\nend JonesRec.Ore.Check.K811.KernelOrbitCheckpoints'+bank)]
        lines.append(tail)
    lines+=['end '+ns,'#print axioms '+ns+'.power'+str(steps)]
    result=dict(format='sparse-packed-frobenius/1',bank=bank,prime=p,degree=e,steps=steps,
      rational_irreducibility='not_certified',source=data,records=records)
    return '\n'.join(lines)+'\n',result

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--data',type=Path,required=True);ap.add_argument('--modular-source',type=Path,required=True)
    ap.add_argument('--steps',type=int);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--data-output',type=Path,required=True)
    a=ap.parse_args();l,d=produce(json.loads(a.data.read_text()),a.modular_source.read_text(),a.steps)
    a.output.write_text(l);a.data_output.write_text(json.dumps(d)+'\n')
