"""Propose integral Bezout certificates; Lean checks each identity and CRT.

Run with Sage. Only the generated K811CRT.lean file is written. The generic
theorem proves the listed denominators nonzero over Q(M); the more general
theorem assumes them nonzero. Neither asserts CRT at exceptional fibers.
"""
import json
from pathlib import Path
from sage.all import QQ, PolynomialRing, lcm
from character_curves import literal

ROOT = Path(__file__).resolve().parents[2]
T=PolynomialRing(QQ,'x');x=T.gen();K=T.fraction_field()
P=PolynomialRing(K,'z');z=P.gen()
B=PolynomialRing(QQ,'x,z');xx,zz=B.gens()
data=json.loads((ROOT/'aj/data/character_curves.json').read_text())['K811']
fs=[z-(x*x-2)]+[P(sum(c*x**i*z**j for i,j,c in f['coefficients']))
                  for f in data['factors']]

def bivariate(f):
    return sum(B(c)*xx**i*zz**j for j,a in enumerate(f.list())
               for i,c in enumerate(T(a).list()))

def emit():
    lines=['import JonesRec.Character.PolynomialCRT',
           'import JonesRec.Character.Curves.K811',
           'import Mathlib.FieldTheory.RatFunc.AsPolynomial','',
           '/-! Generated integral Bezout identities and the generic 1+3+10 CRT.',
           'The nonvanishing hypotheses specify the localization explicitly.',
           'This file proves polynomial algebra, not the skein comparison theorem. -/',
           'set_option maxHeartbeats 4000000','set_option maxRecDepth 8000','',
           'namespace JonesRec.Character.Curves.K811CRT','open Polynomial',
           'noncomputable section','']
    names=['f0','f3','f10']
    for name,f in zip(names,fs):
        terms=[]
        for j,c in reversed(list(enumerate(f.list()))):
            if not c:continue
            if c==1:
                terms.append('1' if j==0 else ('X' if j==1 else f'X^{j}'))
            else:
                coeff=literal(bivariate(P(c)))
                terms.append(f'C ({coeff})'+('' if j==0 else ('*X' if j==1 else f'*X^{j}')))
        lines += [f'def {name} {{K : Type*}} [CommRing K] (x : K) : K[X] :=',
                  '  '+' + '.join(terms),'',
                  f'theorem {name}_monic {{K : Type*}} [CommRing K] (x : K) : ({name} x).Monic := by',
                  f'  unfold {name}; monicity!','',
                  f'theorem {name}_degree {{K : Type*}} [CommRing K] [Nontrivial K] (x : K) :',
                  f'    ({name} x).natDegree = {f.degree()} := by unfold {name}; compute_degree!','']
    for i,name in [(0,'f3'),(1,'f10')]:
        lines += [f'theorem {name}_character {{K : Type*}} [CommRing K] (x : K) :',
                  f'    {name} x = K811.factor{i} (C x) X := by',
                  f'  simp only [{name}, K811.factor{i}, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring','']
    for i,j in [(0,1),(0,2),(1,2)]:
        d,a,b=fs[i].xgcd(fs[j]);assert d==1
        den=lcm([c.denominator() for c in a.list()+b.list()])
        aa=bivariate(a*den);bb=bivariate(b*den);dd=bivariate(P(den))
        scale=lcm([c.denominator() for p in [aa,bb,dd] for c in p.coefficients()])
        aa*=scale;bb*=scale;dd*=scale
        assert aa*bivariate(fs[i])+bb*bivariate(fs[j])==dd
        label=str(i)+str(j)
        for tag,p in [('a',aa),('b',bb)]:
            args=('x' if p.degree(xx)>0 else '_x')+' '+('z' if p.degree(zz)>0 else '_z')
            lines += [f'def {tag}{label} {{R : Type*}} [CommRing R] ({args} : R) : R :=',
                      '  '+literal(p),'']
        lines += [f'def d{label} {{R : Type*}} [CommRing R] (x : R) : R :=',
                  '  '+literal(dd),'',
                  f'theorem bezout{label} {{K : Type*}} [CommRing K] (x : K) :',
                  f'    a{label} (C x) X * {names[i]} x + b{label} (C x) X * {names[j]} x = C (d{label} x) := by',
                  f'  simp only [a{label}, b{label}, d{label}, {names[i]}, {names[j]},',
                  '    map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring','',
                  f'theorem coprime{label} {{K : Type*}} [Field K] (x : K) (hd : d{label} x ≠ 0) :',
                  f'    IsCoprime ({names[i]} x) ({names[j]} x) :=',
                  f'  isCoprime_of_scaled_bezout _ _ _ _ _ hd (bezout{label} x)','']
        degree=int(dd.degree(xx))
        delta=T(K(x**degree)*sum(c*K(x+1/x)**a for (a,b),c in dd.dict().items()))
        lines += [f'def md{label} {{R : Type*}} [CommRing R] (x : R) : R :=',
                  '  '+literal(bivariate(P(delta))),'',
                  f'theorem clear{label} {{K : Type*}} [Field K] (m : K) (hm : m ≠ 0) :',
                  f'    m^{degree} * d{label} (m+m⁻¹) = md{label} m := by',
                  f'  simp only [d{label}, md{label}]',
                  '  field_simp [hm]',
                  '  ring','',
                  f'theorem md{label}_ne : md{label} (RatFunc.X : RatFunc ℚ) ≠ 0 := by',
                  '  intro h',
                  f'  have hp : md{label} (X : ℚ[X]) = 0 :=',
                  f'    (RatFunc.algebraMap_injective ℚ) (by simpa [md{label}, map_ofNat] using h)',
                  '  have h0 := congrArg (Polynomial.eval (0 : ℚ)) hp',
                  f'  norm_num [md{label}] at h0','',
                  f'theorem eigen_d{label}_ne : d{label} ((RatFunc.X : RatFunc ℚ)+RatFunc.X⁻¹) ≠ 0 := by',
                  '  intro h',
                  f'  have he := clear{label} (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero',
                  f'  rw [h, mul_zero] at he',
                  f'  exact md{label}_ne he.symm','']
    lines += ['noncomputable def decomposition {K : Type*} [Field K] (x : K)',
              '    (h01 : d01 x ≠ 0) (h02 : d02 x ≠ 0) (h12 : d12 x ≠ 0) :',
              '    AdjoinRoot (f0 x * (f3 x * f10 x)) ≃ₐ[K]',
              '      (AdjoinRoot (f0 x) × (AdjoinRoot (f3 x) × AdjoinRoot (f10 x))) :=',
              '  polynomialCRTThree _ _ _ (f0_monic x) (f3_monic x) (f10_monic x)',
              '    (coprime01 x h01) (coprime02 x h02) (coprime12 x h12)','',
              'theorem ranks {K : Type*} [Field K] (x : K) :',
              '    Module.finrank K (AdjoinRoot (f0 x)) = 1 ∧',
              '    Module.finrank K (AdjoinRoot (f3 x)) = 3 ∧',
              '    Module.finrank K (AdjoinRoot (f10 x)) = 10 := by',
              '  simp only [(AdjoinRoot.powerBasis\' (f0_monic x)).finrank,',
              '    (AdjoinRoot.powerBasis\' (f3_monic x)).finrank,',
              '    (AdjoinRoot.powerBasis\' (f10_monic x)).finrank]',
              '  change (f0 x).natDegree = 1 ∧ (f3 x).natDegree = 3 ∧ (f10 x).natDegree = 10',
              '  exact ⟨f0_degree x, f3_degree x, f10_degree x⟩','',
              'def genericMeridianTrace : RatFunc ℚ := RatFunc.X+RatFunc.X⁻¹','',
              'def eigenvalueDecomposition :',
              '    AdjoinRoot (f0 genericMeridianTrace * (f3 genericMeridianTrace * f10 genericMeridianTrace)) ≃ₐ[RatFunc ℚ]',
              '      (AdjoinRoot (f0 genericMeridianTrace) ×',
              '        (AdjoinRoot (f3 genericMeridianTrace) × AdjoinRoot (f10 genericMeridianTrace))) :=',
              '  decomposition genericMeridianTrace eigen_d01_ne eigen_d02_ne eigen_d12_ne','',
              'end',
              'end JonesRec.Character.Curves.K811CRT',
              '#print axioms JonesRec.Character.Curves.K811CRT.decomposition',
              '#print axioms JonesRec.Character.Curves.K811CRT.eigenvalueDecomposition',
              '#print axioms JonesRec.Character.Curves.K811CRT.ranks','']
    return '\n'.join(lines)

if __name__=='__main__':
    target=ROOT/'lean/JonesRec/Character/Curves/K811CRT.lean'
    target.write_text(emit())
    print(target)
