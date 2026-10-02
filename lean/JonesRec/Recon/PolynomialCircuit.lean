import JonesRec.Recon.ModularIdentity
import JonesRec.Recon.LaurentL1
import JonesRec.Holonomic.RectangularSeparation
import JonesRec.Ore.ListPoly

/-! Integer polynomial circuits checked by bounded modular evaluation.
The separating substitution retains all symbolic variables injectively in
the proved degree box. CRT and coefficient bounds make the test deterministic.
No polynomial expansion, native computation axiom or sample of a sequence is
used. Prime powers are also allowed: only coprimality of the moduli is needed.
-/
namespace JonesRec.Recon.PolynomialCircuit
open Polynomial

inductive Expr (r : ℕ) where
  | int : ℤ → Expr r
  | var : Fin r → Expr r
  | add : Expr r → Expr r → Expr r
  | mul : Expr r → Expr r → Expr r
  | pow : Expr r → ℕ → Expr r
deriving Repr

def eval {r : ℕ} {R : Type*} [CommRing R] (xs : Fin r → R) : Expr r → R
  | .int c => c
  | .var i => xs i
  | .add a b => eval xs a + eval xs b
  | .mul a b => eval xs a * eval xs b
  | .pow a n => eval xs a ^ n

def mass {r : ℕ} : Expr r → ℕ
  | .int c => c.natAbs
  | .var _ => 1
  | .add a b => mass a + mass b
  | .mul a b => mass a * mass b
  | .pow a n => mass a ^ n

def degree {r : ℕ} : Expr r → Fin r → ℕ
  | .int _, _ => 0
  | .var j, i => if i = j then 1 else 0
  | .add a b, i => max (degree a i) (degree b i)
  | .mul a b, i => degree a i + degree b i
  | .pow a n, i => n * degree a i

noncomputable def denote {r : ℕ} (e : Expr r) : MvPolynomial (Fin r) ℤ :=
  eval MvPolynomial.X e

theorem eval_denote {r : ℕ} {R : Type*} [CommRing R] (xs : Fin r → R) (e : Expr r) :
    MvPolynomial.eval₂ (Int.castRingHom R) xs (denote e) = eval xs e := by
  induction e with
  | int c =>
    change MvPolynomial.eval₂ (Int.castRingHom R) xs (MvPolynomial.C c) = _
    rw [MvPolynomial.eval₂_C]
    rfl
  | var i => simp [denote, eval]
  | add a b ha hb => simpa [denote, eval] using congrArg₂ (· + ·) ha hb
  | mul a b ha hb => simpa [denote, eval] using congrArg₂ (· * ·) ha hb
  | pow a n ha => simpa [denote, eval] using congrArg (· ^ n) ha

theorem degree_bound {r : ℕ} (e : Expr r) (i : Fin r) :
    (denote e).degreeOf i ≤ degree e i := by
  induction e with
  | int c =>
    change (MvPolynomial.C c).degreeOf i ≤ 0
    rw [MvPolynomial.degreeOf_C]
  | var j => simp [denote, eval, degree, MvPolynomial.degreeOf_X]
  | add a b ha hb =>
    exact (MvPolynomial.degreeOf_add_le i _ _).trans (max_le_max ha hb)
  | mul a b ha hb =>
    exact (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add ha hb)
  | pow a n ha =>
    exact (MvPolynomial.degreeOf_pow_le i _ _).trans (Nat.mul_le_mul_left n ha)

noncomputable def exponent (r L : ℕ) : (Fin r →₀ ℕ) →+ ℕ where
  toFun e := ∑ i : Fin r, e i * (L+1)^i.val
  map_zero' := by simp
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]

noncomputable def pack (r L : ℕ) : MvPolynomial (Fin r) ℤ →+* ℤ[X] :=
  (Polynomial.toFinsuppIso ℤ).symm.toRingHom.comp
    (AddMonoidAlgebra.mapDomainRingHom ℤ (exponent r L))

theorem pack_C (r L : ℕ) (c : ℤ) : pack r L (MvPolynomial.C c) = Polynomial.C c := by
  change Polynomial.ofFinsupp (AddMonoidAlgebra.mapDomain (exponent r L)
    (AddMonoidAlgebra.single 0 c)) = Polynomial.C c
  rw [AddMonoidAlgebra.mapDomain_single, map_zero, Polynomial.ofFinsupp_single]
  rfl

theorem pack_X (r L : ℕ) (i : Fin r) :
    pack r L (MvPolynomial.X i) = Polynomial.X ^ ((L+1)^i.val) := by
  change Polynomial.ofFinsupp (AddMonoidAlgebra.mapDomain (exponent r L)
    (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) = _
  rw [AddMonoidAlgebra.mapDomain_single, Polynomial.ofFinsupp_single,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp [exponent, Finsupp.single_apply]

theorem pack_denote {r : ℕ} (L : ℕ) (e : Expr r) :
    pack r L (denote e) = eval (fun i => Polynomial.X ^ ((L+1)^i.val)) e := by
  induction e with
  | int c => exact pack_C r L c
  | var i => exact pack_X r L i
  | add a b ha hb => simpa [denote, eval] using congrArg₂ (· + ·) ha hb
  | mul a b ha hb => simpa [denote, eval] using congrArg₂ (· * ·) ha hb
  | pow a n ha => simpa [denote, eval] using congrArg (· ^ n) ha

theorem exponent_injOn (r L : ℕ) (hL : 0 < L) :
    Set.InjOn (exponent r L) {e | ∀ i, e i < L} := by
  intro a ha b hb hab
  let aa : Fin r → Fin L := fun i => ⟨a i, ha i⟩
  let bb : Fin r → Fin L := fun i => ⟨b i, hb i⟩
  have he : Holonomic.RectangularSeparation.weight r L (fun i => (aa i).val) =
      Holonomic.RectangularSeparation.weight r L (fun i => (bb i).val) := by
    simp only [Holonomic.RectangularSeparation.weight_eq_digits]
    have hh (e : Fin r →₀ ℕ) :
        exponent r L e = Nat.ofDigits (L+1) (List.ofFn (fun i => e i)) := by
      rw [Nat.ofDigits_eq_sum_mapIdx]
      have hm : (List.ofFn (fun i => e i)).mapIdx (fun i a => a*(L+1)^i) =
          List.ofFn (fun i => e i*(L+1)^i.val) := by
        apply List.ext_getElem <;> simp
      rw [hm]
      simp [exponent, List.sum_ofFn]
    rw [hh, hh] at hab
    exact_mod_cast hab
  have hh := Holonomic.RectangularSeparation.injective r L hL he
  apply Finsupp.ext
  intro i
  exact congrArg Fin.val (congrFun hh i)

theorem eq_zero_of_pack {r : ℕ} (P : MvPolynomial (Fin r) ℤ) (L : ℕ)
    (hL : 0 < L) (hs : ∀ e ∈ P.support, ∀ i, e i < L)
    (hz : pack r L P = 0) : P = 0 := by
  classical
  have hh : Finsupp.mapDomain (exponent r L) (AddMonoidAlgebra.coeff P) = 0 := by
    have := congrArg (fun T : ℤ[X] => T.toFinsupp.coeff) hz
    simpa [pack] using this
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_zero]
  by_cases he : e ∈ P.support
  · have hk := Finsupp.mapDomain_apply' {e : Fin r →₀ ℕ | ∀ i, e i < L}
      (AddMonoidAlgebra.coeff P) (fun e he => hs e he)
      (exponent_injOn r L hL) (hs e he)
    rw [hh] at hk
    exact hk.symm
  · exact MvPolynomial.notMem_support_iff.mp he

theorem l1_C (c : ℤ) : JonesRec.Recon.l1 (LaurentPolynomial.C c) = c.natAbs := by
  rw [JonesRec.Recon.l1_eq_sum_of_subset _ (s := {0})]
  · simp only [Finset.sum_singleton, LaurentPolynomial.C_apply, ↓reduceIte]
  · exact Finsupp.support_single_subset

theorem packed_mass {r : ℕ} (L : ℕ) (e : Expr r) :
    JonesRec.Recon.l1 ((pack r L (denote e)).toLaurent) ≤ mass e := by
  rw [pack_denote]
  induction e with
  | int c =>
    change JonesRec.Recon.l1 ((Polynomial.C c).toLaurent) ≤ c.natAbs
    rw [Polynomial.toLaurent_C, l1_C]
  | var i => simp [eval, mass, Polynomial.toLaurent_X_pow, JonesRec.Recon.l1_T]
  | add a b ha hb =>
    simpa only [eval, mass, map_add] using
      (JonesRec.Recon.l1_add_le _ _).trans (Nat.add_le_add ha hb)
  | mul a b ha hb =>
    simpa only [eval, mass, map_mul] using
      (JonesRec.Recon.l1_mul_le _ _).trans (Nat.mul_le_mul ha hb)
  | pow a n ha =>
    simpa only [eval, mass, map_pow] using
      (JonesRec.Recon.l1_pow_le _ _).trans (Nat.pow_le_pow_left ha n)

theorem packed_coeff_bound {r : ℕ} (L : ℕ) (e : Expr r) (k : ℕ) :
    ((pack r L (denote e)).coeff k).natAbs ≤ mass e := by
  have hc := JonesRec.Recon.natAbs_coeff_le_l1 ((pack r L (denote e)).toLaurent) (k : ℤ)
  have he : ((pack r L (denote e)).toLaurent).coeff (k : ℤ) =
      (pack r L (denote e)).coeff k := by
    rw [LaurentPolynomial.coeff_toLaurent]
    exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ k
  rw [he] at hc
  exact hc.trans (packed_mass L e)

def bound {r : ℕ} (xs : Fin r → ℕ) : Expr r → ℕ
  | .int c => c.natAbs
  | .var i => xs i
  | .add a b => bound xs a + bound xs b
  | .mul a b => bound xs a * bound xs b
  | .pow a n => bound xs a ^ n

theorem eval_bound {r : ℕ} (xs : Fin r → ℤ) (e : Expr r) :
    (eval xs e).natAbs ≤ bound (fun i => (xs i).natAbs) e := by
  induction e with
  | int c => exact le_rfl
  | var i => exact le_rfl
  | add a b ha hb => exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ha hb)
  | mul a b ha hb => simpa [eval, bound, Int.natAbs_mul] using Nat.mul_le_mul ha hb
  | pow a n ha => simpa [eval, bound, Int.natAbs_pow] using Nat.pow_le_pow_left ha n

def evalMod {r : ℕ} (xs : Fin r → ℤ) (m : ℕ) : Expr r → ℤ
  | .int c => c % m
  | .var i => xs i % m
  | .add a b => (evalMod xs m a + evalMod xs m b) % m
  | .mul a b => (evalMod xs m a * evalMod xs m b) % m
  | .pow a n => JonesRec.Recon.powMod (evalMod xs m a).toNat m n

theorem evalMod_eq {r : ℕ} (xs : Fin r → ℤ) (m : ℕ) (hm : 0 < m) (e : Expr r) :
    evalMod xs m e = eval xs e % m := by
  induction e with
  | int c => rfl
  | var i => rfl
  | add a b ha hb => simp [evalMod, eval, ha, hb, Int.add_emod]
  | mul a b ha hb => simp [evalMod, eval, ha, hb, Int.mul_emod]
  | pow a n ha =>
    simp only [evalMod, ha, eval]
    rw [JonesRec.Recon.powMod_eq]
    have hn : 0 ≤ eval xs a % m := Int.emod_nonneg _ (by omega)
    rw [Int.natCast_emod, Nat.cast_pow, Int.toNat_of_nonneg hn]
    have hp : (eval xs a % m)^n % m = eval xs a^n % m := by
      induction n with
      | zero => simp
      | succ n ih => simp only [pow_succ, Int.mul_emod, ih, Int.emod_emod]
    exact hp

def point (r L K : ℕ) : Fin r → ℤ := fun i => (2 : ℤ)^(K*((L+1)^i.val))

theorem packed_eval {r : ℕ} (L K : ℕ) (e : Expr r) :
    (pack r L (denote e)).eval ((2 : ℤ)^K) = eval (point r L K) e := by
  rw [pack_denote]
  induction e with
  | int c => simp [eval]
  | var i => simp [eval, point, pow_mul]
  | add a b ha hb => simpa [eval] using congrArg₂ (· + ·) ha hb
  | mul a b ha hb => simpa [eval] using congrArg₂ (· * ·) ha hb
  | pow a n ha => simpa [eval] using congrArg (· ^ n) ha

/-- Kernel-only soundness: bounds and modular checks refer to the same
expression. The value of every symbolic variable is separated within its
degree box before any modular specialization occurs. -/
theorem zero_of_modular {r : ℕ} (e : Expr r) (L K : ℕ) (hL : 0 < L)
    (hd : ∀ i, degree e i < L) (hK : mass e < 2^K)
    (ms : List ℕ) (co : ms.Pairwise Nat.Coprime) (hm : ∀ m ∈ ms, 0 < m)
    (hM : bound (fun i => (point r L K i).natAbs) e < ms.prod)
    (hmod : ∀ m ∈ ms, evalMod (point r L K) m e = 0) :
    ∀ {R : Type*} [CommRing R] (xs : Fin r → R), eval xs e = 0 := by
  have hz : eval (point r L K) e = 0 := by
    apply int_eq_zero_of_moduli co (eval_bound _ e) hM
    intro m hmem
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    apply Int.dvd_of_emod_eq_zero
    rw [← evalMod_eq _ m (hm m hmem) e]
    exact hmod m hmem
  have hp : pack r L (denote e) = 0 :=
    JonesRec.Ore.ListPoly.eq_zero_of_eval_two_pow K _
      (fun k => (packed_coeff_bound L e k).trans_lt hK) (by rw [packed_eval, hz])
  have he : denote e = 0 := eq_zero_of_pack _ L hL
    (fun s hs i => (MvPolynomial.le_degreeOf_of_mem_support i hs).trans
      (degree_bound e i) |>.trans_lt (hd i)) hp
  intro R _ xs
  rw [← eval_denote, he]
  simp

end JonesRec.Recon.PolynomialCircuit
