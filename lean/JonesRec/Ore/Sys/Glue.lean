import JonesRec.Ore.QShiftPow
import JonesRec.Ore.Sys.Witness
import JonesRec.Ore.Sys.ModP

/-!
# The system route, glue: S3 → (★), and S9 + S10 → the class excluded

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `classSys_of_hyper` (S3): the rational-function form of (★) in the orientation of `pl_hyper` over `QRat K q`,
  `(num/den) D σ(w_J) = σ(D) ∑_I w_I det (comp P n)_{I,J}`, gives `ClassSys` over `K[x]` for the polynomial
  coefficients `r_i` of `P` (`P.coeff i = ιQ q (r i)`).  This is the form in which S8 (Theorem 7) should hand over its
  solution `w = x^μ D v_G / f`.
* `classSys_scale`: (★) is unchanged by `num, den ↦ a num, a den` and `D ↦ b D`, which makes the certificate's
  rational `c''`, `D` integral (with `p ∤ a b`).  `classSys_map_iff`: for integer data, (★) is S9's
  `L w(g x) = N w(x)` with `L = num D r_n`, `N = den D(g x) B_k`.
* **`no_rat_solution_of_witness`** (S9 + S10, MINCERT's `rank witness`): integer data `r_i, num, den, D ∈ ℤ[x]`,
  `g ∈ ℤ`, a prime `p` and a witness `(x₀, 𝕄)` over `𝔽_p` for the reduced data ⇒ every solution of (★) over `ℚ[x]` of
  degree `≤ d` is `0`.
* **`eq_smul_of_rat_witness`** (MINCERT's `resolved`): with `ker 𝕄 ⊆ 𝔽_p v₀` instead, every solution over `ℚ[x]` of
  degree `≤ d` is a rational multiple of any nonzero one.
* **`not_polySol_of_witness`**, `polySol_eq_smul_of_witness`: the same two, stated for `P ∈ Dg g` with integer
  coefficients and `(★)` in the rational-function form of S8 (`¬ HasPolySol` unfolded), with the class's
  `num, den, D ∈ ℚ[x]` and their integral rescalings.  These are what the certificate theorem consumes.
-/

namespace JonesRec.Ore.Sys

open Polynomial Matrix Multiplicative JonesRec.Ore JonesRec.Ore.DCurv

section Glue

variable {n k d : ℕ}

/-- Scaling `num, den` by one constant and `D` by another keeps (★). -/
lemma classSys_scale {R : Type*} [CommRing R] {r : ℕ → R[X]} {num den D : R[X]} {g : R} {w : Incr k n → R[X]}
    (a b : R) (h : ClassSys r n k num den D g w) : ClassSys r n k (C a * num) (C a * den) (C b * D) g w := by
  intro I
  rw [mul_comp, C_comp]
  linear_combination (C a * C b) * h I

/-- (★) for integer data mapped along `f : ℤ →+* S` is `L w(g x) = N w(x)` with `L = num D r_n`,
`N = den D(g x) B_k` over `ℤ[x]`. -/
lemma classSys_map_iff {S : Type*} [CommRing S] (f : ℤ →+* S) (rZ : ℕ → ℤ[X]) (numZ denZ DZ : ℤ[X]) (g : ℤ)
    (v : Incr k n → S[X]) :
    ClassSys (fun i => (rZ i).map f) n k (numZ.map f) (denZ.map f) (DZ.map f) (f g) v ↔
      ∀ I, (numZ * DZ * rZ n).map f * (v I).comp (C (f g) * X) =
        ∑ J, (denZ * DZ.comp (C g * X) * wedgePoly rZ n k I J).map f * v J := by
  have hW : ∀ I J, (wedgePoly rZ n k I J).map f = wedgePoly (fun i => (rZ i).map f) n k I J := fun I J => by
    have := congrFun (congrFun (wedgePoly_map (k := k) (n := n) (Polynomial.mapRingHom f) rZ) I) J
    simpa only [Matrix.map_apply, Polynomial.coe_mapRingHom] using this
  have hc : (DZ.comp (C g * X)).map f = (DZ.map f).comp (C (f g) * X) := by
    rw [Polynomial.map_comp, Polynomial.map_mul, map_C, map_X]
  unfold ClassSys
  refine forall_congr' fun I => ?_
  simp only [Polynomial.map_mul, hW, hc, Finset.mul_sum, mul_assoc]

/-- **S9 + S10: no rational solution.**  Integer data `rZ i, numZ, denZ, DZ ∈ ℤ[x]` and `g ∈ ℤ`; a prime `p`; a
point `x₀ ≠ 0` of `𝔽_p` with `ḡ⁰, …, ḡ^d` distinct and `r̄_n`, `num̄`, `D̄` nonzero at `x₀ ḡʲ` (`j ≤ d`); and the
witness matrix `𝕄` of the reduced data nonsingular.  Then every solution over `ℚ[x]` of degree `≤ d` of (★) is
zero. -/
theorem no_rat_solution_of_witness (p : ℕ) [Fact p.Prime] (g : ℤ) (rZ : ℕ → ℤ[X]) (numZ denZ DZ : ℤ[X])
    (x₀ : ZMod p) (hx₀ : x₀ ≠ 0)
    (hg : ∀ i j, i ≤ d → j ≤ d → (g : ZMod p) ^ i = (g : ZMod p) ^ j → i = j)
    (hr : ∀ j ≤ d, ((rZ n).map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (hnum : ∀ j ≤ d, (numZ.map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (hD : ∀ j ≤ d, (DZ.map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (hM : (witnessM (fun i => (rZ i).map (Int.castRingHom (ZMod p))) n k (numZ.map (Int.castRingHom (ZMod p)))
      (denZ.map (Int.castRingHom (ZMod p))) (DZ.map (Int.castRingHom (ZMod p))) (g : ZMod p) x₀ d).det ≠ 0)
    (w : Incr k n → ℚ[X]) (hdeg : ∀ I, (w I).natDegree ≤ d)
    (hsys : ClassSys (fun i => (rZ i).map (Int.castRingHom ℚ)) n k (numZ.map (Int.castRingHom ℚ))
      (denZ.map (Int.castRingHom ℚ)) (DZ.map (Int.castRingHom ℚ)) (g : ℚ) w) : w = 0 := by
  by_contra hw
  have hLN := (classSys_map_iff (Int.castRingHom ℚ) rZ numZ denZ DZ g w).1 hsys
  obtain ⟨wb, hwb, hdegb, hsysb⟩ := exists_modp_solution p g (numZ * DZ * rZ n)
    (Matrix.of fun I J => denZ * DZ.comp (C g * X) * wedgePoly rZ n k I J) d w hw hdeg (fun I => hLN I)
  have hb : ClassSys (fun i => (rZ i).map (Int.castRingHom (ZMod p))) n k (numZ.map (Int.castRingHom (ZMod p)))
      (denZ.map (Int.castRingHom (ZMod p))) (DZ.map (Int.castRingHom (ZMod p))) (g : ZMod p) wb := by
    exact (classSys_map_iff (Int.castRingHom (ZMod p)) rZ numZ denZ DZ g wb).2 fun I => hsysb I
  exact hwb (no_solution_of_witness hx₀ hg hr hnum hD hM wb hdegb hb)

/-- **S9 + S10, rank `m - 1`** (MINCERT's `resolved` classes): with a witness whose kernel is at most the line
`𝔽_p v₀` (e.g. `B 𝕄 = 1 - v₀ fᵀ`, `ker_le_span_of_mul_eq`), every solution `u` over `ℚ[x]` of degree `≤ d` of (★)
is a rational multiple of any nonzero one `w_R` (in use, the Plücker vector of the known factor `R`, scaled).  The
reduction argument: pick a coefficient `(I₀, t₀)` where the primitive multiple of `w_R` is prime to `p`, subtract
the multiple of `w_R` that kills it from `u`; a nonzero difference would reduce to a nonzero `𝔽_p`-solution with a
zero `(I₀, t₀)` coefficient, which is not a multiple of the reduced `w_R`. -/
theorem eq_smul_of_rat_witness (p : ℕ) [Fact p.Prime] (g : ℤ) (rZ : ℕ → ℤ[X]) (numZ denZ DZ : ℤ[X])
    (x₀ : ZMod p) (hx₀ : x₀ ≠ 0)
    (hg : ∀ i j, i ≤ d → j ≤ d → (g : ZMod p) ^ i = (g : ZMod p) ^ j → i = j)
    (hr : ∀ j ≤ d, ((rZ n).map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (hnum : ∀ j ≤ d, (numZ.map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (hD : ∀ j ≤ d, (DZ.map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (v₀ : Incr k n → ZMod p)
    (hker : ∀ v, witnessM (fun i => (rZ i).map (Int.castRingHom (ZMod p))) n k
      (numZ.map (Int.castRingHom (ZMod p))) (denZ.map (Int.castRingHom (ZMod p)))
      (DZ.map (Int.castRingHom (ZMod p))) (g : ZMod p) x₀ d *ᵥ v = 0 → ∃ c : ZMod p, v = c • v₀)
    (wR u : Incr k n → ℚ[X]) (hwR : wR ≠ 0) (hdegR : ∀ I, (wR I).natDegree ≤ d)
    (hdegu : ∀ I, (u I).natDegree ≤ d)
    (hsysR : ClassSys (fun i => (rZ i).map (Int.castRingHom ℚ)) n k (numZ.map (Int.castRingHom ℚ))
      (denZ.map (Int.castRingHom ℚ)) (DZ.map (Int.castRingHom ℚ)) (g : ℚ) wR)
    (hsysu : ClassSys (fun i => (rZ i).map (Int.castRingHom ℚ)) n k (numZ.map (Int.castRingHom ℚ))
      (denZ.map (Int.castRingHom ℚ)) (DZ.map (Int.castRingHom ℚ)) (g : ℚ) u) :
    ∃ c : ℚ, u = fun I => C c * wR I := by
  set N : Matrix (Incr k n) (Incr k n) ℤ[X] := Matrix.of fun I J => denZ * DZ.comp (C g * X) * wedgePoly rZ n k I J
  have hLNR := (classSys_map_iff (Int.castRingHom ℚ) rZ numZ denZ DZ g wR).1 hsysR
  have hLNu := (classSys_map_iff (Int.castRingHom ℚ) rZ numZ denZ DZ g u).1 hsysu
  obtain ⟨a, vR, -, hvR, hvRdeg, ⟨I₀, t₀, ht₀⟩, hredR⟩ :=
    exists_modp_multiple p g (numZ * DZ * rZ n) N d wR hwR hdegR (fun I => hLNR I)
  have hc₀ : (wR I₀).coeff t₀ ≠ 0 := by
    intro h0
    apply ht₀
    have h := congrArg (fun q => q.coeff t₀) (hvR I₀)
    simp only [coeff_map, coeff_C_mul, h0, mul_zero, eq_intCast, Int.cast_eq_zero] at h
    rw [h, Int.cast_zero]
  set c : ℚ := (u I₀).coeff t₀ / (wR I₀).coeff t₀
  set z : Incr k n → ℚ[X] := fun I => u I - C c * wR I
  have hzdeg : ∀ I, (z I).natDegree ≤ d := fun I =>
    (natDegree_sub_le _ _).trans (max_le (hdegu I) ((natDegree_C_mul_le _ _).trans (hdegR I)))
  have hLNz : ∀ I, (numZ * DZ * rZ n).map (Int.castRingHom ℚ) * (z I).comp (C (g : ℚ) * X) =
      ∑ J, (N I J).map (Int.castRingHom ℚ) * z J := by
    intro I
    have h1 := hLNu I
    have h2 := hLNR I
    rw [Int.coe_castRingHom] at h1 h2
    simp only [z, sub_comp, mul_comp, C_comp, mul_sub]
    rw [mul_left_comm, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [N, of_apply]
    ring
  by_contra hne
  have hz : z ≠ 0 := by
    intro hz0
    exact hne ⟨c, funext fun I => sub_eq_zero.1 (congrFun hz0 I)⟩
  obtain ⟨b, vz, -, hvz, hvzdeg, ⟨I₁, t₁, ht₁⟩, hredz⟩ :=
    exists_modp_multiple p g (numZ * DZ * rZ n) N d z hz hzdeg hLNz
  have hwb : (fun I => (vR I).map (Int.castRingHom (ZMod p))) ≠ 0 := by
    intro h
    apply ht₀
    have := congrArg (fun q => q.coeff t₀) (congrFun h I₀)
    simpa [coeff_map] using this
  have hsyswb := (classSys_map_iff (Int.castRingHom (ZMod p)) rZ numZ denZ DZ g
    (fun I => (vR I).map (Int.castRingHom (ZMod p)))).2 fun I => hredR I
  have hsysub := (classSys_map_iff (Int.castRingHom (ZMod p)) rZ numZ denZ DZ g
    (fun I => (vz I).map (Int.castRingHom (ZMod p)))).2 fun I => hredz I
  obtain ⟨μ, hμ⟩ := eq_smul_of_witness hx₀ hg hr hnum hD v₀ hker _ _ hwb
    (fun I => natDegree_map_le.trans (hvRdeg I)) (fun I => natDegree_map_le.trans (hvzdeg I)) hsyswb hsysub
  have hz0 : (vz I₀).coeff t₀ = 0 := by
    have h := congrArg (fun q => q.coeff t₀) (hvz I₀)
    simp only [coeff_map, coeff_C_mul, z, coeff_sub, c, div_mul_cancel₀ _ hc₀, sub_self, mul_zero, eq_intCast,
      Int.cast_eq_zero] at h
    exact h
  have hμ0 : μ = 0 := by
    have h := congrArg (fun q => q.coeff t₀) (congrFun hμ I₀)
    simp only [coeff_map, coeff_C_mul, hz0, map_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_right (by simpa using ht₀)
  apply ht₁
  have h := congrArg (fun q => q.coeff t₁) (congrFun hμ I₁)
  simp only [coeff_map, coeff_C_mul, hμ0, zero_mul] at h
  simpa using h

/-- **S3 → (★) in polynomial form.**  Let `P ∈ QWeyl K q` have exact coefficients `P.coeff i = ιQ q (r i)`
(`i ≤ n`), `p_n ≠ 0`, and let `w` over `K[x]` satisfy the rational-function form of (★) in the orientation of
`pl_hyper`: `(num / den) · D · σ(w_J) = σ(D) · ∑_I w_I det (DCurv.comp P n)_{I,J}`.  Then `w` solves (★) in polynomial
form (`ClassSys`). -/
theorem classSys_of_hyper {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (r : ℕ → K[X]) (P : QWeyl K q)
    (hPc : ∀ i ≤ n, P.coeff i = ιQ q (r i)) (hn : P.coeff n ≠ 0) (num den D : K[X]) (hden : den ≠ 0)
    (w : Incr k n → K[X])
    (h : ∀ J, ιQ q num / ιQ q den * ιQ q D * σF (ιQ q (w J)) =
      σF (ιQ q D) * ∑ I, ιQ q (w I) * ((DCurv.comp P n).submatrix I.1 J.1).det) :
    ClassSys r n k num den D q w := by
  have hσ : ∀ a : K[X], σF (ιQ q a) = ιQ q (a.comp (C q * X)) := fun a => by
    show (ofAdd 1 • ιQ q a : QRat K q) = _
    rw [smul_ιQ hq, pow_one]
  have hd : ιQ q den ≠ 0 := ιQ_ne_zero hden
  intro J
  apply ιQ_injective q
  simp only [map_mul, map_sum]
  rw [← hσ, ← hσ, ← hPc n le_rfl]
  have hB : ∀ I, ιQ q (wedgePoly r n k J I) = P.coeff n * ((DCurv.comp P n).submatrix I.1 J.1).det :=
    fun I => (lc_mul_det_comp (ιQ q) r P hPc hn I J).symm
  simp only [hB]
  calc ιQ q num * ιQ q D * P.coeff n * σF (ιQ q (w J))
      = ιQ q den * P.coeff n * (ιQ q num / ιQ q den * ιQ q D * σF (ιQ q (w J))) := by
        field_simp
    _ = ιQ q den * P.coeff n * (σF (ιQ q D) * ∑ I, ιQ q (w I) * ((DCurv.comp P n).submatrix I.1 J.1).det) := by
        rw [h J]
    _ = ιQ q den * σF (ιQ q D) * ∑ I, P.coeff n * ((DCurv.comp P n).submatrix I.1 J.1).det * ιQ q (w I) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring

/-- **The certificate form (S3 + S9 + S10), in the vocabulary of S8** (`HasPolySol`/`SysEq` of the S8 pilot, unfolded):
`P ∈ Dg g` with integer coefficients `P.coeff i = ιQ g (r_i)` (`= ιZx g (r_i)`, definitionally), a class with ratio
`c'' = num/den` and pole divisor `D` over `ℚ[x]`, integral rescalings `a num, a den, b D ∈ ℤ[x]`, and a rank witness
over `𝔽_p` for the rescaled data: then `(★)` has no nonzero solution over `ℚ[x]` of degree `≤ d`. -/
theorem not_polySol_of_witness (p : ℕ) [Fact p.Prime] (g : ℤ) (hg0 : (g : ℚ) ≠ 0) (P : Dg (g : ℚ))
    (rZ : ℕ → ℤ[X]) (hPc : ∀ i ≤ n, P.coeff i = ιQ (g : ℚ) ((rZ i).map (Int.castRingHom ℚ)))
    (hn : P.coeff n ≠ 0) (numQ denQ DQ : ℚ[X]) (hden : denQ ≠ 0)
    (numZ denZ DZ : ℤ[X]) (a b : ℚ) (hnumZ : numZ.map (Int.castRingHom ℚ) = C a * numQ)
    (hdenZ : denZ.map (Int.castRingHom ℚ) = C a * denQ) (hDZ : DZ.map (Int.castRingHom ℚ) = C b * DQ)
    (x₀ : ZMod p) (hx₀ : x₀ ≠ 0)
    (hg : ∀ i j, i ≤ d → j ≤ d → (g : ZMod p) ^ i = (g : ZMod p) ^ j → i = j)
    (hr : ∀ j ≤ d, ((rZ n).map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (hnum : ∀ j ≤ d, (numZ.map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (hD : ∀ j ≤ d, (DZ.map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (hM : (witnessM (fun i => (rZ i).map (Int.castRingHom (ZMod p))) n k (numZ.map (Int.castRingHom (ZMod p)))
      (denZ.map (Int.castRingHom (ZMod p))) (DZ.map (Int.castRingHom (ZMod p))) (g : ZMod p) x₀ d).det ≠ 0) :
    ¬ ∃ w : Incr k n → ℚ[X], w ≠ 0 ∧ (∀ I, ((w I).natDegree : ℤ) ≤ (d : ℤ)) ∧
      ∀ J, ιQ (g : ℚ) numQ / ιQ (g : ℚ) denQ * ιQ (g : ℚ) DQ * σF (ιQ (g : ℚ) (w J)) =
        σF (ιQ (g : ℚ) DQ) * ∑ I, ιQ (g : ℚ) (w I) * ((DCurv.comp P n).submatrix I.1 J.1).det := by
  rintro ⟨w, hw, hdeg, hsys⟩
  have h1 := classSys_of_hyper hg0 (fun i => (rZ i).map (Int.castRingHom ℚ)) P hPc hn numQ denQ DQ hden w hsys
  have h2 := classSys_scale a b h1
  rw [← hnumZ, ← hdenZ, ← hDZ] at h2
  exact hw (no_rat_solution_of_witness p g rZ numZ denZ DZ x₀ hx₀ hg hr hnum hD hM w
    (fun I => by exact_mod_cast hdeg I) h2)

/-- **The certificate form of a `resolved` class**: with `ker 𝕄 ⊆ 𝔽_p v₀`, any two solutions over `ℚ[x]` of degree
`≤ d` of `(★)` (in the form of S8), the first nonzero, are proportional. -/
theorem polySol_eq_smul_of_witness (p : ℕ) [Fact p.Prime] (g : ℤ) (hg0 : (g : ℚ) ≠ 0) (P : Dg (g : ℚ))
    (rZ : ℕ → ℤ[X]) (hPc : ∀ i ≤ n, P.coeff i = ιQ (g : ℚ) ((rZ i).map (Int.castRingHom ℚ)))
    (hn : P.coeff n ≠ 0) (numQ denQ DQ : ℚ[X]) (hden : denQ ≠ 0)
    (numZ denZ DZ : ℤ[X]) (a b : ℚ) (hnumZ : numZ.map (Int.castRingHom ℚ) = C a * numQ)
    (hdenZ : denZ.map (Int.castRingHom ℚ) = C a * denQ) (hDZ : DZ.map (Int.castRingHom ℚ) = C b * DQ)
    (x₀ : ZMod p) (hx₀ : x₀ ≠ 0)
    (hg : ∀ i j, i ≤ d → j ≤ d → (g : ZMod p) ^ i = (g : ZMod p) ^ j → i = j)
    (hr : ∀ j ≤ d, ((rZ n).map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (hnum : ∀ j ≤ d, (numZ.map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (hD : ∀ j ≤ d, (DZ.map (Int.castRingHom (ZMod p))).eval (x₀ * (g : ZMod p) ^ j) ≠ 0)
    (v₀ : Incr k n → ZMod p)
    (hker : ∀ v, witnessM (fun i => (rZ i).map (Int.castRingHom (ZMod p))) n k
      (numZ.map (Int.castRingHom (ZMod p))) (denZ.map (Int.castRingHom (ZMod p)))
      (DZ.map (Int.castRingHom (ZMod p))) (g : ZMod p) x₀ d *ᵥ v = 0 → ∃ c : ZMod p, v = c • v₀)
    (wR u : Incr k n → ℚ[X]) (hwR : wR ≠ 0) (hdegR : ∀ I, (wR I).natDegree ≤ d)
    (hdegu : ∀ I, (u I).natDegree ≤ d)
    (hsysR : ∀ J, ιQ (g : ℚ) numQ / ιQ (g : ℚ) denQ * ιQ (g : ℚ) DQ * σF (ιQ (g : ℚ) (wR J)) =
        σF (ιQ (g : ℚ) DQ) * ∑ I, ιQ (g : ℚ) (wR I) * ((DCurv.comp P n).submatrix I.1 J.1).det)
    (hsysu : ∀ J, ιQ (g : ℚ) numQ / ιQ (g : ℚ) denQ * ιQ (g : ℚ) DQ * σF (ιQ (g : ℚ) (u J)) =
        σF (ιQ (g : ℚ) DQ) * ∑ I, ιQ (g : ℚ) (u I) * ((DCurv.comp P n).submatrix I.1 J.1).det) :
    ∃ c : ℚ, u = fun I => C c * wR I := by
  have hR := classSys_scale a b
    (classSys_of_hyper hg0 (fun i => (rZ i).map (Int.castRingHom ℚ)) P hPc hn numQ denQ DQ hden wR hsysR)
  have hu := classSys_scale a b
    (classSys_of_hyper hg0 (fun i => (rZ i).map (Int.castRingHom ℚ)) P hPc hn numQ denQ DQ hden u hsysu)
  rw [← hnumZ, ← hdenZ, ← hDZ] at hR hu
  exact eq_smul_of_rat_witness p g rZ numZ denZ DZ x₀ hx₀ hg hr hnum hD v₀ hker wR u hwR hdegR hdegu hR hu

end Glue

end JonesRec.Ore.Sys
