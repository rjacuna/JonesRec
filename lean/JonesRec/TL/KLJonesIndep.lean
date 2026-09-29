import JonesRec.TL.Complete
import JonesRec.TL.KLJonesP

/-!
# The Kauffman–Lins invariants do not depend on the model

`matchCat δ` is the initial Temperley–Lieb category with loop value `δ` (`TL/Complete.lean`): for every `T` with
`T.δ = δ` there is a TL-functor `lift hT : matchCat δ → T`, and it keeps the closure (`Match.map_tr`).  Every
Kauffman–Lins invariant is the closure of a morphism built from the generators by composition, `wr`, sums and
scalars, divided by `Δ_n` and framing-corrected, so it has the same value in `T` as in `matchCat δ`.  No genericity
hypothesis, no dagger, no knot hypothesis: roots of unity and `δ = 0` are included.

* **Along any TL-functor** out of a category whose `Hom 0 0` is `K • id 0` (the hypothesis of
  `TLFun.map_tr_of_hom00`): `TLFun.klJones_eq` (three strands), `TLFun.klJonesM_eq` (`m` strands, `TL/Fun.lean`),
  `TLFun.klJonesP_eq` (plats).  The functor keeps the Jones–Wenzl idempotents (the loop values agree,
  `TLFun.δ_eq`), `wrn`, the casts `eqH`, the nested cups and caps, the cabled crossings and the cabled cups and caps
  of an insertion plan; these map lemmas are private to this file.
* **Model independence** (`Match.klJones_eq_match`, `Match.klJonesM_eq_match`, `Match.klJonesP_eq_match`): for
  every `T` with `T.δ = δ`, the invariant in `T` is the one in `matchCat δ`.  In the tensor model:
  `klJones_tensor_eq_match'`, `klJonesM_tensor_eq_match'`, `klJonesP_tensor_eq_match'`, for every `A ≠ 0`.
* **The engines, in any model, without a dagger** (`TLCat.jones_eq_klJones_any`, `TLCat.jonesM_eq_klJonesM_any`,
  `TLCat.jonesP_eq_klJonesP_any`): for every `T` with loop value `−(A² + A⁻²)`, the engine computes the invariant of
  `T` at the genericity of the matchings-model theorems (`[1], …, [30n + 8] ≠ 0`, `[1], …, [2(k + 1)n + 2] ≠ 0`,
  `[1], …, [2bn + 2] ≠ 0`).  The dagger of `jones_eq_klJones_of_qint` and its siblings is used once, in
  `matchCat δ` (`matchDagger`), and transported along `lift`.

**Sources.**  From this project: `TLFun`, `map_tr_of_hom00`, `map_JWf`, `map_fsh`, `map_Xab`, `map_cableM`,
`map_PoutM`, `klJonesM_eq` (`TL/Fun.lean`); `lift`, `matchCat_hom00` (`TL/Complete/Lift.lean`); `klJones`
(`TL/KLJones.lean`), `klJonesM` (`TL/KLJonesM.lean`), `klJonesP` and its cabled cups and caps (`TL/KLPlat.lean`,
`TL/Plat/Comb.lean`); the matchings-model engine theorems `jones_eq_klJones_match` (`TL/KLJonesModels.lean`),
`jonesM_eq_klJonesM_match`, `jonesP_eq_klJonesP_match` (`TL/KLJonesP.lean`).
-/

namespace JonesRec.TLC
universe u v

/-! ### Along a TL-functor -/

namespace TLFun
variable {K : Type*} [Field K] {T : TLCat.{u} K} {T' : TLCat.{v} K} (Φ : TLFun T T')

private theorem map_f (N m : ℕ) : Φ.F N N (T.f N m) = T'.f N m :=
  Φ.map_JWf _ _ Φ.δ_eq (fun i => Φ.map_e N i) m

private theorem map_ff (N a b : ℕ) : Φ.F N N (T.ff N a b) = T'.ff N a b := by
  show Φ.F N N (T.f N a * T.fsh N a b) = T'.f N a * T'.fsh N a b
  rw [Φ.map_mul, map_f, Φ.map_fsh]

private theorem map_wrn {a b : ℕ} : ∀ (j : ℕ) (x : T.Hom a b), Φ.F (a + j) (b + j) (T.wrn j x) = T'.wrn j (Φ.F a b x)
  | 0, _ => rfl
  | j + 1, x => by
    show Φ.F _ _ (T.wr (T.wrn j x)) = T'.wr (T'.wrn j (Φ.F a b x))
    rw [Φ.map_wr, map_wrn j x]

private theorem map_eqH {a b : ℕ} (h : a = b) : Φ.F a b (T.eqH h) = T'.eqH h := by
  subst h; exact Φ.map_id a

private theorem map_cupsG (C q : ℕ) (hq : q ≤ C) : ∀ m, Φ.F C (C + 2 * m) (T.cupsG C q m) = T'.cupsG C q m
  | 0 => Φ.map_id C
  | m + 1 => by
    show Φ.F _ _ (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)) =
      T'.comp (T'.cup (C + 2 * m) (q + m)) (T'.cupsG C q m)
    rw [Φ.map_comp, Φ.map_cup _ _ (by omega), map_cupsG C q hq m]

private theorem map_capsG (C q : ℕ) (hq : q ≤ C) : ∀ m, Φ.F (C + 2 * m) C (T.capsG C q m) = T'.capsG C q m
  | 0 => Φ.map_id C
  | m + 1 => by
    show Φ.F _ _ (T.comp (T.capsG C q m) (T.cap (C + 2 * m) (q + m))) =
      T'.comp (T'.capsG C q m) (T'.cap (C + 2 * m) (q + m))
    rw [Φ.map_comp, Φ.map_cap _ _ (by omega), map_capsG C q hq m]

private theorem map_cupE (n P : ℕ) : Φ.F _ _ (T.cupE n P) = T'.cupE n P := by
  unfold TLCat.cupE
  rw [Φ.map_comp, map_eqH, map_cupsG Φ P P le_rfl]

private theorem map_insCap (n m : ℕ) : ∀ j, Φ.F _ _ (T.insCap n m j) = T'.insCap n m j
  | 0 => by
    have h := Φ.map_comp (T.capsG (TLCat.tgtN n m) (TLCat.tgtN n m) n)
      (T.eqH (by omega : TLCat.tgtN n m + n + n = TLCat.tgtN n m + 2 * n))
    rw [map_eqH, map_capsG Φ _ _ le_rfl] at h
    exact h
  | j + 1 => (map_wrn Φ n (T.insCap n m j)).trans (congrArg (T'.wrn n) (map_insCap n m j))

private theorem map_insCK (n m : ℕ) : ∀ L, Φ.F _ _ (T.insCK n m L) = T'.insCK n m L
  | 0 => map_cupE Φ n _
  | L + 1 => by
    unfold TLCat.insCK
    split_ifs
    · exact map_cupE Φ n _
    · exact (map_wrn Φ n (T.insCK n m L)).trans (congrArg (T'.wrn n) (map_insCK n m L))

private theorem map_insCapK (n m : ℕ) : ∀ L, Φ.F _ _ (T.insCapK n m L) = T'.insCapK n m L
  | 0 => map_insCap Φ n 0 0
  | L + 1 => by
    unfold TLCat.insCapK
    split_ifs
    · exact map_insCap Φ n _ 0
    · exact (map_wrn Φ n (T.insCapK n m L)).trans (congrArg (T'.wrn n) (map_insCapK n m L))

private theorem map_cupsOfK (n : ℕ) : ∀ (plan : List ℕ) (L : ℕ), Φ.F _ _ (T.cupsOfK n plan L) = T'.cupsOfK n plan L
  | [], 0 => Φ.map_id 0
  | [], _ + 1 => map_zero _
  | _ :: _, 0 => map_zero _
  | _ :: _, 1 => map_zero _
  | m :: plan, L + 2 => by
    show Φ.F _ _ (T.comp (T.insCK n m L) (T.cupsOfK n plan L)) = T'.comp (T'.insCK n m L) (T'.cupsOfK n plan L)
    rw [Φ.map_comp, map_insCK, map_cupsOfK n plan L]

private theorem map_capsOfK (n : ℕ) : ∀ (plan : List ℕ) (L : ℕ), Φ.F _ _ (T.capsOfK n plan L) = T'.capsOfK n plan L
  | [], 0 => Φ.map_id 0
  | [], _ + 1 => map_zero _
  | _ :: _, 0 => map_zero _
  | _ :: _, 1 => map_zero _
  | m :: plan, L + 2 => by
    show Φ.F _ _ (T.comp (T.capsOfK n plan L) (T.insCapK n m L)) =
      T'.comp (T'.capsOfK n plan L) (T'.insCapK n m L)
    rw [Φ.map_comp, map_insCapK, map_capsOfK n plan L]

private theorem map_PoutC (n : ℕ) : ∀ L, Φ.F _ _ (T.PoutC n L) = T'.PoutC n L
  | 0 => Φ.map_one _
  | L + 1 => by
    have h := Φ.map_mul (T.wrn n (T.PoutC n L)) (T.fsh (TLCat.tgtN n L + n) (TLCat.tgtN n L) n)
    rw [map_wrn, map_PoutC n L, Φ.map_fsh] at h
    exact h

private theorem map_cableK (A : K) (n L : ℕ) : ∀ w, Φ.F _ _ (T.cableK A n L w) = T'.cableK A n L w
  | [] => Φ.map_one _
  | l :: w => by
    rw [TLCat.cableK, TLCat.cableK, Φ.map_mul, map_cableK A n L w]
    unfold TLCat.crossK; rw [Φ.map_Xab]

private theorem map_Pout (x n : ℕ) : Φ.F _ _ (T.Pout x n) = T'.Pout x n := by
  unfold TLCat.Pout
  rw [Φ.map_mul, map_wrn, map_ff, Φ.map_fsh]

private theorem map_cable (A : K) (n : ℕ) : ∀ w, Φ.F _ _ (T.cable A n w) = T'.cable A n w
  | [] => Φ.map_one _
  | l :: w => by
    rw [TLCat.cable, TLCat.cable, Φ.map_mul, map_cable A n w]
    unfold TLCat.cross; rw [Φ.map_Xab]

/-- **Model independence of `klJones`** (three strands) along a TL-functor out of a category whose `Hom 0 0` is
`K • id 0`: no genericity hypothesis. -/
theorem klJones_eq (Φ : TLFun T T') (h0 : ∀ x : T.Hom 0 0, x = T.tr 0 x • T.id 0) (A : K) (n : ℕ) (w : List ℤ) :
    T'.klJones A n w = T.klJones A n w := by
  unfold TLCat.klJones
  rw [← Φ.map_tr_of_hom00 h0, Φ.map_mul, map_Pout, map_cable, Φ.δ_eq]

/-- **Model independence of `klJonesP`** (plats) along a TL-functor out of a category whose `Hom 0 0` is
`K • id 0`: no genericity hypothesis. -/
theorem klJonesP_eq (Φ : TLFun T T') (h0 : ∀ x : T.Hom 0 0, x = T.tr 0 x • T.id 0) (A : K) (n : ℕ) (P : Engine.Plat) :
    T'.klJonesP A n P = T.klJonesP A n P := by
  unfold TLCat.klJonesP TLCat.platBracket TLCat.platBracketPlan
  rw [← Φ.map_tr_of_hom00 h0, Φ.map_comp, Φ.map_comp, Φ.map_mul, Φ.map_mul, map_PoutC, map_cableK, map_capsOfK,
    map_cupsOfK, Φ.δ_eq]

end TLFun

/-! ### Model independence -/

namespace Match
variable {K : Type*} [Field K] {T : TLCat.{u} K} {δ : K}

/-- **`klJones` is the same in every model**: for every `T` with loop value `δ`, the three-strand Kauffman–Lins
value in `T` is the one in `matchCat δ`.  No genericity, no dagger. -/
theorem klJones_eq_match (hT : T.δ = δ) (A : K) (n : ℕ) (w : List ℤ) :
    T.klJones A n w = (matchCat δ).klJones A n w :=
  (lift hT).klJones_eq (matchCat_hom00 δ) A n w

/-- **`klJonesM` is the same in every model** (`m` strands, any word, knot or link). -/
theorem klJonesM_eq_match (hT : T.δ = δ) (A : K) (n k : ℕ) (w : List ℤ) :
    T.klJonesM A n k w = (matchCat δ).klJonesM A n k w :=
  (lift hT).klJonesM_eq (matchCat_hom00 δ) A n k w

/-- **`klJonesP` is the same in every model** (any plat data). -/
theorem klJonesP_eq_match (hT : T.δ = δ) (A : K) (n : ℕ) (P : Engine.Plat) :
    T.klJonesP A n P = (matchCat δ).klJonesP A n P :=
  (lift hT).klJonesP_eq (matchCat_hom00 δ) A n P

end Match

section Tensor
variable {K : Type*} [Field K]

/-- **The tensor model, three strands**: `klJones` agrees with the matchings model for every `A ≠ 0`. -/
theorem klJones_tensor_eq_match' (A : K) (hA : A ≠ 0) (n : ℕ) (w : List ℤ) :
    (Tensor.tensorCat A hA).klJones A n w = (Match.matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJones A n w :=
  Match.klJones_eq_match (Tensor.tensorCat_δ A hA) A n w

/-- **The tensor model, `m` strands**: `klJonesM` agrees with the matchings model for every `A ≠ 0`, every word. -/
theorem klJonesM_tensor_eq_match' (A : K) (hA : A ≠ 0) (n k : ℕ) (w : List ℤ) :
    (Tensor.tensorCat A hA).klJonesM A n k w =
      (Match.matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesM A n k w :=
  Match.klJonesM_eq_match (Tensor.tensorCat_δ A hA) A n k w

/-- **The tensor model, plats**: `klJonesP` agrees with the matchings model for every `A ≠ 0`. -/
theorem klJonesP_tensor_eq_match' (A : K) (hA : A ≠ 0) (n : ℕ) (P : Engine.Plat) :
    (Tensor.tensorCat A hA).klJonesP A n P = (Match.matchCat (-(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))).klJonesP A n P :=
  Match.klJonesP_eq_match (Tensor.tensorCat_δ A hA) A n P

end Tensor

/-! ### The engines in any model, without a dagger -/

namespace TLCat
variable {K : Type*} [Field K] (T : TLCat.{u} K)
open Engine.Plat

/-- **The 3-strand engine in any model.**  For every Temperley–Lieb category `T` with loop value `−(A² + A⁻²)`
(no dagger), where `[1], …, [30n + 8] ≠ 0`, `Engine.jones A w n = T.klJones A n w`. -/
theorem jones_eq_klJones_any [DecidableEq K] (A : K) (hA : A ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n : ℕ) (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0) (w : List ℤ) :
    Engine.jones A w n = T.klJones A n w := by
  rw [Match.klJones_eq_match hδA]
  exact jones_eq_klJones_match A hA n hq w

/-- **The plat engine on a Markov closure, in any model.**  For every `T` with loop value `−(A² + A⁻²)` (no dagger),
every word `w` on `k + 1` strands and every colour `n`, where `[1], …, [2(k + 1)n + 2] ≠ 0`,
`EngineP.jones A (Plat.ofBraid (k + 1) w) n = T.klJonesM A n k w`. -/
theorem jonesM_eq_klJonesM_any (A : K) (hA : A ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (k : ℕ)
    (w : List ℤ) (hv : Valid k w) (n : ℕ) (hq : ∀ j, 1 ≤ j → j ≤ 2 * (k + 1) * n + 2 → Engine.qint A j ≠ 0) :
    EngineP.jones A (ofBraid (k + 1) w) n = T.klJonesM A n k w := by
  rw [Match.klJonesM_eq_match hδA]
  exact jonesM_eq_klJonesM_match A hA k w hv n hq

/-- **The plat engine in any model.**  For every `T` with loop value `−(A² + A⁻²)` (no dagger), every plat `P` on
`2b` strands and every colour `n`, where `[1], …, [2bn + 2] ≠ 0`, `EngineP.jones A P n = T.klJonesP A n P`. -/
theorem jonesP_eq_klJonesP_any (A : K) (hA : A ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (P : Engine.Plat) (hP : IsPlat P) (n : ℕ) (hq : ∀ k, 1 ≤ k → k ≤ 2 * P.b * n + 2 → Engine.qint A k ≠ 0) :
    EngineP.jones A P n = T.klJonesP A n P := by
  rw [Match.klJonesP_eq_match hδA]
  exact jonesP_eq_klJonesP_match A hA P hP n hq

end TLCat

/-! ### Sanity: characteristic 2, `A = 1`, `δ = 0` -/

/-- In characteristic `2` at `A = 1` the loop value is `0`, and the tensor model still has the matchings-model
values, with no side condition. -/
example (n k : ℕ) (w : List ℤ) :
    (Tensor.tensorCat (1 : ZMod 2) one_ne_zero).klJonesM 1 n k w = (Match.matchCat (0 : ZMod 2)).klJonesM 1 n k w :=
  Match.klJonesM_eq_match (by show Tensor.loopVal (1 : ZMod 2) = 0; rw [Tensor.loopVal, inv_one, one_pow]; decide)
    1 n k w

end JonesRec.TLC

#print axioms JonesRec.TLC.TLFun.klJones_eq
#print axioms JonesRec.TLC.TLFun.klJonesP_eq
#print axioms JonesRec.TLC.Match.klJones_eq_match
#print axioms JonesRec.TLC.Match.klJonesM_eq_match
#print axioms JonesRec.TLC.Match.klJonesP_eq_match
#print axioms JonesRec.TLC.klJones_tensor_eq_match'
#print axioms JonesRec.TLC.klJonesM_tensor_eq_match'
#print axioms JonesRec.TLC.klJonesP_tensor_eq_match'
#print axioms JonesRec.TLC.TLCat.jones_eq_klJones_any
#print axioms JonesRec.TLC.TLCat.jonesM_eq_klJonesM_any
#print axioms JonesRec.TLC.TLCat.jonesP_eq_klJonesP_any
