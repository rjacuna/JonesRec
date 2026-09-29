import JonesRec.Recon.CutOpen
import JonesRec.Recon.MatchAug

/-!
# Base change: the cabled braid and its cut over a commutative ring

The engine computes the coloured Jones value in the matching model `matchCat δ` over a field `K`, where an
`(n, m)`-morphism is a finitely supported `K`-combination of noncrossing diagrams (`NCDiag n m →₀ K`) and stacking
is `compD admissible_nc δ`: the product of two diagrams is their concatenation `dcomp`, weighted by `δ ^ nloops`
for the closed loops it creates.  The stacking formula makes sense over any commutative ring.  This file redoes the diagram computation
over an arbitrary commutative ring `R` (to be `ℤ[A^±]` in `Integrality.lean`) and proves that a ring homomorphism
`φ : R →+* K` carries it, coefficient by coefficient, onto the engine's computation over `K`.  This is step 6 of the
integrality argument: the identity coefficient of the cut cable is computed once over `ℤ[A^±]` and then evaluated.

* **Stacking.**  `compR d` is the `R`-bilinear stacking with loop value `d`, defined on singles by
  `compR d (single x a) (single y b) = single (dcomp x y) (a * b * d ^ nloops x y)` (`compR_single`).
* **Base change.**  `bc φ` applies `φ` to every coefficient (`Finsupp.mapRange`).  It commutes with stacking:
  `bc φ (compR d X Y) = compD admissible_nc (φ d) (bc φ X) (bc φ Y)` (`bc_compR`), by bilinearity
  (`Finsupp.induction_linear` twice) and `compD_single`; `matchCat_comp_eq` says this is the composition of
  `matchCat (φ d)`.
* **Mirror of the TL constructions.**  `oneR`, `cupR`, `capR`, `wrR` (add a strand), `eR` (cup–cap), the crossing
  `XR B B' = B • 1 + B' • e`, the block crossings `sOverR`, `XabR`, the cable crossing `crossR u n l`, the cabled
  braid `cableR u n w`, the partial closures `pcR`, `pcIterR` and the cut `cutR n` are defined over `R` by the same
  recursions as their `TLCat` counterparts (`TLCat.X`, `TLCat.sOver`, `TLCat.Xab`, `TLCat.cross`, `TLCat.cable`,
  and `pc`, `pcIter`, `cut` of `CutOpen.lean`).
* **Transport.**  If `φ d = δ` and `u : Rˣ`, every mirror maps to its counterpart in `matchCat δ` at the parameter
  `φ u`: `bc_oneR`, `bc_cupR`, `bc_capR`, `bc_wrR`, `bc_eR`, `bc_XR`, `bc_sOverR`, `bc_XabR`, `bc_crossR`,
  `bc_cableR`, `bc_pcR`, `bc_pcIterR`, `bc_cutR`.  The inverse parameter is handled by `map_units_inv`, so the
  crossings `u • 1 + u⁻¹ • e` go to `φ u • 1 + (φ u)⁻¹ • e`.
* **Identity coefficient.**  `idCoeff δ (bc φ x) = φ (x id)` (`idCoeff_bc`), so the augmentation of the cut cable
  in `matchCat δ` (`MatchAug.lean`) is the image of one element of `R`.

Mathlib supplies `Finsupp.lsum`, `LinearMap.toSpanSingleton`, `Finsupp.mapRange.addMonoidHom`,
`Finsupp.mapDomain`, `Finsupp.induction_linear` and `eq_inv_of_mul_eq_one_left`; the matching model (`matchCat`,
`compD`, `compD_single`, `wrD_single`, `cupD_of_le`, `capD_of_le`, `nloops`, `dcomp`) is the project's own, and
everything in this file is new.  Headlines: `bc_compR`, `bc_cableR`, `bc_cutR`; also `compR`, `cableR`, `cutR`,
`idCoeff_bc`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match

/-! ### Base change of stacking -/
section Base
variable {R : Type*} [CommRing R] {K : Type*} [Field K]

/-- Stacking of non-crossing diagrams with coefficients in a commutative ring, loop value `d`. -/
noncomputable def compR (d : R) {n m k : ℕ} :
    (NCDiag m k →₀ R) →ₗ[R] (NCDiag n m →₀ R) →ₗ[R] (NCDiag n k →₀ R) :=
  Finsupp.lsum R fun x => LinearMap.toSpanSingleton R _
    (Finsupp.lsum R fun y => d ^ nloops x.1 y.1 • Finsupp.lsingle (dcomp admissible_nc x y))

theorem compR_single (d : R) {n m k : ℕ} (x : NCDiag m k) (y : NCDiag n m) (a b : R) :
    compR d (Finsupp.single x a) (Finsupp.single y b) =
      Finsupp.single (dcomp admissible_nc x y) (a * b * d ^ nloops x.1 y.1) := by
  simp only [compR, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
    Finsupp.lsingle_apply, Finsupp.smul_single]
  congr 1
  simp only [smul_eq_mul]; ring

/-- Coefficientwise ring homomorphism. -/
noncomputable def bc {K : Type*} [Field K] (φ : R →+* K) {n m : ℕ} : (NCDiag n m →₀ R) →+ (NCDiag n m →₀ K) :=
  Finsupp.mapRange.addMonoidHom φ.toAddMonoidHom

theorem bc_single {K : Type*} [Field K] (φ : R →+* K) {n m : ℕ} (x : NCDiag n m) (a : R) :
    bc φ (Finsupp.single x a) = Finsupp.single x (φ a) := by
  simp [bc]

/-- **Stacking commutes with base change** (`compD` is the composition of `matchCat`). -/
theorem bc_compR {K : Type*} [Field K] (φ : R →+* K) (d : R) {n m k : ℕ}
    (X : NCDiag m k →₀ R) (Y : NCDiag n m →₀ R) :
    bc φ (compR d X Y) = compD admissible_nc (φ d) (bc φ X) (bc φ Y) := by
  induction X using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']
  | single x a =>
    induction Y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add Y Y' hY hY' => simp only [map_add, hY, hY']
    | single y b => rw [compR_single, bc_single, bc_single, bc_single, compD_single, map_mul, map_mul, map_pow]

/-- Composition in `matchCat δ` is `compD admissible_nc δ`, by definition. -/
theorem matchCat_comp_eq (δ : K) {n m k : ℕ} (x : (matchCat δ).Hom m k) (y : (matchCat δ).Hom n m) :
    (matchCat δ).comp x y = compD admissible_nc δ x y := rfl

end Base

section Mirror
variable {R : Type*} [CommRing R] (d : R)

/-- The identity diagram, over `R`. -/
noncomputable def oneR (n : ℕ) : NCDiag n n →₀ R := Finsupp.single (did admissible_nc n) 1
/-- The cup at position `i` over `R` (`0` if `i > n`), mirroring `TLCat.cup`. -/
noncomputable def cupR (n i : ℕ) : NCDiag n (n + 2) →₀ R :=
  if h : i ≤ n then Finsupp.single ⟨cupP n i, admissible_nc.cup n i h⟩ 1 else 0
/-- The cap at position `i` over `R` (`0` if `i > n`), mirroring `TLCat.cap`. -/
noncomputable def capR (n i : ℕ) : NCDiag (n + 2) n →₀ R :=
  if h : i ≤ n then Finsupp.single ⟨capP n i, admissible_nc.cap n i h⟩ 1 else 0
/-- Add a strand on the right, over `R`, mirroring `TLCat.wr`. -/
noncomputable def wrR {n m : ℕ} (Z : NCDiag n m →₀ R) : NCDiag (n + 1) (m + 1) →₀ R :=
  Finsupp.mapDomain (dwr admissible_nc) Z

/-- The generator `e_i` as a cup–cap composite over `R`, mirroring `TLCat.e`. -/
noncomputable def eR : ∀ n : ℕ, ℕ → (NCDiag n n →₀ R)
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, i => if 1 ≤ i ∧ i ≤ n + 1 then compR d (cupR n (i - 1)) (capR n (i - 1)) else 0

/-- The elementary crossing `B·1 + B'·e_i`. -/
noncomputable def XR (B B' : R) (n i : ℕ) : NCDiag n n →₀ R := B • oneR n + B' • eR d n i

/-- A strand passing over `b` strands, mirroring `TLCat.sOver`. -/
noncomputable def sOverR (B B' : R) (n k : ℕ) : ℕ → (NCDiag n n →₀ R)
  | 0 => oneR n
  | b + 1 => compR d (XR d B B' n (k + b + 1)) (sOverR B B' n k b)

/-- The block crossing of `a` strands over `b`, mirroring `TLCat.Xab`. -/
noncomputable def XabR (B B' : R) (n k : ℕ) : ℕ → ℕ → (NCDiag n n →₀ R)
  | 0, _ => oneR n
  | a + 1, b => compR d (XabR B B' n k a b) (sOverR d B B' n (k + a) b)

/-- The `n`-cabled crossing of one letter `l`, over `R`, mirroring `TLCat.cross`. -/
noncomputable def crossR (u : Rˣ) (n : ℕ) (l : ℤ) : NCDiag (n + n + n) (n + n + n) →₀ R :=
  XabR d (↑(if 0 < l then u else u⁻¹)) (↑(if 0 < l then u⁻¹ else u)) (n + n + n)
    (if l.natAbs = 2 then n else 0) n n

/-- The `n`-cabled 3-braid of a word over `R`, mirroring `TLCat.cable`. -/
noncomputable def cableR (u : Rˣ) (n : ℕ) : List ℤ → (NCDiag (n + n + n) (n + n + n) →₀ R)
  | [] => oneR _
  | l :: w => compR d (cableR u n w) (crossR d u n l)

/-- Close the last strand, over `R` (mirrors `pc` of `CutOpen.lean`). -/
noncomputable def pcR {m : ℕ} (Z : NCDiag (m + 1) (m + 1) →₀ R) : NCDiag m m →₀ R :=
  compR d (capR m m) (compR d (wrR Z) (cupR m m))

/-- Close the last `k` strands, over `R` (mirrors `pcIter`). -/
noncomputable def pcIterR {m : ℕ} : ∀ k, (NCDiag (m + k) (m + k) →₀ R) → (NCDiag m m →₀ R)
  | 0, Z => Z
  | k + 1, Z => pcIterR k (pcR d Z)

/-- Close the last `2n` of `3n` strands, over `R` (mirrors `cut`). -/
noncomputable def cutR (n : ℕ) (C : NCDiag (n + n + n) (n + n + n) →₀ R) : NCDiag n n →₀ R :=
  pcIterR d (m := n) n (pcIterR d (m := n + n) n C)

end Mirror

section BC
variable {R : Type*} [CommRing R] {K : Type*} [Field K] (φ : R →+* K) (d : R) (δ : K) (hd : φ d = δ)
include hd

theorem bc_compR' {n m k : ℕ} (X : NCDiag m k →₀ R) (Y : NCDiag n m →₀ R) :
    bc φ (compR d X Y) = (matchCat δ).comp (bc φ X) (bc φ Y) := by
  rw [bc_compR, hd]; rfl

omit hd in
theorem bc_oneR (n : ℕ) : bc φ (oneR n) = (1 : (matchCat δ).End n) := by
  rw [oneR, bc_single, map_one]; rfl

omit hd in
theorem bc_cupR (n i : ℕ) : bc φ (cupR n i) = (matchCat δ).cup n i := by
  unfold cupR; split_ifs with h
  · rw [bc_single, map_one]; exact (cupD_of_le admissible_nc n i h).symm
  · rw [map_zero]; show _ = cupD admissible_nc n i; simp [cupD, h]

omit hd in
theorem bc_capR (n i : ℕ) : bc φ (capR n i) = (matchCat δ).cap n i := by
  unfold capR; split_ifs with h
  · rw [bc_single, map_one]; exact (capD_of_le admissible_nc n i h).symm
  · rw [map_zero]; show _ = capD admissible_nc n i; simp [capD, h]

omit hd in
theorem bc_wrR {n m : ℕ} (Z : NCDiag n m →₀ R) : bc φ (wrR Z) = (matchCat δ).wr (bc φ Z) := by
  induction Z using Finsupp.induction_linear with
  | zero => simp only [wrR, Finsupp.mapDomain_zero, map_zero]; exact ((matchCat δ).wr_zero n m).symm
  | add Z Z' hZ hZ' =>
    rw [wrR, Finsupp.mapDomain_add, map_add, ← wrR, ← wrR, hZ, hZ', map_add]
    exact ((matchCat δ).wr_add _ _).symm
  | single z a =>
    rw [wrR, Finsupp.mapDomain_single, bc_single, bc_single]
    exact (wrD_single admissible_nc z (φ a)).symm

theorem bc_eR (n i : ℕ) : bc φ (eR d n i) = (matchCat δ).e n i := by
  match n with
  | 0 => exact map_zero _
  | 1 => exact map_zero _
  | n + 2 =>
    simp only [eR, TLCat.e]
    split_ifs
    · rw [bc_compR' φ d δ hd, bc_cupR, bc_capR]
    · exact map_zero _

omit hd in
theorem map_units_inv (v : Rˣ) : φ ↑v⁻¹ = (φ ↑v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])

omit hd in
theorem bc_smul {n m : ℕ} (r : R) (x : NCDiag n m →₀ R) : bc φ (r • x) = φ r • bc φ x := by
  ext z; simp [bc]

theorem bc_XR (v : Rˣ) (n i : ℕ) :
    bc φ (XR d (↑v) (↑v⁻¹) n i) = (matchCat δ).X (φ ↑v) n i := by
  unfold XR TLCat.X
  rw [map_add, bc_smul, bc_smul, bc_oneR, bc_eR φ d δ hd, map_units_inv]
  rfl

theorem bc_sOverR (v : Rˣ) (n k : ℕ) : ∀ b,
    bc φ (sOverR d (↑v) (↑v⁻¹) n k b) = (matchCat δ).sOver (φ ↑v) n k b
  | 0 => bc_oneR φ δ n
  | b + 1 => by
    rw [sOverR, bc_compR' φ d δ hd, bc_XR φ d δ hd, bc_sOverR v n k b]; rfl

theorem bc_XabR (v : Rˣ) (n k b : ℕ) : ∀ a,
    bc φ (XabR d (↑v) (↑v⁻¹) n k a b) = (matchCat δ).Xab (φ ↑v) n k a b
  | 0 => bc_oneR φ δ n
  | a + 1 => by
    rw [XabR, bc_compR' φ d δ hd, bc_XabR v n k b a, bc_sOverR φ d δ hd]; rfl

theorem bc_crossR (u : Rˣ) (n : ℕ) (l : ℤ) :
    bc φ (crossR d u n l) = (matchCat δ).cross (φ ↑u) n l := by
  unfold crossR TLCat.cross
  by_cases hl : 0 < l
  · simp only [hl, if_true]; exact bc_XabR φ d δ hd u _ _ _ _
  · simp only [hl, if_false]
    rw [show (↑u : R) = ↑(u⁻¹)⁻¹ by simp, bc_XabR φ d δ hd u⁻¹]
    rw [map_units_inv, inv_inv]

/-- **The cabled braid commutes with base change.** -/
theorem bc_cableR (u : Rˣ) (n : ℕ) : ∀ w,
    bc φ (cableR d u n w) = (matchCat δ).cable (φ ↑u) n w
  | [] => bc_oneR φ δ _
  | l :: w => by rw [cableR, bc_compR' φ d δ hd, bc_cableR u n w, bc_crossR φ d δ hd]; rfl

theorem bc_pcR {m : ℕ} (Z : NCDiag (m + 1) (m + 1) →₀ R) : bc φ (pcR d Z) = pc (matchCat δ) (bc φ Z) := by
  rw [pcR, bc_compR' φ d δ hd, bc_compR' φ d δ hd, bc_capR, bc_wrR, bc_cupR]; rfl

theorem bc_pcIterR {m : ℕ} : ∀ k (Z : NCDiag (m + k) (m + k) →₀ R),
    bc φ (pcIterR d k Z) = pcIter (matchCat δ) k (bc φ Z)
  | 0, Z => rfl
  | k + 1, Z => by rw [pcIterR, bc_pcIterR k, bc_pcR φ d δ hd]; rfl

/-- **The cut commutes with base change.** -/
theorem bc_cutR (n : ℕ) (C : NCDiag (n + n + n) (n + n + n) →₀ R) :
    bc φ (cutR d n C) = cut (matchCat δ) n (bc φ C) := by
  rw [cutR, bc_pcIterR φ d δ hd, bc_pcIterR φ d δ hd]; rfl

omit hd in
/-- The identity coefficient of a base change is the image of the identity coefficient. -/
theorem idCoeff_bc {n : ℕ} (x : NCDiag n n →₀ R) : idCoeff δ (bc φ x) = φ (x (did admissible_nc n)) := by
  simp [idCoeff, bc]

end BC
end JonesRec.Recon

#print axioms JonesRec.Recon.compR_single
#print axioms JonesRec.Recon.bc_compR
#print axioms JonesRec.Recon.bc_cableR
#print axioms JonesRec.Recon.bc_cutR
#print axioms JonesRec.Recon.idCoeff_bc
