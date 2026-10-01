import JonesRec.Holonomic.FixedListSum
import JonesRec.Holonomic.PlatWordFlat

/-! Outer plat labels and word histories as fixed integer coordinates.
The coordinate counts depend only on the presentation. -/
namespace JonesRec.Holonomic.PlatOuterLattice
open JonesRec.Engine JonesRec.Engine.Plat PlatProperSource FixedListSum
noncomputable section
variable {K : Type*} [Field K]

abbrev intAdm (a b c : ℤ) : Prop :=
  (a+b+c)%2=0 ∧ a≤b+c ∧ b≤a+c ∧ c≤a+b

theorem intAdm_nat (a b c : ℕ) :
    intAdm a b c ↔ JonesRec.TLC.TLCat.Adm a b c := by
  unfold intAdm JonesRec.TLC.TLCat.Adm
  omega

/-- Only affine equalities, inequalities and parity conditions occur. -/
abbrev pathGuard (n L : ℕ) (p : Fin (L+1) → ℤ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ p ⟨0,by omega⟩ = 0 ∧
    (∀ i : Fin L, intAdm (p i.castSucc) n (p i.succ)) ∧ p ⟨L,by omega⟩ = 0

theorem decode_lab {m : ℕ} (p : Fin m → ℤ) (j : Fin m) :
    lab (decode p) j.val = (p j).toNat := by
  simp [lab, decode, List.getD_eq_getElem?_getD, j.isLt]

theorem pathGuard_iff (n L : ℕ) (p : Fin (L+1) → ℤ) :
    pathGuard n L p ↔ (∀ i, 0 ≤ p i) ∧ decode p ∈ paths n L := by
  rw [mem_paths]
  unfold pathGuard AP
  simp only [decode_length, true_and]
  constructor
  · rintro ⟨hp,h0,ha,hL⟩
    refine ⟨hp, ?_, ?_, ?_⟩
    · rw [decode_lab p ⟨0,by omega⟩, h0]; rfl
    · intro m hm
      have h := ha ⟨m,hm⟩
      rw [decode_lab p ⟨m,by omega⟩, decode_lab p ⟨m+1,by omega⟩]
      apply (intAdm_nat _ _ _).mp
      simp only [Int.toNat_of_nonneg (hp _)]
      convert h using 1 <;> congr 1
    · rw [decode_lab p ⟨L,by omega⟩, hL]; rfl
  · rintro ⟨hp,h0,ha,hL⟩
    refine ⟨hp, ?_, ?_, ?_⟩
    · rw [decode_lab p ⟨0,by omega⟩] at h0
      have := hp ⟨0,by omega⟩
      omega
    · intro i
      have h := (intAdm_nat _ _ _).mpr (ha i.val i.isLt)
      rw [decode_lab p ⟨i.val,by omega⟩, decode_lab p ⟨i.val+1,by omega⟩] at h
      simp only [Int.toNat_of_nonneg (hp _)] at h
      convert h using 1 <;> congr 1
    · rw [decode_lab p ⟨L,by omega⟩] at hL
      have := hp ⟨L,by omega⟩
      omega

/-- A word-history domain: two admissible triples at each letter. -/
def historyGuard (n : ℕ) : List ℤ → List ℕ → List ℕ → Prop
  | [], _, h => h = []
  | _::_, _, [] => False
  | l::w, p, y::h =>
      JonesRec.TLC.TLCat.Adm (lab p (l.natAbs-1)) n y ∧
      JonesRec.TLC.TLCat.Adm y n (lab p (l.natAbs+1)) ∧
      historyGuard n w (p.set l.natAbs y) h

local instance (n : ℕ) (w : List ℤ) (p h : List ℕ) : Decidable (historyGuard n w p h) :=
  Classical.propDecidable _

theorem historyGuard_iff (n : ℕ) (w : List ℤ) (p h : List ℕ) :
    historyGuard n w p h ↔ h ∈ histories n w p := by
  induction w generalizing p h with
  | nil => simp [historyGuard, histories]
  | cons l w ih =>
    cases h with
    | nil => simp [historyGuard, histories]
    | cons y h =>
      simp only [historyGuard, histories, List.mem_flatMap, List.mem_map,
        List.cons.injEq, exists_eq_right_right, mem_chY]
      rw [← ih]
      tauto

theorem histories_nodup (n : ℕ) (w : List ℤ) (p : List ℕ) :
    (histories n w p).Nodup := by
  induction w generalizing p with
  | nil => simp [histories]
  | cons l w ih =>
    simp only [histories]
    rw [List.nodup_flatMap]
    refine ⟨fun y _ => (ih _).map (fun a b h => by simpa using h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (chY_nodup _ _ _)
    intro a b _ _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨q, -, rfl⟩ ⟨q', -, h⟩
    exact hab (List.cons_eq_cons.1 h).1.symm

theorem paths_sum_eq_lattice (n L : ℕ) (f : List ℕ → K) :
    ((paths n L).map f).sum =
      ∑ᶠ p : Fin (L+1) → ℤ, if pathGuard n L p then f (decode p) else 0 := by
  rw [sum_eq_finsum (paths n L) f (paths_nodup n L)
    (fun p hp => ((mem_paths n L p).mp hp).1)]
  apply finsum_congr
  intro p
  simp only [term, pathGuard_iff]

theorem histories_sum_eq_lattice (n : ℕ) (w : List ℤ) (p : List ℕ) (f : List ℕ → K) :
    ((histories n w p).map f).sum =
      ∑ᶠ h : Fin w.length → ℤ,
        if (∀ i, 0 ≤ h i) ∧ historyGuard n w p (decode h) then f (decode h) else 0 := by
  rw [sum_eq_finsum (histories n w p) f (histories_nodup n w p)
    (fun h hh => histories_length n w p h hh)]
  apply finsum_congr
  intro h
  simp only [term, historyGuard_iff]

/-- Integer-only history constraints. All list operations select or replace
fixed coordinates determined by the braid word. -/
def historyGuardZ (n : ℤ) : List ℤ → List ℤ → List ℤ → Prop
  | [], _, h => h = []
  | _::_, _, [] => False
  | l::w, p, y::h =>
      intAdm (p.getD (l.natAbs-1) 0) n y ∧
      intAdm y n (p.getD (l.natAbs+1) 0) ∧
      historyGuardZ n w (p.set l.natAbs y) h

local instance (n : ℤ) (w p h : List ℤ) : Decidable (historyGuardZ n w p h) :=
  Classical.propDecidable _

theorem historyGuardZ_cast (n : ℕ) (w : List ℤ) (p h : List ℕ) :
    historyGuardZ n w (p.map Int.ofNat) (h.map Int.ofNat) ↔ historyGuard n w p h := by
  induction w generalizing p h with
  | nil => simp [historyGuardZ, historyGuard]
  | cons l w ih =>
    cases h with
    | nil => simp [historyGuardZ, historyGuard]
    | cons y h =>
      simp only [List.map_cons, historyGuardZ, historyGuard]
      rw [← List.map_set, ih]
      change (intAdm ((p.map Int.ofNat).getD (l.natAbs-1) (Int.ofNat 0)) n y ∧
        intAdm y n ((p.map Int.ofNat).getD (l.natAbs+1) (Int.ofNat 0)) ∧ _) ↔ _
      rw [List.getD_map, List.getD_map]
      change (intAdm (↑(lab p (l.natAbs-1))) n y ∧
        intAdm y n (↑(lab p (l.natAbs+1))) ∧ _) ↔ _
      rw [intAdm_nat, intAdm_nat]

theorem decode_cast {m : ℕ} (x : Fin m → ℤ) (hx : ∀ i, 0 ≤ x i) :
    (decode x).map Int.ofNat = List.ofFn x := by
  simp only [decode, List.map_ofFn]
  congr 1
  funext i
  exact Int.toNat_of_nonneg (hx i)

theorem historyGuardZ_decode {a b : ℕ} (n : ℕ) (w : List ℤ)
    (p : Fin a → ℤ) (h : Fin b → ℤ) (hp : ∀ i, 0 ≤ p i) (hh : ∀ i, 0 ≤ h i) :
    historyGuardZ n w (List.ofFn p) (List.ofFn h) ↔
      historyGuard n w (decode p) (decode h) := by
  rw [← decode_cast p hp, ← decode_cast h hh, historyGuardZ_cast]

theorem path_lattice_finiteSupport (n L : ℕ) (f : List ℕ → K) :
    Function.HasFiniteSupport (fun p : Fin (L+1) → ℤ =>
      if pathGuard n L p then f (decode p) else 0) := by
  have he : (fun p : Fin (L+1) → ℤ => if pathGuard n L p then f (decode p) else 0) =
      term (paths n L) f := by
    funext p
    simp only [term, pathGuard_iff]
  rw [he]
  exact term_finiteSupport _ _

theorem history_lattice_finiteSupport {a : ℕ} (n : ℕ) (w : List ℤ)
    (p : Fin a → ℤ) (hp : ∀ i, 0 ≤ p i) (f : List ℕ → K) :
    Function.HasFiniteSupport (fun h : Fin w.length → ℤ =>
      if (∀ i, 0 ≤ h i) ∧ historyGuardZ n w (List.ofFn p) (List.ofFn h)
      then f (decode h) else 0) := by
  have he : (fun h : Fin w.length → ℤ =>
      if (∀ i, 0 ≤ h i) ∧ historyGuardZ n w (List.ofFn p) (List.ofFn h)
      then f (decode h) else 0) = term (histories n w (decode p)) f := by
    funext h
    by_cases hh : ∀ i, 0 ≤ h i
    · simp only [term, hh, historyGuardZ_decode n w p h hp hh, historyGuard_iff]
    · simp only [term, hh, false_and, if_false]
  rw [he]
  exact term_finiteSupport _ _

def closureWeight (A : K) (P : Engine.Plat) (n : ℕ) (p h : List ℕ) : K :=
  cupProduct A n (cupPlan (2*P.b) P.top) p * metric A n (2*P.b) p *
  cupProduct A n (cupPlan (2*P.b) P.bot) (historyEnd P.word.reverse p h) *
  historyFactor A n P.word.reverse p h

/-- The actual closure source, with fixed outer integer coordinate arities.
No bound on the color or assumption about a recurrence is required. -/
theorem closure_eq_lattice [DecidableEq K] (A : K) (P : Engine.Plat) (n : ℕ) :
    JonesRec.Ore.PlatSource.closureSum A P n =
      ∑ᶠ p : Fin (2*P.b+1) → ℤ,
        if pathGuard n (2*P.b) p then
          (∑ᶠ h : Fin P.word.reverse.length → ℤ,
            if (∀ i, 0 ≤ h i) ∧ historyGuard n P.word.reverse (decode p) (decode h)
            then closureWeight A P n (decode p) (decode h) else 0)
        else 0 := by
  rw [← closureHistory_eq]
  unfold closureHistory
  rw [paths_sum_eq_lattice]
  apply finsum_congr
  intro p
  split_ifs
  · exact histories_sum_eq_lattice n P.word.reverse (decode p) (closureWeight A P n (decode p))
  · rfl

/-- Both outer domains now use integer-only affine/parity constraints. -/
theorem closure_eq_affine_lattice [DecidableEq K] (A : K) (P : Engine.Plat) (n : ℕ) :
    JonesRec.Ore.PlatSource.closureSum A P n =
      ∑ᶠ p : Fin (2*P.b+1) → ℤ,
        if pathGuard n (2*P.b) p then
          (∑ᶠ h : Fin P.word.reverse.length → ℤ,
            if (∀ i, 0 ≤ h i) ∧ historyGuardZ n P.word.reverse (List.ofFn p) (List.ofFn h)
            then closureWeight A P n (decode p) (decode h) else 0)
        else 0 := by
  rw [closure_eq_lattice]
  apply finsum_congr
  intro p
  by_cases hp : pathGuard n (2*P.b) p
  · simp only [if_pos hp]
    apply finsum_congr
    intro h
    by_cases hh : ∀ i, 0 ≤ h i
    · simp only [hh, historyGuardZ_decode n P.word.reverse p h hp.1 hh]
    · simp only [hh, false_and, if_false]
  · simp only [if_neg hp]

#print axioms path_lattice_finiteSupport
#print axioms history_lattice_finiteSupport
#print axioms closure_eq_affine_lattice
#print axioms historyGuardZ_cast
#print axioms closure_eq_lattice
#print axioms pathGuard_iff
#print axioms paths_sum_eq_lattice
#print axioms histories_sum_eq_lattice
end
end JonesRec.Holonomic.PlatOuterLattice
