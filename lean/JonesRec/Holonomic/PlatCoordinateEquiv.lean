import JonesRec.Holonomic.PlatGlobalSource

/-! Fixed lattice coordinates for the actual plat source. The equivalence
is constructed from concatenating finite tuples, preserving sums and support.
Every original slot is an affine coordinate projection on the flat lattice. -/
namespace JonesRec.Holonomic.PlatCoordinateEquiv
open Engine.Plat PlatGlobalSource
noncomputable section

abbrev topSize (P : Engine.Plat) := (cupPlan (2*P.b) P.top).length
abbrev botSize (P : Engine.Plat) := (cupPlan (2*P.b) P.bot).length
abbrev wordSize (P : Engine.Plat) := P.word.reverse.length

def appendEquiv (a b : ℕ) : (Index a × Index b) ≃ Index (a+b) where
  toFun p := Fin.addCases p.1 p.2
  invFun x := (fun i => x (i.castAdd b),fun i => x (i.natAdd a))
  left_inv p := by ext i <;> simp
  right_inv x := by funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

def tripleEquiv (a : ℕ) : (Fin a → ℤ × ℤ × ℤ) ≃ Index (a+(a+a)) :=
  (show (Fin a → ℤ × ℤ × ℤ) ≃ Index a × Index a × Index a from
    { toFun := fun x => (fun i => (x i).1,fun i => (x i).2.1,fun i => (x i).2.2)
      invFun := fun p i => (p.1 i,p.2.1 i,p.2.2 i)
      left_inv := fun x => rfl
      right_inv := fun p => rfl }).trans
    ((Equiv.prodCongr (Equiv.refl _) (appendEquiv a a)).trans (appendEquiv a (a+a)))

abbrev rawSize (P : Engine.Plat) :=
  (2*P.b+1)+(wordSize P+(topSize P+(botSize P+(wordSize P+(wordSize P+wordSize P)))))

def rawEquiv (P : Engine.Plat) : Coordinates P ≃ Index (rawSize P) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _)
      ((Equiv.prodCongr (Equiv.refl _) (tripleEquiv (wordSize P))).trans
        (appendEquiv (botSize P) (wordSize P+(wordSize P+wordSize P))))).trans
      (appendEquiv (topSize P) (botSize P+(wordSize P+(wordSize P+wordSize P))))))).trans
    (Equiv.prodCongr (Equiv.refl _)
      (appendEquiv (wordSize P) (topSize P+(botSize P+(wordSize P+(wordSize P+wordSize P))))))).trans
    (appendEquiv (2*P.b+1) (wordSize P+(topSize P+(botSize P+(wordSize P+(wordSize P+wordSize P))))))

theorem rawSize_eq (P : Engine.Plat) : rawSize P = coordinateCount P := by
  simp only [rawSize, coordinateCount, topSize, botSize, wordSize]
  omega

def equiv (P : Engine.Plat) : Coordinates P ≃ Index (coordinateCount P) :=
  (rawEquiv P).trans ((finCongr (rawSize_eq P)).arrowCongr (Equiv.refl ℤ))

inductive Slot (P : Engine.Plat)
  | path : Fin (2*P.b+1) → Slot P
  | history : Fin (wordSize P) → Slot P
  | top : Fin (topSize P) → Slot P
  | bot : Fin (botSize P) → Slot P
  | first : Fin (wordSize P) → Slot P
  | second : Fin (wordSize P) → Slot P
  | third : Fin (wordSize P) → Slot P

def rawSlot (P : Engine.Plat) : Slot P → Fin (rawSize P)
  | .path i => i.castAdd _
  | .history i => (i.castAdd _).natAdd (2*P.b+1)
  | .top i => ((i.castAdd _).natAdd (wordSize P)).natAdd (2*P.b+1)
  | .bot i => (((i.castAdd _).natAdd (topSize P)).natAdd (wordSize P)).natAdd (2*P.b+1)
  | .first i => ((((i.castAdd _).natAdd (botSize P)).natAdd (topSize P)).natAdd
      (wordSize P)).natAdd (2*P.b+1)
  | .second i => (((((i.castAdd (wordSize P)).natAdd (wordSize P)).natAdd
      (botSize P)).natAdd (topSize P)).natAdd (wordSize P)).natAdd (2*P.b+1)
  | .third i => (((((i.natAdd (wordSize P)).natAdd (wordSize P)).natAdd
      (botSize P)).natAdd (topSize P)).natAdd (wordSize P)).natAdd (2*P.b+1)

def slot (P : Engine.Plat) (s : Slot P) : Fin (coordinateCount P) :=
  Fin.cast (rawSize_eq P) (rawSlot P s)

def lookup (P : Engine.Plat) (c : Coordinates P) : Slot P → ℤ
  | .path i => c.1 i
  | .history i => c.2.1 i
  | .top i => c.2.2.1 i
  | .bot i => c.2.2.2.1 i
  | .first i => (c.2.2.2.2 i).1
  | .second i => (c.2.2.2.2 i).2.1
  | .third i => (c.2.2.2.2 i).2.2

theorem raw_lookup (P : Engine.Plat) (c : Coordinates P) (s : Slot P) :
    lookup P c s = rawEquiv P c (rawSlot P s) := by
  cases s <;> simp [lookup, rawEquiv, rawSlot, appendEquiv, tripleEquiv]
  rename_i i
  have he : i.addNat (wordSize P) = i.natAdd (wordSize P) := by
    apply Fin.ext
    simp only [Fin.val_addNat, Fin.val_natAdd]
    omega
  rw [he]
  exact (Fin.addCases_right (motive := fun _ => ℤ)
    (left := fun j => (c.2.2.2.2 j).2.1)
    (right := fun j => (c.2.2.2.2 j).2.2) i).symm

theorem lookup_flat (P : Engine.Plat) (x : Index (coordinateCount P)) (s : Slot P) :
    lookup P ((equiv P).symm x) s = x (slot P s) := by
  rw [raw_lookup]
  simp [equiv, slot, Equiv.arrowCongr]

/-- Each path/history/cup/Racah slot is literally an affine projection. -/
def selector (P : Engine.Plat) (s : Slot P) : AffineIndex (coordinateCount P) :=
  ⟨0,fun j => if j = slot P s then 1 else 0⟩

theorem selector_eval (P : Engine.Plat) (s : Slot P) (x : Index (coordinateCount P)) :
    (selector P s).eval x = lookup P ((equiv P).symm x) s := by
  classical
  rw [lookup_flat]
  simp [selector, AffineIndex.eval, AffineIndex.linear]

def selectorLift (P : Engine.Plat) (s : Slot P) : AffineIndex (coordinateCount P+1) :=
  ⟨0,fun j => if j = (slot P s).succ then 1 else 0⟩

theorem selectorLift_eval (P : Engine.Plat) (s : Slot P)
    (n : ℤ) (k : Index (coordinateCount P)) :
    (selectorLift P s).eval (Fin.cons n k) = lookup P ((equiv P).symm k) s := by
  classical
  rw [lookup_flat]
  simp [selectorLift, AffineIndex.eval, AffineIndex.linear]

/-- Reindex the actual Jones source, with a lattice dimension fixed by P. -/
def jonesSource {K : Type*} [Field K] (A : K) (P : Engine.Plat) (n : ℕ) :
    Index (coordinateCount P) → K :=
  fun x => PlatGlobalSource.jonesSource A P n ((equiv P).symm x)

theorem jonesSource_finiteSupport {K : Type*} [Field K] (A : K)
    (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0) (P : Engine.Plat) (n : ℕ) :
    Function.HasFiniteSupport (jonesSource A P n) :=
  Function.HasFiniteSupport.fun_comp_of_injective (g := (equiv P).symm)
    (equiv P).symm.injective (PlatGlobalSource.jonesSource_finiteSupport A hq P n)

theorem jones_eq_source {K : Type*} [Field K] [DecidableEq K] (A : K)
    (hq : ∀ m : ℕ, QSeries.qn (A^2) (m+1) ≠ 0) (P : Engine.Plat) (n : ℕ) :
    JonesRec.Ore.PlatSource.jonesSum A P n =
      ∑ᶠ x : Index (coordinateCount P), jonesSource A P n x := by
  rw [PlatGlobalSource.jones_eq_source A hq P n]
  exact (finsum_comp_equiv (equiv P).symm).symm

end
end JonesRec.Holonomic.PlatCoordinateEquiv

#print axioms JonesRec.Holonomic.PlatCoordinateEquiv.equiv
#print axioms JonesRec.Holonomic.PlatCoordinateEquiv.jones_eq_source
