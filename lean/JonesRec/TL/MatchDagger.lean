import JonesRec.TL.Match
import JonesRec.TL.Dagger

/-!
# The dagger of the matchings model

The mirror `dual p` of a diagram (top and bottom swapped) extends linearly to a `TLCat.Dagger` on the diagram
category `diagCat hS δ` of any admissible family closed under the mirror (`diagDagger`), and in particular on the
non-crossing matchings model (`matchDagger`, via `IsNC.dual`). The two partition-level facts that were missing
from `Match/` are `dual_wrP` (the mirror commutes with adding a strand on the right) and `ncl_dual` (the mirror
has the same closure).
-/

namespace JonesRec
namespace TLC
namespace Match

/-- `wrπ` commutes with the mirror. -/
theorem wrπ_swap (n m : ℕ) (u : Fin (m + 1) ⊕ Fin (n + 1)) :
    wrπ n m (Sum.swap u) = Sum.map Sum.swap id (wrπ m n u) := by
  rcases u with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [Sum.swap_inl, Sum.swap_inr, wrπ] <;> split_ifs <;> rfl

/-- The mirror commutes with adding a strand on the right. -/
theorem dual_wrP {n m : ℕ} (p : Part (Fin n) (Fin m)) : dual (wrP p) = wrP (dual p) := by
  rw [dual, wrP, wrP, dual, addPt_comap Sum.swap p]
  ext u w
  simp only [Setoid.comap_rel, wrπ_swap]

/-- The mirror has the same closure (`closer` is `swap`-invariant). -/
theorem ncl_dual {n : ℕ} (p : Part (Fin n) (Fin n)) : ncl (dual p) = ncl p := by
  have hc : (closer (Fin n)).comap (Equiv.sumComm (Fin n) (Fin n)) = closer (Fin n) := by
    ext u w; rcases u with _ | _ <;> rcases w with _ | _ <;> exact Iff.rfl
  have h : dual p ⊔ closer (Fin n) = (p ⊔ closer (Fin n)).comap (Equiv.sumComm (Fin n) (Fin n)) := by
    rw [comap_sup_of_bij, hc]; rfl
  rw [ncl, ncl, h, card_comap_surj _ (Equiv.sumComm _ _).surjective]

variable {K : Type*} [Field K]

section dagger
variable {S : ∀ n m : ℕ, Part (Fin n) (Fin m) → Prop} (hS : Admissible S)
  (hSd : ∀ {n m : ℕ} {p : Part (Fin n) (Fin m)}, S n m p → S m n (dual p))

/-- The mirror of a diagram of the family. -/
def ddual {n m : ℕ} (x : Diag S n m) : Diag S m n := ⟨dual x.1, hSd x.2⟩

theorem ddual_ddual {n m : ℕ} (x : Diag S n m) : ddual hSd (ddual hSd x) = x :=
  Subtype.ext (dual_dual x.1)

theorem ddual_dcomp {n m k : ℕ} (x : Diag S m k) (y : Diag S n m) :
    ddual hSd (dcomp hS x y) = dcomp hS (ddual hSd y) (ddual hSd x) :=
  Subtype.ext (dual_comp x.1 y.1)

theorem ddual_dwr {n m : ℕ} (x : Diag S n m) : ddual hSd (dwr hS x) = dwr hS (ddual hSd x) :=
  Subtype.ext (dual_wrP x.1)

theorem lmapDomain_ddual_single {n m : ℕ} (x : Diag S n m) (a : K) :
    Finsupp.lmapDomain K K (ddual hSd) (Finsupp.single x a) = Finsupp.single (ddual hSd x) a := by
  simp [Finsupp.mapDomain_single]

/-- **The dagger of a dual-closed diagram category**: `Finsupp.lmapDomain` of the mirror. -/
noncomputable def diagDagger (δ : K) : TLCat.Dagger (diagCat hS δ) where
  dag := Finsupp.lmapDomain K K (ddual hSd)
  dag_comp := by
    intro n m k X Y
    show Finsupp.lmapDomain K K (ddual hSd) (compD hS δ X Y) =
      compD hS δ (Finsupp.lmapDomain K K (ddual hSd) Y) (Finsupp.lmapDomain K K (ddual hSd) X)
    induction X using Finsupp.induction_linear with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']
    | single x a =>
      induction Y using Finsupp.induction_linear with
      | zero => simp
      | add Y Y' hY hY' => simp only [map_add, LinearMap.add_apply, hY, hY']
      | single y b =>
        rw [compD_single, lmapDomain_ddual_single, lmapDomain_ddual_single, lmapDomain_ddual_single,
          compD_single, ddual_dcomp]
        congr 1
        simp only [ddual, nloops_dual]
        ring
  dag_id := by
    intro n
    show Finsupp.lmapDomain K K (ddual hSd) (Finsupp.single (did hS n) 1) = Finsupp.single (did hS n) 1
    rw [lmapDomain_ddual_single]
    congr 1
    exact Subtype.ext (dual_idP n)
  dag_wr := by
    intro n m X
    show Finsupp.lmapDomain K K (ddual hSd) (wrD hS X) = wrD hS (Finsupp.lmapDomain K K (ddual hSd) X)
    induction X using Finsupp.induction_linear with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, hX, hX']
    | single x a =>
      rw [wrD_single, lmapDomain_ddual_single, lmapDomain_ddual_single, wrD_single, ddual_dwr]
  dag_cup := by
    intro n i hi
    show Finsupp.lmapDomain K K (ddual hSd) (cupD hS n i) = capD hS n i
    rw [cupD_of_le hS n i hi, capD_of_le hS n i hi, lmapDomain_ddual_single]
    congr 1
    exact Subtype.ext (dual_cupP n i)
  dag_dag := by
    intro n m X
    show Finsupp.lmapDomain K K (ddual hSd) (Finsupp.lmapDomain K K (ddual hSd) X) = X
    induction X using Finsupp.induction_linear with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, hX, hX']
    | single x a => rw [lmapDomain_ddual_single, lmapDomain_ddual_single, ddual_ddual]
  tr_dag := by
    intro n X
    show trD δ n (Finsupp.lmapDomain K K (ddual hSd) X) = trD δ n X
    induction X using Finsupp.induction_linear with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, hX, hX']
    | single x a => rw [lmapDomain_ddual_single, trD_single, trD_single, ddual, ncl_dual]

end dagger

/-- **The matchings model has the dagger** (non-crossing is mirror-closed: `IsNC.dual`). -/
noncomputable def matchDagger (δ : K) : TLCat.Dagger (matchCat δ) :=
  diagDagger admissible_nc (fun {_ _ _} h => IsNC.dual h) δ

end Match
end TLC
end JonesRec

#print axioms JonesRec.TLC.Match.dual_wrP
#print axioms JonesRec.TLC.Match.ncl_dual
#print axioms JonesRec.TLC.Match.diagDagger
#print axioms JonesRec.TLC.Match.matchDagger
