import JonesRec.Engine.Plat.KernelReplay
import Mathlib.Data.List.Basic

/-! Tabulated list replay avoids recomputing the preceding braid state for
every path through the word. The existing path and local coefficient
definitions are retained, with a proved equality of final closures. -/
namespace JonesRec.Engine.Plat
variable {K : Type*} [Field K]

def listTab (S : List (List ℕ)) (V : List ℕ → K) : List (List ℕ × K) :=
  S.map fun p => (p, V p)

def listLook (t : List (List ℕ × K)) (p : List ℕ) : K :=
  (t.lookup p).getD 0

theorem listLook_tab (S : List (List ℕ)) (V : List ℕ → K) (p : List ℕ) :
    listLook (listTab S V) p = if p ∈ S then V p else 0 := by
  by_cases hp : p ∈ S
  · simp only [listLook, listTab, List.lookup_graph V hp, Option.getD_some, if_pos hp]
  · have hn : (listTab S V).lookup p = none := by
      apply List.lookup_eq_none_iff.mpr
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have hpa : p ≠ a := fun h => hp (h.symm ▸ ha)
      simpa using hpa
    simp only [listLook, hn, Option.getD_none, if_neg hp]

theorem letterPlain_listTab (A : K) (n : ℕ) (S : List (List ℕ))
    (V : List ℕ → K) (l : ℤ) :
    letterPlain A n S (listLook (listTab S V)) l = letterPlain A n S V l := by
  funext p
  unfold letterPlain
  congr 1
  apply List.map_congr_left
  intro y _
  rw [listLook_tab]
  split <;> simp_all

def stepList (A : K) (n : ℕ) (S : List (List ℕ))
    (t : List (List ℕ × K)) (l : ℤ) : List (List ℕ × K) :=
  listTab S (letterPlain A n S (listLook t) l)

theorem stepList_tab (A : K) (n : ℕ) (S : List (List ℕ))
    (V : List ℕ → K) (l : ℤ) :
    stepList A n S (listTab S V) l = listTab S (letterPlain A n S V l) := by
  rw [stepList, letterPlain_listTab]

theorem foldl_stepList (A : K) (n : ℕ) (S : List (List ℕ)) :
    ∀ (w : List ℤ) (V : List ℕ → K),
      w.foldl (stepList A n S) (listTab S V) =
        listTab S (w.foldl (letterPlain A n S) V)
  | [], _ => rfl
  | l :: w, V => by
    rw [List.foldl_cons, List.foldl_cons, stepList_tab, foldl_stepList A n S w]

def closureList (A : K) (n L : ℕ) (bot top : List ℕ) (w : List ℤ) : K :=
  let S := paths n L
  let t := w.foldl (stepList A n S) (listTab S (cupVec A n bot))
  (S.map fun p => cupVec A n top p * metric A n L p * listLook t p).sum

theorem closureP_list (A : K) (n L : ℕ) (bot top : List ℕ) (w : List ℤ) :
    closureP A n L bot top w = closureList A n L bot top w := by
  rw [closureP_plain]
  dsimp only [closureList]
  rw [foldl_stepList]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [listLook_tab, if_pos hp]

end JonesRec.Engine.Plat
#print axioms JonesRec.Engine.Plat.closureP_list
