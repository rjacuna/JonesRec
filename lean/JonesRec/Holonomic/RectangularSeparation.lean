import JonesRec.Holonomic.MultiShiftGenerating
import Mathlib.Data.Nat.Digits.Lemmas

/-! An explicit Kronecker map for rectangular internal shifts. No search
for an unspecified separating generating weight is needed. -/
namespace JonesRec.Holonomic.RectangularSeparation
open Polynomial
noncomputable section

def weight (r L : ℕ) : (Fin r → ℤ) →+ ℤ :=
  (Polynomial.evalRingHom (L+1 : ℤ)).toAddMonoidHom.comp (ofFn r).toAddMonoidHom

theorem weight_eq_digits (r L : ℕ) (k : Fin r → Fin L) :
    weight r L (fun i => (k i).val) =
      (Nat.ofDigits (L+1) (List.ofFn (fun i => (k i).val)) : ℕ) := by
  simp only [weight,AddMonoidHom.comp_apply,RingHom.toAddMonoidHom_eq_coe,
    LinearMap.toAddMonoidHom_coe,Polynomial.coe_evalRingHom,ofFn_eq_sum_monomial,
    eval_sum,eval_monomial]
  rw [Nat.ofDigits_eq_sum_mapIdx]
  have hm : (List.ofFn (fun i => (k i).val)).mapIdx (fun i a => a*(L+1)^i) =
      List.ofFn (fun i => (k i).val*(L+1)^i.val) := by
    apply List.ext_getElem <;> simp
  rw [hm]
  simp [List.sum_ofFn,mul_comm]

theorem injective (r L : ℕ) (hL : 0 < L) :
    Function.Injective (fun k : Fin r → Fin L => weight r L (fun i => (k i).val)) := by
  intro k l h
  change weight r L (fun i => (k i).val) = weight r L (fun i => (l i).val) at h
  rw [weight_eq_digits,weight_eq_digits] at h
  have hd : Nat.ofDigits (L+1) (List.ofFn (fun i => (k i).val)) =
      Nat.ofDigits (L+1) (List.ofFn (fun i => (l i).val)) := by exact_mod_cast h
  have he := Nat.ofDigits_inj_of_len_eq (by omega : 1 < L+1)
    (by simp : (List.ofFn (fun i => (k i).val)).length = (List.ofFn (fun i => (l i).val)).length)
    (by intro d hd; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd; exact Nat.lt_succ_of_lt (k i).isLt)
    (by intro d hd; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd; exact Nat.lt_succ_of_lt (l i).isLt) hd
  have hf : (fun i => (k i).val) = (fun i => (l i).val) := List.ofFn_inj.mp he
  funext i
  exact Fin.ext (congrFun hf i)

end
end JonesRec.Holonomic.RectangularSeparation
#print axioms JonesRec.Holonomic.RectangularSeparation.injective
