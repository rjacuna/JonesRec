import JonesRec.Skein.HalfTwistMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Small row-convention readout bridge. Composition order is reversed
relative to endomorphism composition, exactly as in the existing TL engine.
No basis independence, sampled matrix agreement or geometric seam premise
is needed to transport an exact matrix identity to actual tree inputs. -/
namespace JonesRec.Skein
open Matrix
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι]

def LoopRowAction (f : Module.End K V) (R : Matrix ι ι K) (w : ι → V) : Prop :=
  ∀ i, f (w i) = ∑ j, R i j • w j

theorem LoopRowAction.comp {f g : Module.End K V} {R S : Matrix ι ι K} {w : ι → V}
    (hf : LoopRowAction f R w) (hg : LoopRowAction g S w) :
    LoopRowAction (f.comp g) (S * R) w := by
  dsimp only [LoopRowAction] at hf hg ⊢
  intro i
  rw [LinearMap.comp_apply, hg i, map_sum]
  simp only [map_smul, hf,
    Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm (f := fun a b : ι => (S i a * R a b) • w b)

theorem LoopRowAction.sub {f g : Module.End K V} {R S : Matrix ι ι K} {w : ι → V}
    (hf : LoopRowAction f R w) (hg : LoopRowAction g S w) :
    LoopRowAction (f - g) (R - S) w := by
  intro i
  simp only [LinearMap.sub_apply, hf i, hg i, Matrix.sub_apply, sub_smul,
    Finset.sum_sub_distrib]

theorem LoopRowAction.smul {f : Module.End K V} {R : Matrix ι ι K} {w : ι → V}
    (hf : LoopRowAction f R w) (c : K) : LoopRowAction (c • f) (c • R) w := by
  intro i
  simp only [LinearMap.smul_apply, hf i, Matrix.smul_apply, smul_eq_mul,
    Finset.smul_sum, smul_smul]

theorem LoopRowAction.id (w : ι → V) : LoopRowAction (LinearMap.id : Module.End K V) 1 w := by
  intro i
  simp only [LinearMap.id_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem LoopRowAction.diagonal (f : Module.End K V) (d : ι → K) (w : ι → V)
    (hf : ∀ i, f (w i) = d i • w i) : LoopRowAction f (Matrix.diagonal d) w := by
  intro i
  simp only [hf i, Matrix.diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem LoopRowAction.eq_on {f g : Module.End K V} {R S : Matrix ι ι K} {w : ι → V}
    (hf : LoopRowAction f R w) (hg : LoopRowAction g S w) (hRS : R = S) :
    ∀ i, f (w i) = g (w i) := by
  intro i
  rw [hf i, hg i, hRS]

theorem halfTwist_map_readout {d : ℕ} (w : Fin d → V)
    (Cp Cm X Y : Module.End K V) (t x : Fin d → K) (v m : K)
    (hCp : LoopRowAction Cp (diagonal t) w)
    (hCm : LoopRowAction Cm (diagonal (fun i => (t i)⁻¹)) w)
    (hX : LoopRowAction X (diagonal x) w)
    (R : Matrix (Fin d) (Fin d) K) (hY : LoopRowAction Y R w)
    (hR : twistConjugate t (twistConjugate t R) =
      v⁻¹ • (twistConjugate t R * diagonal x) - (v⁻¹ ^ 2) • R -
        (2 * v⁻¹ * m ^ 2) • (1 : Matrix (Fin d) (Fin d) K)) :
    ∀ i, (Cp.comp ((Cp.comp (Y.comp Cm)).comp Cm)) (w i) =
      (v⁻¹ • (X.comp (Cp.comp (Y.comp Cm))) - (v⁻¹ ^ 2) • Y -
        (2 * v⁻¹ * m ^ 2) • (LinearMap.id : Module.End K V)) (w i) := by
  have hZ : LoopRowAction (Cp.comp (Y.comp Cm)) (twistConjugate t R) w :=
    hCp.comp (hY.comp hCm)
  have hZZ : LoopRowAction (Cp.comp ((Cp.comp (Y.comp Cm)).comp Cm))
      (twistConjugate t (twistConjugate t R)) w := hCp.comp (hZ.comp hCm)
  have hright := ((hX.comp hZ).smul v⁻¹).sub (hY.smul (v⁻¹ ^ 2))
  exact hZZ.eq_on (hright.sub ((LoopRowAction.id w).smul (2 * v⁻¹ * m ^ 2))) hR

#print axioms LoopRowAction.comp
#print axioms halfTwist_map_readout
end JonesRec.Skein
