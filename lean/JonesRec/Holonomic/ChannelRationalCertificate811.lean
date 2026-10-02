import JonesRec.Holonomic.ChannelFiniteBox811
import JonesRec.Recon.RationalCircuit

/-! Bind checked rational rows to the actual source on the regular interior.
The integer polynomial identities are independent of the source interpretation.
Every original inverse remains guarded; singular faces are not evaluated through
this interface. The resulting theorem retains six faces and color-created shells. -/
namespace JonesRec.Holonomic.ChannelRationalCertificate811
open ChannelFiniteBox811
noncomputable section
abbrev Coordinate := ChannelFlux811.Coordinate
abbrev Expressions (r : ℕ) := Coordinate → Recon.RationalCircuit.Expr r

/-- Only semantic bindings and recursive inverse regularity are supplied here.
Equality of the two rows is a conclusion, obtained from the polynomial certificate. -/
structure RegularBinding {r : ℕ} {K : Type*} [Field K]
    (xs : Fin r → K) (lhs rhs : Expressions r) (left right : Coordinate → K) : Prop where
  left_regular : ∀ c, Recon.RationalCircuit.Regular xs (lhs c)
  right_regular : ∀ c, Recon.RationalCircuit.Regular xs (rhs c)
  left_binding : ∀ c, Recon.RationalCircuit.eval xs (lhs c) = left c
  right_binding : ∀ c, Recon.RationalCircuit.eval xs (rhs c) = right c

theorem RegularBinding.eq_of_polynomial_certificates {r : ℕ} {K : Type*} [Field K]
    {xs : Fin r → K} {lhs rhs : Expressions r} {left right : Coordinate → K}
    (binding : RegularBinding xs lhs rhs left right)
    (hzero : ∀ c, Recon.PolynomialCircuit.denote (Recon.RationalCircuit.cross (lhs c) (rhs c)) = 0) : left = right := by
  funext c
  rw [← binding.left_binding c, ← binding.right_binding c]
  apply Recon.RationalCircuit.eq_of_cross xs (lhs c) (rhs c) (binding.left_regular c) (binding.right_regular c)
  rw [← Recon.PolynomialCircuit.eval_denote, hzero c]
  simp

/-- The same interface can consume independently checked cross circuits directly. -/
theorem RegularBinding.eq_of_checks {r : ℕ} {K : Type*} [Field K]
    {xs : Fin r → K} {lhs rhs : Expressions r} {left right : Coordinate → K}
    (binding : RegularBinding xs lhs rhs left right)
    (L base fuel : Coordinate → ℕ) (ms : Coordinate → List ℕ)
    (hchecks : ∀ c, Recon.PolynomialCircuit.check (Recon.RationalCircuit.cross (lhs c) (rhs c)) (L c) (base c) (ms c) (fuel c) = true) :
    left = right := by
  funext c
  rw [← binding.left_binding c, ← binding.right_binding c]
  exact Recon.RationalCircuit.eq_of_check _ _ _ _ _ _ (hchecks c) xs
    (binding.left_regular c) (binding.right_regular c)

/-- Certified cleared identities plus actual regular source bindings yield an
exact action formula for the braid-defined Jones sequence, not annihilation. -/
theorem jones_decomposition_of_regular_certificates {r : ℕ} (n order : ℕ)
    (a : Fin (order+1) → RatFunc ℚ)
    (b1 b2 b3 : ChannelFlux811.RowFamily (RatFunc ℚ))
    (xs : ℕ → ℕ → ℕ → Fin r → RatFunc ℚ) (lhs rhs : Expressions r)
    (hzero : ∀ c, Recon.PolynomialCircuit.denote (Recon.RationalCircuit.cross (lhs c) (rhs c)) = 0)
    (hbinding : ∀ i < n, ∀ j < n, ∀ k < n,
      RegularBinding (xs i j k) lhs rhs
        (ChannelColorTarget811.targetRow formalParameter (formalParameter^n)
          (formalParameter^i) (formalParameter^j) (formalParameter^k) order a)
        (ChannelFlux811.differenceK1 formalParameter b1 n i j k +
          ChannelFlux811.differenceK2 formalParameter b2 n i j k +
          ChannelFlux811.differenceK3 formalParameter b3 n i j k)) :
    (∑ s, a s*PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+s.val)) =
      faces n (ChannelFlux811.flux formalParameter b1 n)
        (ChannelFlux811.flux formalParameter b2 n) (ChannelFlux811.flux formalParameter b3 n) +
      ∑ s, a s*shell n (n+s.val+1) (fun i j k =>
        TwistedSource811.scale formalParameter (n+s.val)*
          ChannelNetwork811.term formalParameter (n+s.val) i j k) := by
  apply jones_decomposition n order a b1 b2 b3
  intro i hi j hj k hk
  exact (hbinding i hi j hj k hk).eq_of_polynomial_certificates hzero

/-! Regression: a valid regular local certificate can sum to a nonzero boundary. -/
private def demoLeft : Recon.RationalCircuit.Expr 1 := .int 1
private def demoRight : Recon.RationalCircuit.Expr 1 :=
  .add (.mul (.add (.var 0) (.int 2)) (.inv (.int 1)))
    (.mul (.int (-1)) (.add (.var 0) (.int 1)))

private theorem demo_cross : Recon.PolynomialCircuit.denote (Recon.RationalCircuit.cross demoLeft demoRight) = 0 := by
  simp [Recon.RationalCircuit.cross, Recon.RationalCircuit.fraction, demoLeft, demoRight, Recon.PolynomialCircuit.denote, Recon.PolynomialCircuit.eval]
  ring

theorem regular_certificate_nonzero_boundary :
    (∀ i : ℕ, (fun _ : Coordinate => (1 : ℚ)) =
      fun _ => ((i : ℚ)+2)-((i : ℚ)+1)) ∧
    faces 1 (fun i _ _ => (i : ℚ)+1) (fun _ _ _ => 0) (fun _ _ _ => 0) = 1 := by
  constructor
  · intro i
    have hb : RegularBinding (fun _ : Fin 1 => (i : ℚ)) (fun _ => demoLeft)
        (fun _ => demoRight) (fun _ => (1 : ℚ))
        (fun _ => ((i : ℚ)+2)-((i : ℚ)+1)) := by
      constructor <;> intro c
      · simp [demoLeft, Recon.RationalCircuit.Regular]
      · norm_num [demoRight, Recon.RationalCircuit.Regular, Recon.RationalCircuit.eval]
      · rfl
      · simp [demoRight, Recon.RationalCircuit.eval, sub_eq_add_neg]
    exact hb.eq_of_polynomial_certificates (fun _ => demo_cross)
  · norm_num [faces, Finset.sum_range_succ]

/-- A removable final denominator does not discharge an internal inverse guard. -/
theorem internal_pole_rejected :
    ¬ Recon.RationalCircuit.Regular (fun _ : Fin 1 => (0 : ℚ)) Recon.RationalCircuit.singularLeft := by
  norm_num [Recon.RationalCircuit.Regular, Recon.RationalCircuit.eval, Recon.RationalCircuit.singularLeft]

end
end JonesRec.Holonomic.ChannelRationalCertificate811
