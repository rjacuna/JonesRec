import JonesRec.SkeinUV.TreeGluing

/-! Concrete multi-level trees exercising distinct internal channels and the
root typing. These are kernel-checked statements in an arbitrary TL category. -/
namespace JonesRec.TLC.FusionShape.Examples

def shape : FusionShape := .node (.node (.leaf 1) (.leaf 1)) (.leaf 1)
def channel0 : shape.Labels := (1, (0, (), ()), ())
def channel2 : shape.Labels := (1, (2, (), ()), ())
def invalidChannel : shape.Labels := (1, (4, (), ()), ())

example : shape.Admissible channel0 := by decide
example : shape.Admissible channel2 := by decide
example : ¬ shape.Admissible invalidChannel := by decide
example : channel0 ≠ channel2 := by decide
example : shape.width = 3 := rfl

universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)

theorem nested_channel_orthogonality (hΔ : ∀ k ≤ 3, JW.Δ T.δ k ≠ 0) :
    T.comp (D.dag (shape.eval channel2 T hδ)) (shape.eval channel0 T hδ) = 0 :=
  shape.eval_orthogonal channel0 channel2 T D hδ (by decide) (by decide) hΔ (by decide)

theorem nested_channel_norm :
    shape.norm channel2 T hδ =
      (T.θg 1 1 2/JW.Δ T.δ 2) * (T.θg 2 1 1/JW.Δ T.δ 1) := by
  simp [FusionShape.norm, shape, channel2, FusionShape.colour]

def balancedShape : FusionShape := .node (.node (.leaf 1) (.leaf 1)) (.node (.leaf 1) (.leaf 1))
def balanced0 : balancedShape.Labels := (2, (2, (), ()), (0, (), ()))
def balanced2 : balancedShape.Labels := (2, (2, (), ()), (2, (), ()))

/-- Exercise a different right-subtree channel while retaining the left one. -/
theorem balanced_right_channels_orthogonal (hΔ : ∀ k ≤ 4, JW.Δ T.δ k ≠ 0) :
    T.comp (D.dag (balancedShape.eval balanced2 T hδ))
      (balancedShape.eval balanced0 T hδ) = 0 :=
  balancedShape.eval_orthogonal balanced0 balanced2 T D hδ
    (by decide) (by decide) hΔ (by decide)

theorem balanced_vertex_norm :
    balancedShape.norm balanced2 T hδ =
      (T.θg 1 1 2/JW.Δ T.δ 2) *
      ((T.shiftL 2 hδ).θg 1 1 2/JW.Δ T.δ 2) *
      (T.θg 2 2 2/JW.Δ T.δ 2) := by
  simp [FusionShape.norm, balancedShape, balanced2, FusionShape.colour]

end JonesRec.TLC.FusionShape.Examples
#print axioms JonesRec.TLC.FusionShape.Examples.nested_channel_orthogonality
#print axioms JonesRec.TLC.FusionShape.Examples.nested_channel_norm

#print axioms JonesRec.TLC.FusionShape.Examples.balanced_right_channels_orthogonal
#print axioms JonesRec.TLC.FusionShape.Examples.balanced_vertex_norm
