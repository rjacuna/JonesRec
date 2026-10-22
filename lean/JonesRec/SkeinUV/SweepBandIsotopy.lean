import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic

/-! A band with no births, deaths or crossings is an identity tangle up to
isotopy. Its moving top endpoints retain their order; every strand keeps its
height coordinate, and any already vertical strand remains fixed. -/
namespace JonesRec.SkeinUV.SweepBandIsotopy
noncomputable section
abbrev I := Set.Icc (0 : ℝ) 1
abbrev Space := ℝ × ℝ × ℝ

def zero : I := ⟨0,by constructor <;> norm_num⟩
def one : I := ⟨1,by constructor <;> norm_num⟩

variable {n : ℕ}

def point (x y : Fin n → C(I,ℝ)) (time : I) (p : Fin n × I) : Space :=
  ((1-(time:ℝ))*x p.1 p.2+(time:ℝ)*x p.1 zero,
   (1-(time:ℝ))*y p.1 p.2+(time:ℝ)*y p.1 zero,(p.2:ℝ))

@[simp] theorem point_zero (x y : Fin n → C(I,ℝ)) (p : Fin n × I) :
    point x y zero p=(x p.1 p.2,y p.1 p.2,(p.2:ℝ)) := by simp [point,zero]

@[simp] theorem point_one (x y : Fin n → C(I,ℝ)) (p : Fin n × I) :
    point x y one p=(x p.1 zero,y p.1 zero,(p.2:ℝ)) := by simp [point,one]

/-- The bottom boundary and each vertical puncture strand are fixed. -/
theorem fixed_vertical (x y : Fin n → C(I,ℝ)) (i : Fin n)
    (hx : ∀ z, x i z=x i zero) (hy : ∀ z, y i z=y i zero) (time z : I) :
    point x y time (i,z)=(x i zero,y i zero,(z:ℝ)) := by
  dsimp [point]
  rw [hx z,hy z]
  congr 1 <;> ring

theorem point_continuous (x y : Fin n → C(I,ℝ)) :
    Continuous (fun p : I × (Fin n × I) => point x y p.1 p.2) := by
  have hx : Continuous x := continuous_of_discreteTopology
  have hy : Continuous y := continuous_of_discreteTopology
  have hxe : Continuous (fun p : Fin n × I => x p.1 p.2) :=
    continuous_eval.comp ((hx.comp continuous_fst).prodMk continuous_snd)
  have hye : Continuous (fun p : Fin n × I => y p.1 p.2) :=
    continuous_eval.comp ((hy.comp continuous_fst).prodMk continuous_snd)
  have hx0 : Continuous (fun i : Fin n => x i zero) := continuous_of_discreteTopology
  have hy0 : Continuous (fun i : Fin n => y i zero) := continuous_of_discreteTopology
  unfold point
  fun_prop

theorem ordered_during_motion (x : Fin n → C(I,ℝ))
    (horder : ∀ i j, i<j → ∀ z, x i z<x j z) (time z : I) (i j : Fin n) (hij : i<j) :
    (1-(time:ℝ))*x i z+(time:ℝ)*x i zero <
      (1-(time:ℝ))*x j z+(time:ℝ)*x j zero := by
  have h0 := horder i j hij zero
  have hz := horder i j hij z
  by_cases ht : (time:ℝ)=0
  · simpa [ht] using hz
  · have hp : 0<(time:ℝ) := lt_of_le_of_ne time.property.1 (Ne.symm ht)
    have hn : 0≤1-(time:ℝ) := sub_nonneg.mpr time.property.2
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hz.le),mul_pos hp (sub_pos.mpr h0)]

theorem point_injective (x y : Fin n → C(I,ℝ))
    (horder : ∀ i j, i<j → ∀ z, x i z<x j z) (time : I) :
    Function.Injective (point x y time) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  have hheight : (s:ℝ)=(t:ℝ) := congrArg (fun p : Space => p.2.2) he
  have hst : s=t := Subtype.ext hheight
  subst t
  have hx := congrArg (fun p : Space => p.1) he
  have hij : i=j := by
    rcases lt_trichotomy i j with hlt|heq|hlt
    · have h := ordered_during_motion x horder time s i j hlt
      exact (ne_of_lt h hx).elim
    · exact heq
    · have h := ordered_during_motion x horder time s j i hlt
      exact (ne_of_lt h hx.symm).elim
  subst j
  rfl

/-- A jointly continuous isotopy through embeddings, ending in vertical
identity strands and preserving any designated vertical punctures. -/
theorem point_isEmbedding (x y : Fin n → C(I,ℝ))
    (horder : ∀ i j, i<j → ∀ z, x i z<x j z) (time : I) :
    Topology.IsEmbedding (point x y time) :=
  (((point_continuous x y).comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
    (point_injective x y horder time)).isEmbedding

/-- Straight chords join the actual lower and upper endpoints. Unlike
vertical normalization, this target permits gluing adjacent event slabs
without moving either boundary. -/
def chord (x : Fin n → C(I,ℝ)) (i : Fin n) (z : I) : ℝ :=
  (1-(z:ℝ))*x i zero+(z:ℝ)*x i one

def relativePoint (x y : Fin n → C(I,ℝ)) (time : I) (p : Fin n × I) : Space :=
  ((1-(time:ℝ))*x p.1 p.2+(time:ℝ)*chord x p.1 p.2,
   (1-(time:ℝ))*y p.1 p.2+(time:ℝ)*chord y p.1 p.2,(p.2:ℝ))

private theorem convex_lt (t : I) {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (1-(t:ℝ))*a+(t:ℝ)*c < (1-(t:ℝ))*b+(t:ℝ)*d := by
  by_cases ht : (t:ℝ)=0
  · simpa [ht] using hab
  · have hp : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have hn : 0≤1-(t:ℝ) := sub_nonneg.mpr t.property.2
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hab.le),mul_pos hp (sub_pos.mpr hcd)]

@[simp] theorem relativePoint_zero (x y : Fin n → C(I,ℝ)) (p : Fin n × I) :
    relativePoint x y zero p=(x p.1 p.2,y p.1 p.2,(p.2:ℝ)) := by
  simp [relativePoint,zero]

@[simp] theorem relativePoint_one (x y : Fin n → C(I,ℝ)) (p : Fin n × I) :
    relativePoint x y one p=(chord x p.1 p.2,chord y p.1 p.2,(p.2:ℝ)) := by
  simp [relativePoint,one]

/-- Both boundaries are fixed throughout the isotopy. -/
theorem relativePoint_boundary (x y : Fin n → C(I,ℝ)) (time : I) (i : Fin n)
    (z : I) (hz : z=zero ∨ z=one) :
    relativePoint x y time (i,z)=(x i z,y i z,(z:ℝ)) := by
  rcases hz with rfl|rfl <;>
    simp only [relativePoint,chord,zero,one] <;> dsimp <;> congr 1 <;> ring

theorem relativePoint_vertical (x y : Fin n → C(I,ℝ)) (i : Fin n)
    (hx : ∀ z, x i z=x i zero) (hy : ∀ z, y i z=y i zero) (time z : I) :
    relativePoint x y time (i,z)=(x i zero,y i zero,(z:ℝ)) := by
  dsimp [relativePoint,chord]
  rw [hx z,hx one,hy z,hy one]
  congr 1 <;> ring

theorem relativePoint_continuous (x y : Fin n → C(I,ℝ)) :
    Continuous (fun p : I × (Fin n × I) => relativePoint x y p.1 p.2) := by
  have hx : Continuous x := continuous_of_discreteTopology
  have hy : Continuous y := continuous_of_discreteTopology
  have hxe : Continuous (fun p : Fin n × I => x p.1 p.2) :=
    continuous_eval.comp ((hx.comp continuous_fst).prodMk continuous_snd)
  have hye : Continuous (fun p : Fin n × I => y p.1 p.2) :=
    continuous_eval.comp ((hy.comp continuous_fst).prodMk continuous_snd)
  have hx0 : Continuous (fun i : Fin n => x i zero) := continuous_of_discreteTopology
  have hy0 : Continuous (fun i : Fin n => y i zero) := continuous_of_discreteTopology
  have hx1 : Continuous (fun i : Fin n => x i one) := continuous_of_discreteTopology
  have hy1 : Continuous (fun i : Fin n => y i one) := continuous_of_discreteTopology
  unfold relativePoint chord
  fun_prop

/-- The boundary-relative straightening is an isotopy through embeddings.
The two punctures, represented by constant x/y strands, remain pointwise fixed. -/
theorem relativePoint_isEmbedding (x y : Fin n → C(I,ℝ))
    (horder : ∀ i j, i<j → ∀ z, x i z<x j z) (time : I) :
    Topology.IsEmbedding (relativePoint x y time) := by
  apply (((relativePoint_continuous x y).comp
    (continuous_const.prodMk continuous_id)).isClosedEmbedding ?_).isEmbedding
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  have hst : s=t := Subtype.ext (congrArg (fun p : Space => p.2.2) he)
  subst t
  have ordered : ∀ a b : Fin n, a<b →
      (relativePoint x y time (a,s)).1 < (relativePoint x y time (b,s)).1 := by
    intro a b hab
    exact convex_lt time (horder a b hab s)
      (convex_lt s (horder a b hab zero) (horder a b hab one))
  have hx := congrArg (fun p : Space => p.1) he
  have hij : i=j := by
    rcases lt_trichotomy i j with hlt|heq|hlt
    · exact (ne_of_lt (ordered i j hlt) hx).elim
    · exact heq
    · exact (ne_of_lt (ordered j i hlt) hx.symm).elim
  subst j
  rfl

end
end JonesRec.SkeinUV.SweepBandIsotopy
#print axioms JonesRec.SkeinUV.SweepBandIsotopy.point_isEmbedding
#print axioms JonesRec.SkeinUV.SweepBandIsotopy.fixed_vertical

#print axioms JonesRec.SkeinUV.SweepBandIsotopy.relativePoint_isEmbedding
#print axioms JonesRec.SkeinUV.SweepBandIsotopy.relativePoint_boundary
