import JonesRec.Holonomic.NewtonSource811
import JonesRec.Holonomic.EvenChannelSource

/-! Framing and twist normalization of 8_11's actual three-edge source. -/
namespace JonesRec.Holonomic.TwistedSource811
open Engine Engine.Plat QSeries QSeries.RacahNewton
open scoped Classical
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000

noncomputable def basicWeight (v : K) (j : ℕ) : K :=
  (-1)^j*v^((j : ℤ)*(j+1))
noncomputable def vertexWeight (v : K) (alpha : ℤ) (j : ℕ) : K :=
  (basicWeight v j)^alpha
noncomputable def scale (v : K) (n : ℕ) : K :=
  v^(-((2 : ℤ)*n*(n+2)))/qn v ((n : ℤ)+1)
noncomputable def kernelSummand (v : K) (n c y e f : ℕ) : K :=
  NewtonSource811.kernel v n c e * NewtonSource811.kernel v n c f *
    NewtonSource811.kernel v n y f *
    vertexWeight v 2 e * vertexWeight v (-1) c *
    vertexWeight v 2 f * vertexWeight v (-3) y *
    qn v (2*(e : ℤ)+1)*qn v (2*(c : ℤ)+1)*
    qn v (2*(f : ℤ)+1)*qn v (2*(y : ℤ)+1)

private theorem phase_cancel (s t r1 r2 r3 wc wy we wf l1 l2 l3 l4 : K)
    (hs : s^2=1) (ht : t ≠ 0) :
    s*((s*r1)*(s*r2)*(s*r3)*(t*we)^2*(t*wf)^2*l1*l2*l3*l4 /
      ((t*wc)*(t*wy)^3)) =
      r1*r2*r3*we^2*wc⁻¹*wf^2*(wy⁻¹)^3*l1*l2*l3*l4 := by
  have hh : t^2*t^2*t⁻¹*(t⁻¹)^3 = 1 := by field_simp [ht]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_pow]
  calc
    _ = (s^2)^2*(t^2*t^2*t⁻¹*(t⁻¹)^3)*
      (r1*r2*r3*we^2*wc⁻¹*wf^2*(wy⁻¹)^3*l1*l2*l3*l4) := by ring
    _ = _ := by rw [hs,hh]; simp

/-- Pointwise conversion includes every phase, metric and framing factor. -/
theorem factorial_summand (n c y e f : ℕ)
    (hc : c ≤ n) (hy : y ≤ n) (he : e ≤ n) (hf : f ≤ n) :
    (-1)^n*RacahSource811.summand n (2*c) (2*y) (2*e) (2*f) *
      RatFunc.X^(-((4 : ℤ)*n*(n+2)))/qint RatFunc.X (n+1) =
      scale (RatFunc.X^2) n * kernelSummand (RatFunc.X^2) n c y e f := by
  let v : RatFunc ℚ := RatFunc.X^2
  have hs : ((-1 : RatFunc ℚ)^n)^2=1 := by rw [pow_right_comm]; norm_num
  have ht : (-1 : RatFunc ℚ)^n*RatFunc.X^(-((n : ℤ)*(n+2))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (zpow_ne_zero _ RatFunc.X_ne_zero)
  have hp : RatFunc.X^(-((4 : ℤ)*n*(n+2))) = v^(-((2 : ℤ)*n*(n+2))) := by
    unfold v
    rw [← zpow_natCast,← zpow_mul]
    congr 1
    ring
  unfold RacahSource811.summand
  rw [NewtonSource811.normalized_kernel n c e hc he,
    NewtonSource811.normalized_kernel n c f hc hf,
    NewtonSource811.normalized_kernel n y f hy hf,
    EvenChannelSource.twist_weight RatFunc.X RatFunc.X_ne_zero n e he,
    EvenChannelSource.twist_weight RatFunc.X RatFunc.X_ne_zero n f hf,
    EvenChannelSource.twist_weight RatFunc.X RatFunc.X_ne_zero n c hc,
    EvenChannelSource.twist_weight RatFunc.X RatFunc.X_ne_zero n y hy,
    EvenChannelSource.loop_even,EvenChannelSource.loop_even,
    EvenChannelSource.loop_even,EvenChannelSource.loop_even,Table.engine_qint_eq']
  change (-1)^n*(((-1)^n*NewtonSource811.kernel v n c e)*
    ((-1)^n*NewtonSource811.kernel v n c f)*
    ((-1)^n*NewtonSource811.kernel v n y f)*
    (((-1)^n*RatFunc.X^(-((n : ℤ)*(n+2))))*basicWeight v e)^2 *
    (((-1)^n*RatFunc.X^(-((n : ℤ)*(n+2))))*basicWeight v f)^2 *
    qn v (2*(e : ℤ)+1)*qn v (2*(c : ℤ)+1)*
    qn v (2*(f : ℤ)+1)*qn v (2*(y : ℤ)+1) /
      ((((-1)^n*RatFunc.X^(-((n : ℤ)*(n+2))))*basicWeight v c)*
        (((-1)^n*RatFunc.X^(-((n : ℤ)*(n+2))))*basicWeight v y)^3)) *
          RatFunc.X^(-((4 : ℤ)*n*(n+2)))/qn v ((n : ℤ)+1) = _
  rw [phase_cancel _ _ _ _ _ _ _ _ _ _ _ _ _ hs ht,hp]
  dsimp only [v]
  simp only [scale,kernelSummand,vertexWeight,zpow_neg,zpow_ofNat,
    div_eq_mul_inv,inv_pow]
  ring

private theorem range_sum (f : ℕ → RatFunc ℚ) (b : ℕ) :
    ((List.range b).map f).sum = ∑ i ∈ Finset.range b, f i := by
  have h : (List.range b).toFinset=Finset.range b := by ext; simp
  simpa only [h] using (List.sum_toFinset f (List.nodup_range (n := b))).symm

/-- All-color actual braid source, including all four finite channel ranges. -/
theorem jones_kernel_source (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p811 n =
      scale (RatFunc.X^2) n *
        ∑ y ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
          ∑ e ∈ Finset.range (n+1), ∑ f ∈ Finset.range (n+1),
            kernelSummand (RatFunc.X^2) n c y e f := by
  rw [RacahSource811.jones_source,EvenChannelSource.chY_standard,
    EvenChannelSource.chE_standard]
  simp only [List.map_map,Function.comp_def]
  rw [range_sum]
  simp_rw [range_sum]
  simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  exact factorial_summand n c y e f
    (by have := Finset.mem_range.mp hc; omega)
    (by have := Finset.mem_range.mp hy; omega)
    (by have := Finset.mem_range.mp he; omega)
    (by have := Finset.mem_range.mp hf; omega)

#print axioms factorial_summand
#print axioms jones_kernel_source
end JonesRec.Holonomic.TwistedSource811
