import JonesRec.Holonomic.ChannelColorTarget811

/-! Exact finite-box assembly. Six faces and the color-created shell remain
visible; neither finite support nor rational cancellation makes them zero. -/
namespace JonesRec.Holonomic.ChannelFiniteBox811
open scoped Matrix
noncomputable section
variable {K : Type*}

def boxSum [AddCommMonoid K] (b : ℕ) (f : ℕ → ℕ → ℕ → K) : K :=
  ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range b, f i j k

def faces [AddCommGroup K] (b : ℕ) (f g h : ℕ → ℕ → ℕ → K) : K :=
  (∑ j ∈ Finset.range b, ∑ k ∈ Finset.range b, (f b j k-f 0 j k)) +
  (∑ i ∈ Finset.range b, ∑ k ∈ Finset.range b, (g i b k-g i 0 k)) +
  (∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, (h i j b-h i j 0))

theorem sum_divergence [AddCommGroup K] (b : ℕ) (f g h : ℕ → ℕ → ℕ → K) :
    boxSum b (fun i j k => (f (i+1) j k-f i j k) +
      (g i (j+1) k-g i j k) + (h i j (k+1)-h i j k)) = faces b f g h := by
  have hf : boxSum b (fun i j k => f (i+1) j k-f i j k) =
      ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range b, (f b j k-f 0 j k) := by
    simpa [boxSum, Finset.sum_sub_distrib] using
      Finset.sum_range_sub (fun i => ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range b, f i j k) b
  have hg : boxSum b (fun i j k => g i (j+1) k-g i j k) =
      ∑ i ∈ Finset.range b, ∑ k ∈ Finset.range b, (g i b k-g i 0 k) := by
    unfold boxSum
    apply Finset.sum_congr rfl
    intro i _
    simpa [Finset.sum_sub_distrib] using
      Finset.sum_range_sub (fun j => ∑ k ∈ Finset.range b, g i j k) b
  have hh : boxSum b (fun i j k => h i j (k+1)-h i j k) =
      ∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, (h i j b-h i j 0) := by
    simp only [boxSum]
    simp_rw [Finset.sum_range_sub]
  change _ = _ + _ + _
  rw [show boxSum b (fun i j k => (f (i+1) j k-f i j k) +
      (g i (j+1) k-g i j k) + (h i j (k+1)-h i j k)) =
      boxSum b (fun i j k => f (i+1) j k-f i j k) +
      boxSum b (fun i j k => g i (j+1) k-g i j k) +
      boxSum b (fun i j k => h i j (k+1)-h i j k) by
        simp [boxSum, Finset.sum_add_distrib], hf, hg, hh]

/-- Three disjoint slabs partition the larger box outside the smaller one. -/
def shell [AddCommMonoid K] (b B : ℕ) (f : ℕ → ℕ → ℕ → K) : K :=
  (∑ i ∈ Finset.Ico b B, ∑ j ∈ Finset.range B, ∑ k ∈ Finset.range B, f i j k) +
  (∑ i ∈ Finset.range b, ∑ j ∈ Finset.Ico b B, ∑ k ∈ Finset.range B, f i j k) +
  (∑ i ∈ Finset.range b, ∑ j ∈ Finset.range b, ∑ k ∈ Finset.Ico b B, f i j k)

theorem box_decomposition [AddCommGroup K] (b B : ℕ) (h : b ≤ B)
    (f : ℕ → ℕ → ℕ → K) : boxSum B f = boxSum b f + shell b B f := by
  unfold shell boxSum
  simp_rw [Finset.sum_Ico_eq_sub _ h, Finset.sum_sub_distrib]
  abel

private theorem boxSum_linear [CommRing K] {ι : Type*} [Fintype ι]
    (b : ℕ) (a : ι → K) (f : ι → ℕ → ℕ → ℕ → K) :
    (∑ r, a r*boxSum b (f r)) = boxSum b (fun i j k => ∑ r, a r*f r i j k) := by
  simp only [boxSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

variable [Field K]

theorem interior_target (v : K) [Ore.QGeneric v] (n order : ℕ)
    (a : Fin (order+1) → K) (b1 b2 b3 : ChannelFlux811.RowFamily K)
    (hrow : ∀ i < n, ∀ j < n, ∀ k < n,
      ChannelColorTarget811.targetRow v (v^n) (v^i) (v^j) (v^k) order a =
        ChannelFlux811.differenceK1 v b1 n i j k +
        ChannelFlux811.differenceK2 v b2 n i j k +
        ChannelFlux811.differenceK3 v b3 n i j k) :
    boxSum n (fun i j k => ∑ r, a r*(TwistedSource811.scale v (n+r.val)*
      ChannelNetwork811.term v (n+r.val) i j k)) =
    faces n (ChannelFlux811.flux v b1 n) (ChannelFlux811.flux v b2 n)
      (ChannelFlux811.flux v b3 n) := by
  rw [← sum_divergence]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_range.mp hk
  dsimp only
  rw [ChannelColorTarget811.target_terms v n i j k order a
    (by omega) (by omega) (by omega)]
  exact ChannelFlux811.residual_eq_divergence v b1 b2 b3 _ n i j k
    hi' hj' hk' (hrow i hi' j hj' k hk')

/-- Full shifted source sums equal the six strict-interior faces PLUS the
explicit boundary/color-created shell. No term on the right is silently zero. -/
theorem full_target_decomposition (v : K) [Ore.QGeneric v] (n order : ℕ)
    (a : Fin (order+1) → K) (b1 b2 b3 : ChannelFlux811.RowFamily K)
    (hrow : ∀ i < n, ∀ j < n, ∀ k < n,
      ChannelColorTarget811.targetRow v (v^n) (v^i) (v^j) (v^k) order a =
        ChannelFlux811.differenceK1 v b1 n i j k +
        ChannelFlux811.differenceK2 v b2 n i j k +
        ChannelFlux811.differenceK3 v b3 n i j k) :
    (∑ r, a r*boxSum (n+r.val+1) (fun i j k =>
      TwistedSource811.scale v (n+r.val)*ChannelNetwork811.term v (n+r.val) i j k)) =
    faces n (ChannelFlux811.flux v b1 n) (ChannelFlux811.flux v b2 n)
      (ChannelFlux811.flux v b3 n) +
    ∑ r, a r*shell n (n+r.val+1) (fun i j k =>
      TwistedSource811.scale v (n+r.val)*ChannelNetwork811.term v (n+r.val) i j k) := by
  have hs (r : Fin (order+1)) : boxSum (n+r.val+1) (fun i j k =>
      TwistedSource811.scale v (n+r.val)*ChannelNetwork811.term v (n+r.val) i j k) =
      boxSum n (fun i j k => TwistedSource811.scale v (n+r.val)*
        ChannelNetwork811.term v (n+r.val) i j k) +
      shell n (n+r.val+1) (fun i j k => TwistedSource811.scale v (n+r.val)*
        ChannelNetwork811.term v (n+r.val) i j k) := box_decomposition _ _ (by omega) _
  simp_rw [hs, mul_add]
  rw [Finset.sum_add_distrib, boxSum_linear, interior_target v n order a b1 b2 b3 hrow]

theorem boxSum_source (v : K) (n : ℕ) :
    boxSum (n+1) (fun i j k => TwistedSource811.scale v n*
      ChannelNetwork811.term v n i j k) = ChannelNetwork811.channelSource v n := by
  rw [ChannelNetwork811.channelSource_eq_box v n (n+1) le_rfl]
  simp only [boxSum, Finset.mul_sum]

/-- The complete source, already identified with the actual braid-defined Jones
sequence, retains exactly the same face and shell obligations. -/
theorem channelSource_decomposition (v : K) [Ore.QGeneric v] (n order : ℕ)
    (a : Fin (order+1) → K) (b1 b2 b3 : ChannelFlux811.RowFamily K)
    (hrow : ∀ i < n, ∀ j < n, ∀ k < n,
      ChannelColorTarget811.targetRow v (v^n) (v^i) (v^j) (v^k) order a =
        ChannelFlux811.differenceK1 v b1 n i j k +
        ChannelFlux811.differenceK2 v b2 n i j k +
        ChannelFlux811.differenceK3 v b3 n i j k) :
    (∑ r, a r*ChannelNetwork811.channelSource v (n+r.val)) =
    faces n (ChannelFlux811.flux v b1 n) (ChannelFlux811.flux v b2 n)
      (ChannelFlux811.flux v b3 n) +
    ∑ r, a r*shell n (n+r.val+1) (fun i j k =>
      TwistedSource811.scale v (n+r.val)*ChannelNetwork811.term v (n+r.val) i j k) := by
  simpa only [boxSum_source] using full_target_decomposition v n order a b1 b2 b3 hrow

/-- Formal parameter of the actual braid-source normalization. -/
def formalParameter : RatFunc ℚ := RatFunc.X^2

private theorem formalParameter_generic : Ore.QGeneric formalParameter := by
  refine ⟨pow_ne_zero 2 RatFunc.X_ne_zero, ?_⟩
  intro m hm
  change ((RatFunc.X : RatFunc ℚ)^2)^m ≠ 1
  rw [← pow_mul]
  exact Ore.QGeneric.pow_ne_one (2*m) (by omega)

/-- Actual braid-defined 8_11 Jones sequence: its candidate operator action is
exactly the retained face contribution plus the color-created shell. -/
theorem jones_decomposition (n order : ℕ)
    (a : Fin (order+1) → RatFunc ℚ)
    (b1 b2 b3 : ChannelFlux811.RowFamily (RatFunc ℚ))
    (hrow : ∀ i < n, ∀ j < n, ∀ k < n,
      ChannelColorTarget811.targetRow formalParameter (formalParameter^n)
        (formalParameter^i) (formalParameter^j) (formalParameter^k) order a =
        ChannelFlux811.differenceK1 formalParameter b1 n i j k +
        ChannelFlux811.differenceK2 formalParameter b2 n i j k +
        ChannelFlux811.differenceK3 formalParameter b3 n i j k) :
    (∑ r, a r*PlatSymbolic.jones Ore.Check.PlatSources.p811 (n+r.val)) =
    faces n (ChannelFlux811.flux formalParameter b1 n)
      (ChannelFlux811.flux formalParameter b2 n) (ChannelFlux811.flux formalParameter b3 n) +
    ∑ r, a r*shell n (n+r.val+1) (fun i j k =>
      TwistedSource811.scale formalParameter (n+r.val)*
        ChannelNetwork811.term formalParameter (n+r.val) i j k) := by
  letI := formalParameter_generic
  simpa only [ChannelNetwork811.jones_channel_source, formalParameter] using
    channelSource_decomposition formalParameter n order a b1 b2 b3 hrow

end
end JonesRec.Holonomic.ChannelFiniteBox811
