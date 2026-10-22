import JonesRec.SkeinUV.SerialCupCap

/-! Sparse accumulation of the proved local serial channel coefficients. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
open FuseLocal
noncomputable section
universe u
variable {K : Type*} [Field K]

def exchangeKernel (A : K) (x a b y : ℕ) (sign : Bool) (i : ℕ) : ℕ →₀ K :=
  Frontier.collect ((List.range (x+b+1)).map fun j => (j,exchange A x a b y sign i j))

def cupKernel (A : K) (x : ℕ) : ℕ →₀ K :=
  Frontier.collect ((List.range (x+1+1)).map fun i => (i,Engine.recouple A 1 1 0 x x i))

theorem exchange_zero_target (A : K) (x a b y : ℕ) (sign : Bool) (i j : ℕ)
    (h : ¬ (TLCat.Adm x b j ∧ TLCat.Adm a y j)) : exchange A x a b y sign i j = 0 := by
  unfold exchange
  apply Finset.sum_eq_zero
  intro e he
  have hz : Engine.recouple A b a e y x j = 0 := by
    unfold Engine.recouple
    rw [if_neg]
    simp only [Bool.and_eq_true,Engine.adm_iff]
    dsimp [TLCat.Adm] at h
    omega
  rw [hz,mul_zero]

/-- The full finite target range and the runtime's intersect filter have
identical collected output, including cancellations to zero. -/
theorem exchangeKernel_filtered (A : K) (x a b y : ℕ) (sign : Bool) (i : ℕ) :
    exchangeKernel A x a b y sign i = Frontier.collect
      ((integerCandidates x b a y).map fun j => (j,exchange A x a b y sign i j)) := by
  unfold exchangeKernel integerCandidates
  exact (collect_filter_zero (List.range (x+b+1))
    (fun j => decide (TLCat.Adm x b j ∧ TLCat.Adm a y j)) id (exchange A x a b y sign i)
    (fun j _ hj => exchange_zero_target A x a b y sign i j (by simpa using hj))).symm

theorem exchange_filtered (A : K) (x a b y : ℕ) (sign : Bool) (i j : ℕ) :
    exchange A x a b y sign i j = ∑ e ∈ (integerCandidates a b x y).toFinset,
      Engine.recouple A x a i b y e * Engine.twist A a b e sign * Engine.recouple A b a e y x j := by
  unfold exchange
  symm
  apply Finset.sum_subset
  · intro e he
    have hh := (mem_integerCandidates a b x y e).mp (List.mem_toFinset.mp he)
    exact Finset.mem_range.mpr (by dsimp [TLCat.Adm] at hh; omega)
  · intro e he hn
    have hh : ¬ (TLCat.Adm a b e ∧ TLCat.Adm x y e) := by
      simpa only [List.mem_toFinset,mem_integerCandidates] using hn
    have hz : Engine.recouple A x a i b y e = 0 := by
      unfold Engine.recouple
      rw [if_neg]
      simp only [Bool.and_eq_true,Engine.adm_iff]
      exact fun h => hh ⟨h.2,h.1.2⟩
    rw [hz,zero_mul,zero_mul]

def capKernel (A δ : K) (x i : ℕ) : Unit →₀ K :=
  Finsupp.single () (Engine.recouple A x 1 i 1 x 0 * δ)

theorem exchangeKernel_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x a b y i : ℕ) (sign : Bool)
    (hi : TLCat.Adm x a i ∧ TLCat.Adm i b y) :
    Frontier.denote (T.swappedLeft x a b y) (exchangeKernel A x a b y sign i) =
      T.comp (T.Xab (if sign then A else A⁻¹) (x+a+b) x a b) (T.treeLeft x a b y i) := by
  rw [exchangeKernel,denote_collect,List.map_map]
  simp only [Function.comp_def]
  rw [list_range_sum]
  exact (T.crossing_treeLeft D hδ A hA h4 hδA hΔ x a b y i sign hi).symm

theorem cupKernel_filtered (A : K) (x : ℕ) : cupKernel A x =
    Frontier.collect ((integerCandidates x 1 x 1).map fun i => (i,Engine.recouple A 1 1 0 x x i)) := by
  unfold cupKernel integerCandidates
  exact (collect_filter_zero (List.range (x+1+1))
    (fun i => decide (TLCat.Adm x 1 i ∧ TLCat.Adm x 1 i)) id (fun i => Engine.recouple A 1 1 0 x x i)
    (by
      intro i hi hbad
      have hh : ¬ TLCat.Adm x 1 i := by simpa using hbad
      unfold Engine.recouple
      rw [if_neg]
      simp only [Bool.and_eq_true,Engine.adm_iff]
      dsimp [TLCat.Adm] at hh
      omega)).symm

theorem cupKernel_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x : ℕ) :
    Frontier.denote (T.treeLeft x 1 1 x) (cupKernel A x) = T.comp (T.cup x x) (T.f x x) := by
  rw [cupKernel,denote_collect,List.map_map]
  simp only [Function.comp_def]
  rw [list_range_sum]
  exact (T.cup_serial_local D hδ A hA h4 hδA hΔ x).symm

theorem capKernel_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x i : ℕ) (hi : TLCat.Adm x 1 i ∧ TLCat.Adm i 1 x) :
    Frontier.denote (fun _ : Unit => T.f x x) (capKernel A T.δ x i) =
      T.comp (T.cap x x) (T.treeLeft x 1 1 x i) := by
  simp only [capKernel,Frontier.denote,Finsupp.linearCombination_single]
  exact (T.cap_serial_local D hδ A hA h4 hδA hΔ x i hi).symm

/-- Arbitrary sparse weights and collisions, with no per-source semantic
hypothesis: each local equality is the native crossing theorem above. -/
theorem exchange_sparse_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x a b y : ℕ) (sign : Bool) (f : ℕ →₀ K)
    (hf : ∀ i ∈ f.support, TLCat.Adm x a i ∧ TLCat.Adm i b y) :
    Frontier.denote (T.swappedLeft x a b y) (Frontier.step (exchangeKernel A x a b y sign) f) =
      T.comp (T.Xab (if sign then A else A⁻¹) (x+a+b) x a b)
        (Frontier.denote (T.treeLeft x a b y) f) := by
  let L := (Frontier.denote (T.swappedLeft x a b y)).comp (Frontier.step (exchangeKernel A x a b y sign))
  let R := (T.compL (T.Xab (if sign then A else A⁻¹) (x+a+b) x a b)).comp
    (Frontier.denote (T.treeLeft x a b y))
  change L f = R f
  rw [linear_expansion L f,linear_expansion R f]
  apply Finset.sum_congr rfl
  intro i hi
  change f i • L (Finsupp.single i 1) = f i • R (Finsupp.single i 1)
  apply congrArg (fun v => f i • v)
  simpa [L,R,Frontier.step,Frontier.denote,TLCat.compL] using
    exchangeKernel_sound T D hδ A hA h4 hδA hΔ x a b y i sign (hf i hi)


/-- The runtime delta(1) is the native loop parameter. -/
theorem loop_one (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A) : Engine.loop A 1 = T.δ := by
  rw [← Δ_eq_loop' A hA h4 hδA]
  rfl

theorem cap_sparse_sound (T : TLCat.{u} K) (D : T.Dagger) (hδ : T.δ ≠ 0)
    (A : K) (hA : A ≠ 0) (h4 : A^(2:ℤ)-A^(-2:ℤ) ≠ 0) (hδA : T.HδB A)
    (hΔ : ∀ k, JW.Δ T.δ k ≠ 0) (x : ℕ) (f : ℕ →₀ K)
    (hf : ∀ i ∈ f.support, TLCat.Adm x 1 i ∧ TLCat.Adm i 1 x) :
    Frontier.denote (fun _ : Unit => T.f x x)
      (Frontier.step (capKernel A (Engine.loop A 1) x) f) =
      T.comp (T.cap x x) (Frontier.denote (T.treeLeft x 1 1 x) f) := by
  rw [loop_one T A hA h4 hδA]
  let L := (Frontier.denote (fun _ : Unit => T.f x x)).comp (Frontier.step (capKernel A T.δ x))
  let R := (T.compL (T.cap x x)).comp (Frontier.denote (T.treeLeft x 1 1 x))
  change L f = R f
  rw [linear_expansion L f,linear_expansion R f]
  apply Finset.sum_congr rfl
  intro i hi
  change f i • L (Finsupp.single i 1) = f i • R (Finsupp.single i 1)
  apply congrArg (fun v => f i • v)
  simpa [L,R,Frontier.step,Frontier.denote,TLCat.compL] using
    capKernel_sound T D hδ A hA h4 hδA hΔ x i (hf i hi)

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.exchange_sparse_sound
#print axioms JonesRec.SkeinUV.Serial.cupKernel_sound

#print axioms JonesRec.SkeinUV.Serial.cap_sparse_sound
#print axioms JonesRec.SkeinUV.Serial.exchange_filtered
#print axioms JonesRec.SkeinUV.Serial.exchangeKernel_filtered
#print axioms JonesRec.SkeinUV.Serial.cupKernel_filtered
