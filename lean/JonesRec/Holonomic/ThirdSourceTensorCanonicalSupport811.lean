import JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811

/-! Structural zeros of the actual canceled core matrix.
These identities do not infer zeros from an exported sparse table and need
no regularity assumptions: they follow from the actual matrix definitions. -/
namespace JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]

theorem coreWeight_lower_leaf_zero (kind : Fin 2) (v N Y Z : K)
    (r s : Fin 22) (hr : (coreBits r).2 = 1) (hs : (coreBits s).2 = 0) :
    coreWeight kind v N Y Z r s = 0 := by
  have hsr : s ≠ r := by
    intro h
    have hb := congrArg (fun t : Fin 22 => (coreBits t).2) h
    rw [hs, hr] at hb
    exact (by decide : (0 : Fin 2) ≠ 1) hb
  simp [coreWeight, coreProduct, hr, hs, hsr,
    ThirdSourceIndex811.nodeFlat, ChannelState811.upper]

theorem directScalar_last_zero (kind : Fin 2) (v N Y : K) (i : Fin 8) :
    directScalar kind v N Y i 10 = 0 := by
  simp [directScalar]

theorem childScalar_off_last_zero (kind : Fin 2) (v N Y : K)
    (j : Fin 11) (hj : j ≠ 10) :
    childScalar kind v N Y j = 0 := by
  simp [childScalar, hj]

#print axioms coreWeight_lower_leaf_zero
#print axioms directScalar_last_zero
#print axioms childScalar_off_last_zero
end
end JonesRec.Holonomic.ThirdSourceTensorCanonicalBinding811
