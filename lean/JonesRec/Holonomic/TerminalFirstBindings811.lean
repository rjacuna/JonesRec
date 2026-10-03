import JonesRec.Holonomic.TerminalFirstGuards811
import JonesRec.Holonomic.TerminalFirstTransport811

/-! Pure literal source comparisons. U4 is the canceled unweighted
pair and is compared with the independently proved actual channel
matrix. Eneg and the literal Hgen tensor bridge retain original
coordinates. No source vanishing or raw weighted endpoint is used. -/
namespace JonesRec.Holonomic.TerminalFirstBindings811
open TerminalFirstRecipes811 Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem denominator_binding46 (v N X : K) :
    eval ![v,N,X] originalDenominator46=denominatorProduct46 v N X := by
  simp [originalDenominator46,denominatorProduct46,
    TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_binding47 (v N X : K) :
    eval ![v,N,X] originalDenominator47=denominatorProduct47 v N X := by
  simp [originalDenominator47,denominatorProduct47,
    TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_binding48 (v N X : K) :
    eval ![v,N,X] originalDenominator48=denominatorProduct48 v N X := by
  simp [originalDenominator48,denominatorProduct48,
    TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_binding49 (v N X : K) :
    eval ![v,N,X] originalDenominator49=denominatorProduct49 v N X := by
  simp [originalDenominator49,denominatorProduct49,
    TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_binding50 (v N X : K) :
    eval ![v,N,X] originalDenominator50=denominatorProduct50 v N X := by
  simp [originalDenominator50,denominatorProduct50,
    TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_binding51 (v N X : K) :
    eval ![v,N,X] originalDenominator51=denominatorProduct51 v N X := by
  simp [originalDenominator51,denominatorProduct51,
    TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_binding52 (v N X : K) :
    eval ![v,N,X] originalDenominator52=denominatorProduct52 v N X := by
  simp [originalDenominator52,denominatorProduct52,
    TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_binding53 (v N X : K) :
    eval ![v,N,X] originalDenominator53=denominatorProduct53 v N X := by
  simp [originalDenominator53,denominatorProduct53,
    TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_binding54 (v N X : K) :
    eval ![v,N,X] originalDenominator54=denominatorProduct54 v N X := by
  simp [originalDenominator54,denominatorProduct54,
    TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem denominator_binding65 (v N X : K) :
    eval ![v,N,X] originalDenominator65=denominatorProduct65 v N X := by
  simp [originalDenominator65,denominatorProduct65,
    TerminalFirstGuards811.factor_binding,eval] <;> ring
theorem original_one (v N X : K) : originalValue v N X 64=1 := by
  change eval ![v,N,X] originalNumerator64/eval ![v,N,X] originalDenominator64=1
  simp [originalNumerator64,originalDenominator64,eval]
theorem unweighted_pair_binding (v N V : K) (h : Regular v N (V^2)) :
    unweightedPair4 v N (V^2)=TerminalFirstTransport811.expandedMatrix4 v N V := by
  have f0 : V^2 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 0 (by decide)
  have f5 : v^3*N^2-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 5 (by decide)
  have f6 : v^3*N^2+1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 6 (by decide)
  have f15 : N ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 15 (by decide)
  have f16 : v ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 16 (by decide)
  have f17 : v-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 17 (by decide)
  have f18 : v+1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 18 (by decide)
  have hd : v^2-1 ≠ 0 := by
    convert mul_ne_zero f17 f18 using 1 <;> ring
  have hp : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero f5 f6 using 1 <;> ring
  have hV : V ≠ 0 := by
    intro hz
    exact f0 (by simp [hz])
  ext r c
  fin_cases r <;> fin_cases c
  · change eval ![v,N,V^2] originalNumerator46/eval ![v,N,V^2] originalDenominator46 =
      TerminalFirstTransport811.expandedMatrix4 v N V 0 0
    rw [denominator_binding46]
    simp [originalNumerator46,denominatorProduct46,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,
      ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hV
    )
    ring
  · change eval ![v,N,V^2] originalNumerator47/eval ![v,N,V^2] originalDenominator47 =
      TerminalFirstTransport811.expandedMatrix4 v N V 0 1
    rw [denominator_binding47]
    simp [originalNumerator47,denominatorProduct47,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,
      ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hV
    )
    ring
  · change eval ![v,N,V^2] originalNumerator48/eval ![v,N,V^2] originalDenominator48 =
      TerminalFirstTransport811.expandedMatrix4 v N V 0 2
    rw [denominator_binding48]
    simp [originalNumerator48,denominatorProduct48,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,
      ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hV
    )
    ring
  · change eval ![v,N,V^2] originalNumerator49/eval ![v,N,V^2] originalDenominator49 =
      TerminalFirstTransport811.expandedMatrix4 v N V 0 3
    rw [denominator_binding49]
    simp [originalNumerator49,denominatorProduct49,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,
      ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hV
    )
    ring
  · simp [unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,unweightedPair4Ids2,unweightedPair4Ids3,valueOpt,TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
  · change eval ![v,N,V^2] originalNumerator50/eval ![v,N,V^2] originalDenominator50 =
      TerminalFirstTransport811.expandedMatrix4 v N V 1 1
    rw [denominator_binding50]
    simp [originalNumerator50,denominatorProduct50,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,
      ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hV
    )
    ring
  · simp [unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,unweightedPair4Ids2,unweightedPair4Ids3,valueOpt,TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
  · change eval ![v,N,V^2] originalNumerator51/eval ![v,N,V^2] originalDenominator51 =
      TerminalFirstTransport811.expandedMatrix4 v N V 1 3
    rw [denominator_binding51]
    simp [originalNumerator51,denominatorProduct51,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,
      ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hV
    )
    ring
  · simp [unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,unweightedPair4Ids2,unweightedPair4Ids3,valueOpt,TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
  · simp [unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,unweightedPair4Ids2,unweightedPair4Ids3,valueOpt,TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
  · change eval ![v,N,V^2] originalNumerator52/eval ![v,N,V^2] originalDenominator52 =
      TerminalFirstTransport811.expandedMatrix4 v N V 2 2
    rw [denominator_binding52]
    simp [originalNumerator52,denominatorProduct52,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,
      ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hV
    )
    ring
  · change eval ![v,N,V^2] originalNumerator53/eval ![v,N,V^2] originalDenominator53 =
      TerminalFirstTransport811.expandedMatrix4 v N V 2 3
    rw [denominator_binding53]
    simp [originalNumerator53,denominatorProduct53,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,
      ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hV
    )
    ring
  · simp [unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,unweightedPair4Ids2,unweightedPair4Ids3,valueOpt,TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
  · simp [unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,unweightedPair4Ids2,unweightedPair4Ids3,valueOpt,TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
  · simp [unweightedPair4,unweightedPair4Ids,unweightedPair4Ids0,unweightedPair4Ids1,unweightedPair4Ids2,unweightedPair4Ids3,valueOpt,TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
  · change eval ![v,N,V^2] originalNumerator54/eval ![v,N,V^2] originalDenominator54 =
      TerminalFirstTransport811.expandedMatrix4 v N V 3 3
    rw [denominator_binding54]
    simp [originalNumerator54,denominatorProduct54,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,
      ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hV
    )
    ring
theorem negative_embedding_binding (v N X : K) (h : Regular v N X) :
    negativeEmbedding4 v N X=TerminalFirstState811.negativeEmbedding v N X := by
  have f0 : X ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 0 (by decide)
  have f5 : v^3*N^2-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 5 (by decide)
  have f6 : v^3*N^2+1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 6 (by decide)
  have f15 : N ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 15 (by decide)
  have f16 : v ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 16 (by decide)
  have f17 : v-1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 17 (by decide)
  have f18 : v+1 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 18 (by decide)
  have hd : v^2-1 ≠ 0 := by
    convert mul_ne_zero f17 f18 using 1 <;> ring
  have hp : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero f5 f6 using 1 <;> ring
  have f19 : X-v^2*N^2 ≠ 0 := by
    simpa [TerminalFirstGuards811.factor_binding] using
      h.nonzero 19 (by decide)
  have hf : v^2*N^2-X ≠ 0 := by
    convert neg_ne_zero.mpr f19 using 1 <;> ring
  ext r c
  fin_cases r <;> fin_cases c
  · simp [negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,negativeEmbedding4Ids1,
      negativeEmbedding4Ids2,negativeEmbedding4Ids3,valueOpt,original_one,
      TerminalFirstState811.negativeEmbedding,TerminalFirstState811.pairBits,
      finProdFinEquiv,Fin.divNat,Fin.modNat]
  · simp [negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,negativeEmbedding4Ids1,
      negativeEmbedding4Ids2,negativeEmbedding4Ids3,valueOpt,original_one,
      TerminalFirstState811.negativeEmbedding,TerminalFirstState811.pairBits,
      finProdFinEquiv,Fin.divNat,Fin.modNat]
  · change eval ![v,N,X] originalNumerator65/eval ![v,N,X] originalDenominator65 =
      TerminalFirstState811.negativeEmbedding v N X 1 0
    rw [denominator_binding65]
    simp [originalNumerator65,denominatorProduct65,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstState811.negativeEmbedding,SecondSourceTerminalPoint811.negativeRatio,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hf
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f19
    )
    ring
  · simp [negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,negativeEmbedding4Ids1,
      negativeEmbedding4Ids2,negativeEmbedding4Ids3,valueOpt,original_one,
      TerminalFirstState811.negativeEmbedding,TerminalFirstState811.pairBits,
      finProdFinEquiv,Fin.divNat,Fin.modNat]
  · simp [negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,negativeEmbedding4Ids1,
      negativeEmbedding4Ids2,negativeEmbedding4Ids3,valueOpt,original_one,
      TerminalFirstState811.negativeEmbedding,TerminalFirstState811.pairBits,
      finProdFinEquiv,Fin.divNat,Fin.modNat]
  · simp [negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,negativeEmbedding4Ids1,
      negativeEmbedding4Ids2,negativeEmbedding4Ids3,valueOpt,original_one,
      TerminalFirstState811.negativeEmbedding,TerminalFirstState811.pairBits,
      finProdFinEquiv,Fin.divNat,Fin.modNat]
  · simp [negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,negativeEmbedding4Ids1,
      negativeEmbedding4Ids2,negativeEmbedding4Ids3,valueOpt,original_one,
      TerminalFirstState811.negativeEmbedding,TerminalFirstState811.pairBits,
      finProdFinEquiv,Fin.divNat,Fin.modNat]
  · change eval ![v,N,X] originalNumerator65/eval ![v,N,X] originalDenominator65 =
      TerminalFirstState811.negativeEmbedding v N X 3 1
    rw [denominator_binding65]
    simp [originalNumerator65,denominatorProduct65,eval,TerminalFirstGuards811.factor_binding,
      TerminalFirstState811.negativeEmbedding,SecondSourceTerminalPoint811.negativeRatio,
      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]
    field_simp (discharger := first
      | field_simp_discharge
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f0
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f5
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f6
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f15
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f16
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f17
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f18
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hd
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hp
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using hf
      | simpa only [mul_comm,mul_left_comm,mul_assoc] using f19
    )
    ring
theorem original_hgen_tensor (v N : K) (r : Fin 4) (c : Fin 16) :
    originalHgen4x16 v N r c =
      scalarConstraint2x8 v N ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm r).1
        ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm c).1 *
        (if ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm r).2=
          ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm c).2 then 1 else 0) := by
  fin_cases r <;> fin_cases c <;>
    simp [originalHgen4x16,originalHgen4x16Ids,originalHgen4x16Ids0,originalHgen4x16Ids1,originalHgen4x16Ids2,originalHgen4x16Ids3,
      scalarConstraint2x8,scalarConstraint2x8Ids,scalarConstraint2x8Ids0,scalarConstraint2x8Ids1,
      valueOpt,finProdFinEquiv,Fin.divNat,Fin.modNat]
#print axioms unweighted_pair_binding
#print axioms negative_embedding_binding
#print axioms original_hgen_tensor
end
end JonesRec.Holonomic.TerminalFirstBindings811
