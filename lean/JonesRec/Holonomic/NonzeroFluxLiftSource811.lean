import JonesRec.Holonomic.NonzeroFluxLiftData811
import JonesRec.Holonomic.ChannelFlux811

namespace JonesRec.Holonomic.NonzeroFluxLiftSource811
noncomputable section
open scoped BigOperators
open NonzeroFluxLiftData811
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem indexRatio_closed (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0) (hV : V ≠ 0)
    (hd : v^2-1 ≠ 0) (hm : V^2-N^2 ≠ 0) (hp : v^4*N^2*V^2-1 ≠ 0)
    (hs : v^2*V^2-1 ≠ 0) :
    WeightedChannelRational811.indexRatio v N V =
      N^2*V^4*(v^2-1)^4/((v^2*V^2-1)^2*(V^2-N^2)*(v^4*N^2*V^2-1)) := by
  unfold WeightedChannelRational811.indexRatio QSeries.Q
  have hb : -(v^4*N^2*V^4)+v^4*N^4*V^2-N^2+V^2 ≠ 0 := by
    convert neg_ne_zero.mpr (mul_ne_zero hm hp) using 1 <;> ring
  field_simp [hv,hN,hV,hd,hm,hp,hs]
  ring_nf at hb ⊢
  field_simp (disch := solve | assumption | (convert hb using 1 <;> ring) | (convert hp using 1 <;> ring))
  all_goals ring

theorem bind_a0 (v N V1 V2 V3 : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0) (h3 : V3 ≠ 0)
    (hd : v^2-1 ≠ 0) (hg : Regular v N (V1^2) (V2^2) (V3^2)) :
    FirstAxisSourceRow811.coefficient v N V1 V2 0 0 = a0 v N (V1^2) (V2^2) (V3^2) := by
  rcases hg with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
  simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one] at *
  have hh : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero g4 g5 using 1 <;> ring
  have gm : V1^2-N^2 ≠ 0 := by
    convert g8 using 1 <;> ring
  have gp : v^4*N^2*V1^2-1 ≠ 0 := by
    convert g6 using 1 <;> ring
  have gs : v^2*V1^2-1 ≠ 0 := by
    convert g7 using 1 <;> ring
  unfold FirstAxisSourceRow811.coefficient
  rw [indexRatio_closed _ _ _ hv hN h1 hd gm gp gs,a0_factored]
  simp only [ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,
    ChannelState811.upper,Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one]
  dsimp
  simp only [neg_one_mul,neg_add_eq_sub,← sub_eq_add_neg] at *
  field_simp [hv,hN,h1,h2,h3,hd,gm,gp,gs,hh,g0,g1,g2,g3,g4,g5,g6,g7,g8]
  ring_nf
  field_simp (disch := solve | assumption | (convert mul_ne_zero gs gp using 1 <;> ring) | (convert gp using 1 <;> ring))
  all_goals ring

theorem bind_a4 (v N V1 V2 V3 : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0) (h3 : V3 ≠ 0)
    (hd : v^2-1 ≠ 0) (hg : Regular v N (V1^2) (V2^2) (V3^2)) :
    FirstAxisSourceRow811.coefficient v N V1 V2 0 1 = a4 v N (V1^2) (V2^2) (V3^2) := by
  rcases hg with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
  simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one] at *
  have hh : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero g4 g5 using 1 <;> ring
  have gm : V1^2-N^2 ≠ 0 := by
    convert g8 using 1 <;> ring
  have gp : v^4*N^2*V1^2-1 ≠ 0 := by
    convert g6 using 1 <;> ring
  have gs : v^2*V1^2-1 ≠ 0 := by
    convert g7 using 1 <;> ring
  unfold FirstAxisSourceRow811.coefficient
  rw [indexRatio_closed _ _ _ hv hN h1 hd gm gp gs,a4_factored]
  simp only [ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,
    ChannelState811.upper,Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one]
  dsimp
  simp only [neg_one_mul,neg_add_eq_sub,← sub_eq_add_neg] at *
  field_simp [hv,hN,h1,h2,h3,hd,gm,gp,gs,hh,g0,g1,g2,g3,g4,g5,g6,g7,g8]
  all_goals ring

theorem bind_a8 (v N V1 V2 V3 : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0) (h3 : V3 ≠ 0)
    (hd : v^2-1 ≠ 0) (hg : Regular v N (V1^2) (V2^2) (V3^2)) :
    FirstAxisSourceRow811.coefficient v N V1 V2 1 0 = a8 v N (V1^2) (V2^2) (V3^2) := by
  rcases hg with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
  simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one] at *
  have hh : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero g4 g5 using 1 <;> ring
  have gm : V1^2-N^2 ≠ 0 := by
    convert g8 using 1 <;> ring
  have gp : v^4*N^2*V1^2-1 ≠ 0 := by
    convert g6 using 1 <;> ring
  have gs : v^2*V1^2-1 ≠ 0 := by
    convert g7 using 1 <;> ring
  unfold FirstAxisSourceRow811.coefficient
  rw [indexRatio_closed _ _ _ hv hN h1 hd gm gp gs,a8_factored]
  simp only [ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,
    ChannelState811.upper,Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one]
  dsimp
  simp only [neg_one_mul,neg_add_eq_sub,← sub_eq_add_neg] at *
  field_simp [hv,hN,h1,h2,h3,hd,gm,gp,gs,hh,g0,g1,g2,g3,g4,g5,g6,g7,g8]
  all_goals ring

theorem bind_a12 (v N V1 V2 V3 : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0) (h3 : V3 ≠ 0)
    (hd : v^2-1 ≠ 0) (hg : Regular v N (V1^2) (V2^2) (V3^2)) :
    FirstAxisSourceRow811.coefficient v N V1 V2 1 1 = a12 v N (V1^2) (V2^2) (V3^2) := by
  rcases hg with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
  simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one] at *
  have hh : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero g4 g5 using 1 <;> ring
  have gm : V1^2-N^2 ≠ 0 := by
    convert g8 using 1 <;> ring
  have gp : v^4*N^2*V1^2-1 ≠ 0 := by
    convert g6 using 1 <;> ring
  have gs : v^2*V1^2-1 ≠ 0 := by
    convert g7 using 1 <;> ring
  unfold FirstAxisSourceRow811.coefficient
  rw [indexRatio_closed _ _ _ hv hN h1 hd gm gp gs,a12_factored]
  simp only [ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,
    ChannelState811.upper,Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one]
  dsimp
  simp only [neg_one_mul,neg_add_eq_sub,← sub_eq_add_neg] at *
  field_simp [hv,hN,h1,h2,h3,hd,gm,gp,gs,hh,g0,g1,g2,g3,g4,g5,g6,g7,g8]
  all_goals ring

theorem bind_o0 (v N V1 V2 V3 : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0) (h3 : V3 ≠ 0)
    (hd : v^2-1 ≠ 0) (hg : Regular v N (V1^2) (V2^2) (V3^2)) :
    (WeightedChannelRational811.indexRatio v N V2 * ChannelLocalRational811.nodeKExpanded false v N V2 V1 0 0 * ChannelLocalRational811.nodeKExpanded true v N V2 V3 0 0) = o0 v N (V1^2) (V2^2) (V3^2) := by
  rcases hg with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
  simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one] at *
  have hh : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero g4 g5 using 1 <;> ring
  have gm : V2^2-N^2 ≠ 0 := by
    convert g1 using 1 <;> ring
  have gp : v^4*N^2*V2^2-1 ≠ 0 := by
    convert g3 using 1 <;> ring
  have gs : v^2*V2^2-1 ≠ 0 := by
    convert g2 using 1 <;> ring
  rw [indexRatio_closed _ _ _ hv hN h2 hd gm gp gs,o0_factored]
  simp only [ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,
    ChannelState811.upper,Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one]
  dsimp
  simp only [neg_one_mul,neg_add_eq_sub,← sub_eq_add_neg] at *
  field_simp [hv,hN,h1,h2,h3,hd,gm,gp,gs,hh,g0,g1,g2,g3,g4,g5,g6,g7,g8]
  all_goals ring

theorem bind_o2 (v N V1 V2 V3 : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0) (h3 : V3 ≠ 0)
    (hd : v^2-1 ≠ 0) (hg : Regular v N (V1^2) (V2^2) (V3^2)) :
    (WeightedChannelRational811.indexRatio v N V2 * ChannelLocalRational811.nodeKExpanded false v N V2 V1 0 0 * ChannelLocalRational811.nodeKExpanded true v N V2 V3 0 1) = o2 v N (V1^2) (V2^2) (V3^2) := by
  rcases hg with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
  simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one] at *
  have hh : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero g4 g5 using 1 <;> ring
  have gm : V2^2-N^2 ≠ 0 := by
    convert g1 using 1 <;> ring
  have gp : v^4*N^2*V2^2-1 ≠ 0 := by
    convert g3 using 1 <;> ring
  have gs : v^2*V2^2-1 ≠ 0 := by
    convert g2 using 1 <;> ring
  rw [indexRatio_closed _ _ _ hv hN h2 hd gm gp gs,o2_factored]
  simp only [ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,
    ChannelState811.upper,Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one]
  dsimp
  simp only [neg_one_mul,neg_add_eq_sub,← sub_eq_add_neg] at *
  field_simp [hv,hN,h1,h2,h3,hd,gm,gp,gs,hh,g0,g1,g2,g3,g4,g5,g6,g7,g8]
  all_goals ring

theorem bind_o4 (v N V1 V2 V3 : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0) (h3 : V3 ≠ 0)
    (hd : v^2-1 ≠ 0) (hg : Regular v N (V1^2) (V2^2) (V3^2)) :
    (WeightedChannelRational811.indexRatio v N V2 * ChannelLocalRational811.nodeKExpanded false v N V2 V1 0 1 * ChannelLocalRational811.nodeKExpanded true v N V2 V3 0 0) = o4 v N (V1^2) (V2^2) (V3^2) := by
  rcases hg with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
  simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one] at *
  have hh : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero g4 g5 using 1 <;> ring
  have gm : V2^2-N^2 ≠ 0 := by
    convert g1 using 1 <;> ring
  have gp : v^4*N^2*V2^2-1 ≠ 0 := by
    convert g3 using 1 <;> ring
  have gs : v^2*V2^2-1 ≠ 0 := by
    convert g2 using 1 <;> ring
  rw [indexRatio_closed _ _ _ hv hN h2 hd gm gp gs,o4_factored]
  simp only [ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,
    ChannelState811.upper,Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one]
  dsimp
  simp only [neg_one_mul,neg_add_eq_sub,← sub_eq_add_neg] at *
  field_simp [hv,hN,h1,h2,h3,hd,gm,gp,gs,hh,g0,g1,g2,g3,g4,g5,g6,g7,g8]
  all_goals ring

theorem bind_o6 (v N V1 V2 V3 : K)
    (hv : v ≠ 0) (hN : N ≠ 0) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0) (h3 : V3 ≠ 0)
    (hd : v^2-1 ≠ 0) (hg : Regular v N (V1^2) (V2^2) (V3^2)) :
    (WeightedChannelRational811.indexRatio v N V2 * ChannelLocalRational811.nodeKExpanded false v N V2 V1 0 1 * ChannelLocalRational811.nodeKExpanded true v N V2 V3 0 1) = o6 v N (V1^2) (V2^2) (V3^2) := by
  rcases hg with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
  simp only [d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one] at *
  have hh : v^6*N^4-1 ≠ 0 := by
    convert mul_ne_zero g4 g5 using 1 <;> ring
  have gm : V2^2-N^2 ≠ 0 := by
    convert g1 using 1 <;> ring
  have gp : v^4*N^2*V2^2-1 ≠ 0 := by
    convert g3 using 1 <;> ring
  have gs : v^2*V2^2-1 ≠ 0 := by
    convert g2 using 1 <;> ring
  rw [indexRatio_closed _ _ _ hv hN h2 hd gm gp gs,o6_factored]
  simp only [ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,
    ChannelState811.upper,Matrix.cons_val_zero,Matrix.cons_val_one,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one]
  dsimp
  simp only [neg_one_mul,neg_add_eq_sub,← sub_eq_add_neg] at *
  field_simp [hv,hN,h1,h2,h3,hd,gm,gp,gs,hh,g0,g1,g2,g3,g4,g5,g6,g7,g8]
  ring

abbrev Coordinate := Fin 4 → Fin 2
def coord (i j a b : Fin 2) : Coordinate := ![i,j,a,b]

private theorem tensorK2_row (A B : Matrix (Fin 2) (Fin 2) K) :
    ChannelTensorState.tensorMatrix ![1,A,B,1] (coord 0 0 0 0) =
      fun d => (if d = coord 0 0 0 0 then A 0 0*B 0 0 else 0) +
        (if d = coord 0 0 1 0 then A 0 0*B 0 1 else 0) +
        (if d = coord 0 1 0 0 then A 0 1*B 0 0 else 0) +
        (if d = coord 0 1 1 0 then A 0 1*B 0 1 else 0) := by
  classical
  ext d
  have hd : d = ![d 0,d 1,d 2,d 3] := by
    ext i; fin_cases i <;> rfl
  rw [hd]
  generalize d 0 = i, d 1 = j, d 2 = a, d 3 = b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [ChannelTensorState.tensorMatrix,coord,Fin.prod_univ_succ,
      funext_iff,Fin.forall_fin_succ]

theorem tensorK2_action (A B : Matrix (Fin 2) (Fin 2) K) (s : Coordinate → K) :
    (ChannelTensorState.tensorMatrix ![1,A,B,1]).mulVec s (coord 0 0 0 0) =
      A 0 0*B 0 0*s (coord 0 0 0 0) +
      A 0 0*B 0 1*s (coord 0 0 1 0) +
      A 0 1*B 0 0*s (coord 0 1 0 0) +
      A 0 1*B 0 1*s (coord 0 1 1 0) := by
  classical
  simp only [Matrix.mulVec,dotProduct,tensorK2_row,add_mul,Finset.sum_add_distrib]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem regular_lattice (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (h1 : k1 < n) (h2 : k2 < n) :
    Regular v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hxy (k : ℕ) (hk : k < n) : -(v^n)^2+(v^k)^2 ≠ 0 := by
    rw [neg_add_eq_sub,← pow_mul,← pow_mul]
    exact QSeries.RacahNewton.power_difference_ne v _ _ (by omega)
  have hs (k : ℕ) : v^2*(v^k)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hp (k : ℕ) : v^4*(v^n)^2*(v^k)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hh : (v^3*(v^n)^2-1)*(v^3*(v^n)^2+1) ≠ 0 := by
    have hh : v^(6+4*n)-1 ≠ 0 := QSeries.RacahNewton.power_minus_ne v _ (by omega)
    convert hh using 1
    rw [show 6+4*n = 6+n*4 by omega,pow_add,pow_mul]
    ring
  simp only [Regular,d0,d1,d2,d3,d4,d5,d6,d7,d8,one_mul,pow_one]
  exact ⟨pow_ne_zero _ (pow_ne_zero _ hv),by simpa using hxy k2 h2,
    by simpa [sub_eq_add_neg] using hs k2,
    by simpa [sub_eq_add_neg] using hp k2,
    by simpa [sub_eq_add_neg] using (mul_ne_zero_iff.mp hh).1,
    (mul_ne_zero_iff.mp hh).2,
    by simpa [sub_eq_add_neg] using hp k1,
    by simpa [sub_eq_add_neg] using hs k1,by simpa using hxy k1 h1⟩

theorem actual_K2 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk1 : k1 < n) (hk2 : k2 < n) :
    WeightedChannelState811.state v n k1 (k2+1) k3 (coord 0 0 0 0) =
      o0 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 0 0) +
      o2 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 1 0) +
      o4 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 0 0) +
      o6 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 1 0) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd := QSeries.RacahNewton.power_minus_ne v 2 (by omega)
  have hg := regular_lattice v n k1 k2 k3 hk1 hk2
  rw [← bind_o0 _ _ _ _ _ hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd hg,
    ← bind_o2 _ _ _ _ _ hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd hg,
    ← bind_o4 _ _ _ _ _ hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd hg,
    ← bind_o6 _ _ _ _ _ hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd hg]
  rw [WeightedChannelRational811.state_k2 v n k1 k2 k3 hk2]
  change (∑ d, (WeightedChannelRational811.indexRatio v (v^n) (v^k2) *
    ChannelTensorState.tensorMatrix _ (coord 0 0 0 0) d) * _) = _
  simp only [mul_assoc,← Finset.mul_sum]
  rw [show (∑ d, ChannelTensorState.tensorMatrix
    ![1,ChannelLocalRational811.nodeKExpanded false v (v^n) (v^k2) (v^k1),
      ChannelLocalRational811.nodeKExpanded true v (v^n) (v^k2) (v^k3),1]
      (coord 0 0 0 0) d * WeightedChannelState811.state v n k1 k2 k3 d) = _
    from tensorK2_action _ _ _]
  ring

theorem actual_K1 (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk1 : k1 < n) (hk2 : k2 < n) (a b : Fin 2) :
    WeightedChannelState811.state v n (k1+1) k2 k3 (coord 0 0 a b) =
      a0 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 a b) +
      a4 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 a b) +
      a8 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 1 0 a b) +
      a12 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
        WeightedChannelState811.state v n k1 k2 k3 (coord 1 1 a b) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd := QSeries.RacahNewton.power_minus_ne v 2 (by omega)
  have hg := regular_lattice v n k1 k2 k3 hk1 hk2
  rw [← bind_a0 _ _ _ _ _ hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd hg,
    ← bind_a4 _ _ _ _ _ hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd hg,
    ← bind_a8 _ _ _ _ _ hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd hg,
    ← bind_a12 _ _ _ _ _ hv (pow_ne_zero _ hv) (pow_ne_zero _ hv)
    (pow_ne_zero _ hv) (pow_ne_zero _ hv) hd hg]
  exact FirstAxisSourceRow811.actual_source_row v n k1 k2 k3 hk1 a b

/-- The shifted flux has the same denominator as the unshifted flux. In
particular k1=n-1 does not require a false k1+1<n side condition. -/
theorem flux_denominators_regular (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk1 : k1 < n) (hk2 : k2 < n) :
    f0Den v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) ≠ 0 ∧
    f2Den v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) ≠ 0 ∧
    f0Den v (v^n) ((v^(k1+1))^2) ((v^k2)^2) ((v^k3)^2) ≠ 0 ∧
    f2Den v (v^n) ((v^(k1+1))^2) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
  have hg := regular_lattice v n k1 k2 k3 hk1 hk2
  have h0 := f0_den_ne _ _ _ _ _ hg
  have h2 := f2_den_ne _ _ _ _ _ hg
  exact ⟨h0,h2,h0,h2⟩

/-- The serialized correction has two physical source components, zero and two. -/
def flux (v : K) (n k1 k2 k3 : ℕ) : K :=
  f0 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
    WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 0 0) +
  f2 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
    WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 1 0)

/-- One full nonzero-flux quotient lift. All six serialized higher-coordinate
terms remain in the conclusion, and both divided transports use strict interiors. -/
theorem actual_lift (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (hk1 : k1 < n) (hk2 : k2 < n) :
    WeightedChannelState811.state v n k1 (k2+1) k3 (coord 0 0 0 0) -
      (flux v n (k1+1) k2 k3 - flux v n k1 k2 k3) =
    r0 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
      WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 0 0) +
    r2 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
      WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 1 0) +
    h4 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
      WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 0 0) +
    h6 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
      WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 1 0) +
    h8 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
      WeightedChannelState811.state v n k1 k2 k3 (coord 1 0 0 0) +
    h10 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
      WeightedChannelState811.state v n k1 k2 k3 (coord 1 0 1 0) +
    h12 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
      WeightedChannelState811.state v n k1 k2 k3 (coord 1 1 0 0) +
    h14 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) *
      WeightedChannelState811.state v n k1 k2 k3 (coord 1 1 1 0) := by
  have hg := regular_lattice v n k1 k2 k3 hk1 hk2
  have he : (v^(k1+1))^2 = v^2*(v^k1)^2 := by rw [show v^(k1+1)=v^k1*v from pow_succ v k1,mul_pow]; ring
  unfold flux
  rw [actual_K2 v n k1 k2 k3 hk1 hk2,
    actual_K1 v n k1 k2 k3 hk1 hk2 0 0,
    actual_K1 v n k1 k2 k3 hk1 hk2 1 0,he]
  linear_combination
    identity0 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) hg *
      WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 0 0) +
    identity2 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) hg *
      WeightedChannelState811.state v n k1 k2 k3 (coord 0 0 1 0) +
    identity4 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) hg *
      WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 0 0) +
    identity6 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) hg *
      WeightedChannelState811.state v n k1 k2 k3 (coord 0 1 1 0) +
    identity8 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) hg *
      WeightedChannelState811.state v n k1 k2 k3 (coord 1 0 0 0) +
    identity10 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) hg *
      WeightedChannelState811.state v n k1 k2 k3 (coord 1 0 1 0) +
    identity12 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) hg *
      WeightedChannelState811.state v n k1 k2 k3 (coord 1 1 0 0) +
    identity14 v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) hg *
      WeightedChannelState811.state v n k1 k2 k3 (coord 1 1 1 0)

#print axioms flux_denominators_regular
#print axioms actual_lift
#print axioms actual_K1
#print axioms actual_K2
#print axioms regular_lattice
end
end JonesRec.Holonomic.NonzeroFluxLiftSource811
