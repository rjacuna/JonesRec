import JonesRec.Skein.K811PhysicalOffset1LiteralGuards
import JonesRec.Skein.K811PhysicalOffset1Representative14
namespace JonesRec.Skein.K811PhysicalOffset1LiteralDomain
open K811PhysicalOffset1Literals K811PhysicalOffset1LiteralGuards
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
theorem literal_fraction_regular (i : ℕ) (v N Z : K) (h : OriginalRegular v N Z) :
    Recon.RationalCircuit.Regular ![v,N,Z] (literalFraction i) := by
  unfold literalFraction
  split <;> first
  | exact fraction_regular_0 v N Z h
  | exact fraction_regular_1 v N Z h
  | exact fraction_regular_2 v N Z h
  | exact fraction_regular_3 v N Z h
  | exact fraction_regular_4 v N Z h
  | exact fraction_regular_5 v N Z h
  | exact fraction_regular_6 v N Z h
  | exact fraction_regular_7 v N Z h
  | exact fraction_regular_8 v N Z h
  | exact fraction_regular_9 v N Z h
  | exact fraction_regular_10 v N Z h
  | exact fraction_regular_11 v N Z h
  | exact fraction_regular_12 v N Z h
  | exact fraction_regular_13 v N Z h
  | exact fraction_regular_14 v N Z h
  | exact fraction_regular_15 v N Z h
  | exact fraction_regular_16 v N Z h
  | exact fraction_regular_17 v N Z h
  | exact fraction_regular_18 v N Z h
  | exact fraction_regular_19 v N Z h
  | exact fraction_regular_20 v N Z h
  | exact fraction_regular_21 v N Z h
  | exact fraction_regular_22 v N Z h
  | exact fraction_regular_23 v N Z h
  | exact fraction_regular_24 v N Z h
  | exact fraction_regular_25 v N Z h
  | exact fraction_regular_26 v N Z h
  | exact fraction_regular_27 v N Z h
  | exact fraction_regular_28 v N Z h
  | exact fraction_regular_29 v N Z h
  | exact fraction_regular_30 v N Z h
  | exact fraction_regular_31 v N Z h
  | exact fraction_regular_32 v N Z h
  | exact fraction_regular_33 v N Z h
  | exact fraction_regular_34 v N Z h
  | exact fraction_regular_35 v N Z h
  | exact fraction_regular_36 v N Z h
  | exact fraction_regular_37 v N Z h
  | exact fraction_regular_38 v N Z h
  | exact fraction_regular_39 v N Z h
  | exact fraction_regular_40 v N Z h
  | exact fraction_regular_41 v N Z h
  | exact fraction_regular_42 v N Z h
  | exact fraction_regular_43 v N Z h
  | exact fraction_regular_44 v N Z h
  | exact fraction_regular_45 v N Z h
  | exact fraction_regular_46 v N Z h
  | exact fraction_regular_47 v N Z h
  | exact fraction_regular_48 v N Z h
  | exact fraction_regular_49 v N Z h
  | exact fraction_regular_50 v N Z h
  | exact fraction_regular_51 v N Z h
  | exact fraction_regular_52 v N Z h
  | exact fraction_regular_53 v N Z h
  | exact fraction_regular_54 v N Z h
  | exact fraction_regular_55 v N Z h
  | exact fraction_regular_56 v N Z h
  | exact fraction_regular_57 v N Z h
  | exact fraction_regular_58 v N Z h
  | exact fraction_regular_59 v N Z h
  | exact fraction_regular_60 v N Z h
  | exact fraction_regular_61 v N Z h
  | exact fraction_regular_62 v N Z h
  | exact fraction_regular_63 v N Z h
  | exact fraction_regular_64 v N Z h
  | exact fraction_regular_65 v N Z h
  | exact fraction_regular_66 v N Z h
  | exact fraction_regular_67 v N Z h
  | exact fraction_regular_68 v N Z h
  | exact fraction_regular_69 v N Z h
  | exact fraction_regular_70 v N Z h
  | exact fraction_regular_71 v N Z h
  | exact fraction_regular_72 v N Z h
  | exact fraction_regular_73 v N Z h
  | exact fraction_regular_74 v N Z h
  | exact fraction_regular_75 v N Z h
  | exact fraction_regular_76 v N Z h
  | exact fraction_regular_77 v N Z h
  | exact fraction_regular_78 v N Z h
  | exact fraction_regular_79 v N Z h
  | exact fraction_regular_80 v N Z h
  | exact fraction_regular_81 v N Z h
  | exact fraction_regular_82 v N Z h
  | exact fraction_regular_83 v N Z h
  | exact fraction_regular_84 v N Z h
  | exact fraction_regular_85 v N Z h
  | exact fraction_regular_86 v N Z h
  | exact fraction_regular_87 v N Z h
  | exact fraction_regular_88 v N Z h
  | exact fraction_regular_89 v N Z h
  | exact fraction_regular_90 v N Z h
  | exact fraction_regular_91 v N Z h
  | exact fraction_regular_92 v N Z h
  | exact fraction_regular_93 v N Z h
  | exact fraction_regular_94 v N Z h
  | exact fraction_regular_95 v N Z h
  | exact fraction_regular_96 v N Z h
  | exact fraction_regular_97 v N Z h
  | exact fraction_regular_98 v N Z h
  | exact fraction_regular_99 v N Z h
  | trivial
theorem input_regular (j : Fin 174) (v N Z : K) (h : OriginalRegular v N Z) :
    Recon.RationalCircuit.Regular ![v,N,Z] (originalInput j) := by
  cases hc : inputCode j with
  | none => simp [originalInput,hc,decode,Recon.RationalCircuit.Regular]
  | some i => simpa [originalInput,hc,decode] using literal_fraction_regular i v N Z h
theorem output_regular (k : Fin 6) (j : Fin 174) (v N Z : K) (h : OriginalRegular v N Z) :
    Recon.RationalCircuit.Regular ![v,N,Z] (originalOutput k j) := by
  cases hc : outputCode k j with
  | none => simp [originalOutput,hc,decode,Recon.RationalCircuit.Regular]
  | some i => simpa [originalOutput,hc,decode] using literal_fraction_regular i v N Z h
open K811PhysicalOffset1Representative14 in
theorem shape0_regular (v N Z : K) : Recon.RationalCircuit.Regular ![v,N,Z] shape0 := by
  simp [shape0,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval]
open K811PhysicalOffset1Representative14 in
theorem shape1_regular (v N Z : K) (h : OriginalRegular v N Z) :
    Recon.RationalCircuit.Regular ![v,N,Z] shape1 := by
  simpa [shape1,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,
    Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using h.f4
open K811PhysicalOffset1Representative14 in
theorem shape4_regular (v N Z : K) (h : OriginalRegular v N Z) :
    Recon.RationalCircuit.Regular ![v,N,Z] shape4 := by
  have ht : (2:K) ≠ 0 := by norm_num
  have hd : -(2:K)⁻¹+Z ≠ 0 := by
    have he : -(2:K)⁻¹+Z = (2*Z-1)/2 := by field_simp <;> ring
    rw [he]
    exact div_ne_zero (by convert h.f5 using 1 <;> ring) ht
  simpa [shape4,Recon.RationalCircuit.Regular,Recon.RationalCircuit.eval,
    Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,ht] using hd
open K811PhysicalOffset1Representative14 in
theorem shape0_eval (v N Z : K) : Recon.RationalCircuit.eval ![v,N,Z] shape0 = 1 := by
  simp [shape0,Recon.RationalCircuit.eval]
open K811PhysicalOffset1Representative14 in
theorem shape1_eval (v N Z : K) (hv : v ≠ 0) (hN : N ≠ 0) :
    Recon.RationalCircuit.eval ![v,N,Z] shape1 = 1/(Z-1/(v^4*N^2)) := by
  have hu : v^4*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hv) (pow_ne_zero 2 hN)
  have he : Z-(v^4*N^2)⁻¹=(v^4*N^2*Z-1)/(v^4*N^2) := by field_simp <;> ring
  have hc : (v^4*N^2)*(v^4*N^2*Z-1)⁻¹=(Z-(v^4*N^2)⁻¹)⁻¹ := by
    rw [he]
    simp [div_eq_mul_inv,mul_comm]
  simpa [shape1,Recon.RationalCircuit.eval,sub_eq_add_neg,div_eq_mul_inv,add_comm,
    Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] using hc
open K811PhysicalOffset1Representative14 in
theorem shape4_eval (v N Z : K) :
    Recon.RationalCircuit.eval ![v,N,Z] shape4 = 1/(Z-1/2) := by
  simp only [shape4,Recon.RationalCircuit.eval,Matrix.head_cons,Matrix.tail_cons,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  congr 1 <;> ring
#print axioms input_regular
#print axioms output_regular
#print axioms shape4_regular
#print axioms shape1_eval
end
end JonesRec.Skein.K811PhysicalOffset1LiteralDomain
