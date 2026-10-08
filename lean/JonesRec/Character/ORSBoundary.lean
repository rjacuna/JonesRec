import JonesRec.Character.ORSExamples
import JonesRec.Character.TorusFamilyPeripheral

/-! Actual longitude eigenvalues on the trefoil character loci embedded
in the three checked ORS examples. -/
namespace JonesRec.Character.ORS
open Riley Presentations TorusTrace

def trefoilRepresentation {G : Type*} [Group G] (A B : G) (h : A*B*A=B*A*B) :
    TrefoilGroup →* G :=
  PresentedGroup.toGroup (f := fun v : Bool => if v then A*B*A else A*B) (by
    intro r hr
    rcases Set.mem_singleton_iff.mp hr with rfl
    have hc : (A*B*A)^2=(A*B)^3 := by
      simpa only [pow_one] using torus_central A B 1 (by simpa [pow_one,mul_assoc] using h)
    simp [torusRelator,hc])

@[simp] theorem trefoilRepresentation_x {G : Type*} [Group G] (A B : G) (h : A*B*A=B*A*B) :
    trefoilRepresentation A B h meridianX = A := by
  simp [meridianX,alpha,beta,trefoilRepresentation,mul_assoc]

@[simp] theorem trefoilRepresentation_y {G : Type*} [Group G] (A B : G) (h : A*B*A=B*A*B) :
    trefoilRepresentation A B h meridianY = B := by
  simp only [meridianY,map_mul,map_inv,map_pow,alpha,beta,trefoilRepresentation,
    PresentedGroup.toGroup.of,Bool.false_eq_true,↓reduceIte]
  simp only [pow_two]
  group

theorem cubed_longitude_matrix {K : Type*} [Field K] (A B : SL2 K) (p q : ℕ)
    (ht : Matrix.trace (A:Mat K)=Matrix.trace (B:Mat K))
    (hz : Matrix.trace ((A:Mat K)*(B:Mat K))=1)
    (hc : wordValue meridianX meridianY (peripheralWord p q)=trefoilLongitude^3) :
    ((wordValue A B (peripheralWord p q) : SL2 K) : Mat K) = -(((A^18)⁻¹ : SL2 K) : Mat K) := by
  have heq : (TorusTrace.equation K 1).eval (Matrix.trace ((A:Mat K)*(B:Mat K)))=0 := by
    simp [TorusTrace.equation,hz]
  have hb : A*B*A=B*A*B := by
    apply Subtype.ext
    have hr := TorusTrace.word_difference (A:Mat K) (B:Mat K) A.property B.property ht 1
    rw [heq,zero_smul,sub_eq_zero] at hr
    simpa only [pow_one,Matrix.SpecialLinearGroup.coe_mul,mul_assoc] using hr
  have hw := congrArg (trefoilRepresentation A B hb) hc
  simp only [map_pow,trefoilLongitude,wordValue_map,trefoilRepresentation_x,trefoilRepresentation_y] at hw
  have hm := congrArg (fun C : SL2 K => (C:Mat K)) hw
  rw [Matrix.SpecialLinearGroup.coe_pow,torus_longitude_matrix A B 1 ht heq] at hm
  rw [hm]
  have hn (M : Mat K) : (-M)^3=-(M^3) := by noncomm_ring
  rw [hn]
  rw [←Matrix.SpecialLinearGroup.coe_pow,←inv_pow,←pow_mul,inv_pow]

 theorem nine_six_boundary {K : Type*} [Field K] (A B : SL2 K)
    (ht : Matrix.trace (A:Mat K)=Matrix.trace (B:Mat K))
    (hz : Matrix.trace ((A:Mat K)*(B:Mat K))=1) :
    ((wordValue A B (peripheralWord 27 5) : SL2 K) : Mat K) = -(((A^18)⁻¹ : SL2 K) : Mat K) :=
  cubed_longitude_matrix A B 27 5 ht hz
    (peripheralComparison_sound 27 5 3 Presentations.K96.Peripheral.value_eq_one)

theorem nine_twenty_three_boundary {K : Type*} [Field K] (A B : SL2 K)
    (ht : Matrix.trace (A:Mat K)=Matrix.trace (B:Mat K))
    (hz : Matrix.trace ((A:Mat K)*(B:Mat K))=1) :
    ((wordValue A B (peripheralWord 45 19) : SL2 K) : Mat K) = -(((A^18)⁻¹ : SL2 K) : Mat K) :=
  cubed_longitude_matrix A B 45 19 ht hz
    (peripheralComparison_sound 45 19 3 Presentations.K923.Peripheral.value_eq_one)

end JonesRec.Character.ORS
#print axioms JonesRec.Character.ORS.nine_six_boundary
#print axioms JonesRec.Character.ORS.nine_twenty_three_boundary
