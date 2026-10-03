import JonesRec.Holonomic.ThirdSourceTensorOriginalBinding811

/-! Actual node entries are affine in the inverse inner index. These scalar
identities generate the residue families without an additional source law. -/
namespace JonesRec.Holonomic.ThirdSourceTensorNodeAffine811
open ThirdSourceIndex811 ThirdSourceTensorOriginalBinding811
noncomputable section
variable {K : Type*} [Field K]

def a0 (v N Z : K) : K :=
  indexFactor v N Z*leafFlat v N Z 1 1*(-v^3*Z/(v^2-1)^2)
def a1 (v N Z : K) : K :=
  indexFactor v N Z*leafFlat v N Z 1 1*(v/(v^2-1)^2)
def b0 (v N Z : K) : K :=
  indexFactor v N Z*leafFlat v N Z 1 1*
    (-(v^2*N^2-Z)/(N^2*Z*v*(v^2-1)^2*(v^6*N^4-1)))
def b1 (v N Z : K) : K :=
  indexFactor v N Z*leafFlat v N Z 1 1*
    ((v^2*N^2-Z)*v^2/(Z*v*(v^2-1)^2*(v^6*N^4-1)))

theorem actual_node00_affine (v N Y Z : K) (h : Regular v N Y Z) :
    indexFactor v N Z*nodeFlat v N Y Z 0 0*leafFlat v N Z 1 1=
      a0 v N Z+a1 v N Z/Y := by
  change indexFactor v N Z*(-v*(v^2*Z*Y-1)/(Y*(v^2-1)^2))*leafFlat v N Z 1 1=_
  unfold a0 a1
  field_simp [h.x2_ne,h.quantum] <;> ring

theorem actual_node01_affine (v N Y Z : K) (h : Regular v N Y Z) :
    indexFactor v N Z*nodeFlat v N Y Z 0 1*leafFlat v N Z 1 1=
      b0 v N Z+b1 v N Z/Y := by
  change indexFactor v N Z*((v^2*N^2-Z)*(v^2*N^2-Y)/
    (N^2*Z*Y*v*(v^2-1)^2*(v^6*N^4-1)))*leafFlat v N Z 1 1=_
  unfold b0 b1
  field_simp [h.x2_ne,h.N_ne,h.x3_ne,h.v_ne,h.quantum,h.color3] <;> ring

#print axioms actual_node00_affine
#print axioms actual_node01_affine
end
end JonesRec.Holonomic.ThirdSourceTensorNodeAffine811
