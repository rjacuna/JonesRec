import JonesRec.SkeinUV.ProductionUV

namespace JonesRec.SkeinUV.ProductionAssembly.Examples
open Polynomial ProductionConvention
noncomputable section

def oneTerm (d : ℕ) : ProductionPolynomial.Term := ⟨0,0,0,d,1⟩
def datum : Dataset := ⟨[[oneTerm 0],[oneTerm 1]],0,0,false,none⟩
def rightSlides : Dataset := ⟨[[oneTerm 2],[oneTerm 3]],0,0,false,none⟩
def leftSlides : Dataset := ⟨[[],[]],0,0,false,none⟩
def exampleInput : Input := ⟨2,leftSlides,rightSlides,[⟨1,0,by norm_num⟩,⟨1,0,by norm_num⟩],datum,datum⟩

theorem accepted_example : exampleInput.accepted (1:ℚˣ) (1:ℚˣ) (RingEquiv.refl ℚ) := by
  dsimp only [Input.accepted,exampleInput]
  norm_num [leftSlides,rightSlides,datum,Dataset.columns,Columns.prepared,
    prepare,reflected,sigma,Framing.factor,ProductionPolynomial.realize,ProductionPolynomial.Term.value,
    oneTerm,ProductionSlides.LeadingUnit.value,Fin.forall_fin_succ]

theorem rejects_missing_slide :
    ¬ ({exampleInput with right := {rightSlides with rows := []}}).accepted (1:ℚˣ) (1:ℚˣ) (RingEquiv.refl ℚ) := by
  intro h
  have hh:=h.2.2.1
  norm_num [exampleInput] at hh

theorem rejects_zero_rank :
    ¬ ({exampleInput with rank := 0}).accepted (1:ℚˣ) (1:ℚˣ) (RingEquiv.refl ℚ) := by
  intro h
  exact (by decide : ¬0<0) h.1

example : (datum.columns (1:ℚˣ) 1 2).slopeValue .U=0 := rfl
example : (datum.columns (1:ℚˣ) 1 2).slopeValue .V=1 := rfl
example : ({datum with slope:=some (-2)}.columns (1:ℚˣ) 1 2).slopeValue .V = -2 := rfl

example : Framing.factor (Units.mk0 (2:ℚ) (by norm_num))
    (totalFraming false 3 1 1) = -8 := by norm_num [Framing.factor,totalFraming,signedFraming]
example : Framing.factor (Units.mk0 (2:ℚ) (by norm_num))
    (totalFraming true 3 1 1) = -(1/32768:ℚ) := by norm_num [Framing.factor,totalFraming,signedFraming]

end
end JonesRec.SkeinUV.ProductionAssembly.Examples
#print axioms JonesRec.SkeinUV.ProductionAssembly.Examples.accepted_example
#print axioms JonesRec.SkeinUV.ProductionAssembly.Examples.rejects_missing_slide
