import JonesRec.SkeinUV.ProducerReplay

namespace JonesRec.SkeinUV.Producer.Formal
open RationalReplay RationalReplay.Wire
noncomputable section

def generators : Multiplicative Key →* FormalFieldˣ :=
  ((formalMap : Poly →* FormalField).comp (AddMonoidAlgebra.of ℚ Key)).toHomUnits

def A : FormalFieldˣ := generators (.ofAdd (1,0,0))
def u : FormalFieldˣ := generators (.ofAdd (0,1,0))
def v : FormalFieldˣ := generators (.ofAdd (0,0,1))

theorem generators_decompose (k : Key) :
    generators (.ofAdd k)=A^k.1*u^k.2.1*v^k.2.2 := by
  have hk : Multiplicative.ofAdd k =
      Multiplicative.ofAdd ((1,0,0) : Key)^k.1 *
      Multiplicative.ofAdd ((0,1,0) : Key)^k.2.1 *
      Multiplicative.ofAdd ((0,0,1) : Key)^k.2.2 := by
    change k = k.1 • ((1,0,0):Key) + k.2.1 • ((0,1,0):Key) + k.2.2 • ((0,0,1):Key)
    ext <;> simp [smul_eq_mul]
  rw [hk,map_mul,map_mul,map_zpow,map_zpow,map_zpow]
  rfl

theorem eval_eq : evalPoly (algebraMap ℚ FormalField) A u v=formalMap := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro q
    change (evalPoly _ A u v) (AddMonoidAlgebra.single 0 q)=formalMap (AddMonoidAlgebra.single 0 q)
    simp only [evalPoly,AddMonoidAlgebra.liftNCRingHom_single,powers]
    simp [powers]
    simpa only [formalMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, eq_ratCast, Rat.cast_id] using
      (IsScalarTower.algebraMap_apply ℚ Poly FormalField q)
  · intro k
    change (evalPoly _ A u v) (AddMonoidAlgebra.single k 1)=
      formalMap (AddMonoidAlgebra.single k 1)
    rw [show formalMap (AddMonoidAlgebra.single k 1)=
      (generators (.ofAdd k) : FormalField) from rfl]
    rw [generators_decompose]
    simp [evalPoly,AddMonoidAlgebra.liftNCRingHom_single,powers,Units.val_mul,Units.val_zpow_eq_zpow_val]

def xpoly : Poly := -AddMonoidAlgebra.single (2,2,0) 1 - AddMonoidAlgebra.single (-2,-2,0) 1

theorem xpoly_ne_zero : xpoly≠0 := by
  intro h
  have he := congrArg (fun p : Poly => p.coeff (2,2,0)) h
  norm_num [xpoly,AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_neg,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply] at he

def x : FormalFieldˣ := Units.mk0 (formalMap xpoly)
  ((map_ne_zero_iff formalMap (IsFractionRing.injective Poly FormalField)).mpr xpoly_ne_zero)

theorem x_character : (x:FormalField)=
    -(((A^(2:ℤ)*u^(2:ℤ):FormalFieldˣ):FormalField)+
      (((A^(2:ℤ)*u^(2:ℤ))⁻¹:FormalFieldˣ):FormalField)) := by
  change formalMap xpoly=_
  rw [← eval_eq]
  simp [xpoly,evalPoly,AddMonoidAlgebra.liftNCRingHom_single,powers,
    Units.val_mul,Units.val_zpow_eq_zpow_val,zpow_neg]
  ring

end
end JonesRec.SkeinUV.Producer.Formal
#print axioms JonesRec.SkeinUV.Producer.Formal.eval_eq
#print axioms JonesRec.SkeinUV.Producer.Formal.x_character
