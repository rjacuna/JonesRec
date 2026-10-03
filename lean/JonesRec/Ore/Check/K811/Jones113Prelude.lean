import JonesRec.Recon.Plat.QVariable
import JonesRec.Ore.Check.Ann.PlatSources

/-! Actual finite-field evaluation point for the thirteen colors used by
the residual witness. A=12 has A^-4=2 in F_113; all required quantum
integers through25 are nonzero. This binds evaluations to jonesQP without
assuming any guessed recurrence or any rational sample table. -/
namespace JonesRec.Ore.Check.K811.Jones113
open JonesRec.Engine JonesRec.Engine.Plat
instance : Fact (Nat.Prime 113) := ⟨by decide +kernel⟩

theorem a_ne_zero : (12 : ZMod 113) ≠ 0 := by decide +kernel
theorem two_ne_zero : (2 : ZMod 113) ≠ 0 := by decide +kernel

theorem qints : ∀ k : Fin 26, k.val ≠ 0 →
    Engine.qint (12 : ZMod 113) k.val ≠ 0 := by decide +kernel

theorem generic (n : ℕ) (hn : n ≤ 12) : EngineGenericP (12 : ZMod 113) 2 n := by
  intro k hk hkn
  change k ≤ 2 * n + 1 at hkn
  have hb : k < 26 := by omega
  exact qints ⟨k,hb⟩ (by change k ≠ 0; omega)

theorem root_q : Units.mk0 (12 : ZMod 113) a_ne_zero ^ (-4 : ℤ) =
    Units.mk0 (2 : ZMod 113) two_ne_zero := by
  apply Units.ext
  decide +kernel

theorem parity : PlatParity PlatSources.p811 := by decide +kernel

theorem actual_eval (n : ℕ) (hn : n ≤ 12) :
    LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 113))
      (Units.mk0 (2 : ZMod 113) two_ne_zero)
      (Recon.jonesQP PlatSources.p811 n) =
    EngineP.jones (12 : ZMod 113) PlatSources.p811 n := by
  have he := Recon.jonesP_zmod_eval_q 113 PlatSources.p811
    PlatSources.p811_knot parity n (12 : ZMod 113) a_ne_zero (generic n hn)
  rw [root_q] at he
  exact he.symm

#print axioms actual_eval
end JonesRec.Ore.Check.K811.Jones113
