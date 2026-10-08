import JonesRec.Engine.TerminalSum
import JonesRec.Holonomic.PlatSymbolic

/-! Terminal crossing reduction at the symbolic Jones parameter. All
parameter genericity is discharged; no sequence annihilator is assumed. -/
namespace JonesRec.Holonomic.TerminalCrossing

/-- The terminal block of the actual symbolic plat engine at every color. -/
theorem terminal_blk (n y : ℕ) (hy : y ∈ Engine.Plat.chY n n n) :
    Engine.Plat.blk (RatFunc.X : RatFunc ℚ) n n n true y 0 =
      Engine.recouple (RatFunc.X : RatFunc ℚ) n n y n n 0 /
        Engine.twist (RatFunc.X : RatFunc ℚ) n n y true := by
  exact TLC.terminal_blk_of_qint _ RatFunc.X_ne_zero n y
    (fun k hk _ => Recon.Specialise.qint_X_ne k hk) hy

/-- The compiler's two-recoupling sum at the symbolic Jones parameter. -/
theorem terminal_sum (n y : ℕ) (hy : y ∈ Engine.Plat.chY n n n) :
    ((Engine.Plat.chE n n n).map fun e =>
      Engine.recouple (RatFunc.X : RatFunc ℚ) n n y n n e *
      Engine.twist (RatFunc.X : RatFunc ℚ) n n e true *
      Engine.recouple (RatFunc.X : RatFunc ℚ) n n e n n 0).sum =
    Engine.recouple (RatFunc.X : RatFunc ℚ) n n y n n 0 /
      Engine.twist (RatFunc.X : RatFunc ℚ) n n y true := by
  exact Engine.terminal_sum _ RatFunc.X_ne_zero n y
    (fun k hk _ => Recon.Specialise.qint_X_ne k hk) hy

end JonesRec.Holonomic.TerminalCrossing
#print axioms JonesRec.Holonomic.TerminalCrossing.terminal_blk

#print axioms JonesRec.Holonomic.TerminalCrossing.terminal_sum
