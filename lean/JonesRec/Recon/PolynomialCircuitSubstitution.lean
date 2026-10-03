import JonesRec.Recon.PackedModularCircuit

/-! Literal substitution in integer polynomial circuits. A selected source
variable may be fixed by the sequence presentation while the remaining
variables stay symbolic. The evaluation theorem binds the reduced circuit to
the original expression; it does not infer a symbolic identity from samples. -/
namespace JonesRec.Recon.PolynomialCircuit

def substitute {r s : ℕ} (σ : Fin r → Expr s) : Expr r → Expr s
  | .int c => .int c
  | .var i => σ i
  | .add a b => .add (substitute σ a) (substitute σ b)
  | .mul a b => .mul (substitute σ a) (substitute σ b)
  | .pow a n => .pow (substitute σ a) n

theorem eval_substitute {r s : ℕ} {R : Type*} [CommRing R]
    (σ : Fin r → Expr s) (xs : Fin s → R) (e : Expr r) :
    eval xs (substitute σ e) = eval (fun i => eval xs (σ i)) e := by
  induction e with
  | int c => rfl
  | var i => rfl
  | add a b ha hb => simp only [substitute, eval, ha, hb]
  | mul a b ha hb => simp only [substitute, eval, ha, hb]
  | pow a n ha => simp only [substitute, eval, ha]

#print axioms eval_substitute
end JonesRec.Recon.PolynomialCircuit
