import Lean

/-! Untrusted generation of a packed-natural literal.

`packed_nat_candidate% e` evaluates a closed Nat expression during elaboration
and returns a Nat literal. It supplies no proof that the literal equals `e`.
Users must prove that binding separately (for example, by kernel `decide`) and
retain the original coefficient data. Thus evaluator/compiler errors can only
produce a candidate whose binding proof fails. No `native_decide` or
`ofReduceBool` is used. Large literals live in the elaborated declaration/olean,
without requiring a large decimal or hexadecimal numeral in the source file.
-/
namespace JonesRec.Recon.PackedNatCandidate
open Lean Elab Term Meta

syntax (name := packedNatCandidate) "packed_nat_candidate% " term : term

@[term_elab packedNatCandidate]
unsafe def elabPackedNatCandidate : TermElab := fun stx expectedType => do
  let natType := Lean.mkConst ``Nat
  if let some expected := expectedType then
    unless ← isDefEq expected natType do
      throwError "packed_nat_candidate% requires expected type Nat"
  let expression ← elabTermEnsuringType stx[1] natType
  synthesizeSyntheticMVarsNoPostponing
  let expression ← instantiateMVars expression
  if expression.hasMVar || expression.hasFVar then
    throwError "packed_nat_candidate% requires a closed Nat expression"
  let candidate ← evalExpr Nat natType expression
  return mkNatLit candidate

end JonesRec.Recon.PackedNatCandidate
