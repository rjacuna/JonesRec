import JonesRec.Ore.Sys.FrobeniusFinal

namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys

/-- Dispatch a two-prime degree cover without expanding instantiated powers. -/
theorem prime_divisor_predicate_of_two {n a b : ℕ} (predicate : ℕ → Prop)
    (hcases : ∀ l : ℕ, l.Prime → l ∣ n → l = a ∨ l = b)
    (ha : predicate a) (hb : predicate b) :
    ∀ l : ℕ, l.Prime → l ∣ n → predicate l := by
  intro l hl hd
  rcases hcases l hl hd with rfl | rfl
  · exact ha
  · exact hb

/-- Reduce the degree divisions before instantiating the characteristic. -/
theorem coprime_prime_divisors_82 {p : ℕ} [Fact p.Prime]
    (f : List (ZMod p))
    (hcases : ∀ l : ℕ, l.Prime → l ∣ 82 → l = 2 ∨ l = 41)
    (h2 : IsCoprime (polyL f) (X ^ (p ^ 41) - X))
    (h41 : IsCoprime (polyL f) (X ^ (p ^ 2) - X)) :
    ∀ l : ℕ, l.Prime → l ∣ 82 → IsCoprime (polyL f) (X ^ (p ^ (82 / l)) - X) := by
  exact prime_divisor_predicate_of_two
    (fun l => IsCoprime (polyL f) (X ^ (p ^ (82 / l)) - X)) hcases h2 h41

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.prime_divisor_predicate_of_two
#print axioms JonesRec.Ore.Native.coprime_prime_divisors_82
