import JonesRec.Ore.Sys.FrobeniusCheckpoints

/-! Keep the final-residue rewrite symbolic, rather than rewriting a
concrete high Frobenius exponent inside elaborator unification. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys

theorem dvd_of_phiM_final_residue {p : ℕ} [Fact p.Prime]
    {f a : List (ZMod p)} {j : ℕ}
    (hpow : phiM f a = phiM f [0,1] ^ (p ^ j))
    (hres : PEq a [0,1]) : polyL f ∣ X ^ (p ^ j) - X := by
  have hd : polyL f ∣ X ^ (p ^ j) - polyL a :=
    dvd_of_phiM_power (p := p) (f := f) (a := a) (j := j) hpow
  rw [polyL_eq_of_PEq hres, polyL_X] at hd
  exact hd

/-- Rewrite the field cardinality before substituting a concrete high
Frobenius exponent. All arithmetic certificates remain explicit premises. -/
theorem irreducible_of_prime_frobenius {p : ℕ} [Fact p.Prime]
    (f : List (ZMod p)) (e : ℕ)
    (hm : (polyL f).Monic) (he : 0 < e) (hd : (polyL f).natDegree = e)
    (hfull : polyL f ∣ X ^ (p ^ e) - X)
    (hcoprime : ∀ l : ℕ, l.Prime → l ∣ e →
      IsCoprime (polyL f) (X ^ (p ^ (e / l)) - X)) :
    Irreducible (polyL f) := by
  apply irreducible_of_rabin hm he hd
  · simpa only [ZMod.card] using hfull
  · intro l hl hle
    simpa only [ZMod.card] using hcoprime l hl hle

/-- Dispatch a certified three-prime cover before substituting a concrete
polynomial/exponent predicate. No arithmetic claim is inferred here. -/
theorem prime_divisor_predicate_of_three {n a b c : ℕ} (predicate : ℕ → Prop)
    (hcases : ∀ l : ℕ, l.Prime → l ∣ n → l = a ∨ l = b ∨ l = c)
    (ha : predicate a) (hb : predicate b) (hc : predicate c) :
    ∀ l : ℕ, l.Prime → l ∣ n → predicate l := by
  intro l hl hd
  rcases hcases l hl hd with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

/-- Perform literal exponent divisions while the characteristic and source
polynomial remain symbolic, preventing normalization of enormous X powers. -/
theorem coprime_prime_divisors_66 {p : ℕ} [Fact p.Prime]
    (f : List (ZMod p))
    (hcases : ∀ l : ℕ, l.Prime → l ∣ 66 → l = 2 ∨ l = 3 ∨ l = 11)
    (h2 : IsCoprime (polyL f) (X ^ (p ^ 33) - X))
    (h3 : IsCoprime (polyL f) (X ^ (p ^ 22) - X))
    (h11 : IsCoprime (polyL f) (X ^ (p ^ 6) - X)) :
    ∀ l : ℕ, l.Prime → l ∣ 66 → IsCoprime (polyL f) (X ^ (p ^ (66 / l)) - X) := by
  exact prime_divisor_predicate_of_three
    (fun l => IsCoprime (polyL f) (X ^ (p ^ (66 / l)) - X)) hcases h2 h3 h11

end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.dvd_of_phiM_final_residue
#print axioms JonesRec.Ore.Native.irreducible_of_prime_frobenius
#print axioms JonesRec.Ore.Native.prime_divisor_predicate_of_three
#print axioms JonesRec.Ore.Native.coprime_prime_divisors_66
