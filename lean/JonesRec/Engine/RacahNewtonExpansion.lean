import JonesRec.Engine.RacahNewtonCompare
/-! All-color Newton expansion of the actual engine tetrahedron,
proved by the independently derived recurrences and their initial rows. -/
namespace JonesRec.Engine
open QSeries QSeries.RacahNewton
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem tet_newton_expansion (A : K) [Ore.QGeneric A] (n c e : ℕ)
    (hc : c ≤ n) (he : e ≤ n) :
    loop A n * (tet A n n (2*c) n n (2*e)/
      (theta A n n (2*c)*theta A n n (2*e))) =
    series ((A^2)⁻¹^2) (((A^2)⁻¹^2)^c) (((A^2)⁻¹^2)^e) (((A^2)⁻¹^2)^n) n := by
  let v := A^2
  let q := v⁻¹^2
  letI : Ore.QGeneric v := generic_power A 2 (by omega)
  letI : Ore.QGeneric v⁻¹ := generic_inverse v
  letI : Ore.QGeneric q := generic_power v⁻¹ 2 (by omega)
  have hq := Ore.QGeneric.ne_zero (q := q)
  have hf : ∀ k ≤ 2*n+1, qfact A k ≠ 0 := by
    intro k hk
    rw [Table.engine_qfact_eq_sq]
    exact qfac_ne_zero (quantum_generic v k) k (by omega)
  have hbase : loop A n * normalizedRacah v n 0 e = 1 :=
    normalized_racah_zero A n e he hf
  have hall : ∀ d ≤ n, loop A n * normalizedRacah v n d e =
      series q (q^d) (q^e) (q^n) n := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      cases d with
      | zero =>
        simp only [pow_zero]
        exact hbase.trans (series_at_one q (q^e) (q^n) hq n).symm
      | succ d =>
        have hdn : d < n := by omega
        by_cases hz : d=0
        · subst d
          have hr := newton_engine_initial v n e (by omega) he
          change rise q 1 (q^n)*normalizedRacah v n 1 e =
            (rise q 1 (q^n)+eigen q (q^e))*normalizedRacah v n 0 e at hr
          have hr' : rise q 1 (q^n)*(loop A n*normalizedRacah v n 1 e) =
              (rise q 1 (q^n)+eigen q (q^e))*(loop A n*normalizedRacah v n 0 e) := by
            linear_combination (loop A n)*hr
          have h0 := ih 0 (by omega) (by omega)
          simp only [pow_zero] at h0
          rw [h0] at hr'
          have hs := channel_initial q n e (by omega)
          have hb : rise q 1 (q^n) ≠ 0 := by
            simpa only [pow_zero] using newton_rise_ne q n 0 (by omega)
          apply mul_left_cancel₀ hb
          simpa only [Nat.zero_add,pow_one] using hr'.trans hs.symm
        · have hdpos : 0 < d := by omega
          have hr := newton_engine_recurrence v n d e hdpos hdn he
          change rise q (q^d) (q^n)*normalizedRacah v n (d+1) e +
              fall q (q^d) (q^n)*normalizedRacah v n (d-1) e =
            (rise q (q^d) (q^n)+fall q (q^d) (q^n)+eigen q (q^e))*
              normalizedRacah v n d e at hr
          have hr' : rise q (q^d) (q^n)*(loop A n*normalizedRacah v n (d+1) e) +
              fall q (q^d) (q^n)*(loop A n*normalizedRacah v n (d-1) e) =
            (rise q (q^d) (q^n)+fall q (q^d) (q^n)+eigen q (q^e))*
              (loop A n*normalizedRacah v n d e) := by
            linear_combination (loop A n)*hr
          rw [ih d (by omega) (by omega),ih (d-1) (by omega) (by omega)] at hr'
          have hs := channel_recurrence q n d e hdpos he
          apply mul_left_cancel₀ (newton_rise_ne q n d hdn)
          linear_combination hr'-hs
  have hr := tet_normalized_racah A n c e hc he hf
  change tet A n n (2*c) n n (2*e)/(theta A n n (2*c)*theta A n n (2*e)) =
    normalizedRacah v n c e at hr
  rw [hr]
  exact hall c hc

#print axioms tet_newton_expansion
end JonesRec.Engine
