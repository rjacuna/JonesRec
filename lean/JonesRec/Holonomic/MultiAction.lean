import Mathlib

/-! Pointwise multivariate q-shifts on the integer lattice. No recurrence or
holonomicity assumption enters this action layer. -/
namespace JonesRec.Holonomic

abbrev Index (r : ℕ) := Fin r → ℤ
abbrev Seq (r : ℕ) (K : Type*) := Index r → K

variable {r : ℕ} {K : Type*}

def translate (s : Index r) (f : Seq r K) : Seq r K := fun n => f (n + s)
def E (i : Fin r) (f : Seq r K) : Seq r K := translate (Pi.single i 1) f
noncomputable def Q [Field K] (q : K) (i : Fin r) (f : Seq r K) : Seq r K :=
  fun n => q ^ (n i) * f n

@[simp] theorem translate_zero (f : Seq r K) : translate 0 f = f := by
  funext n; simp [translate]

theorem translate_translate (s t : Index r) (f : Seq r K) :
    translate s (translate t f) = translate (s + t) f := by
  funext n; simp [translate, add_assoc]

theorem E_comm (i j : Fin r) (f : Seq r K) : E i (E j f) = E j (E i f) := by
  simp only [E, translate_translate, add_comm]

theorem Q_comm [Field K] (q : K) (i j : Fin r) (f : Seq r K) :
    Q q i (Q q j f) = Q q j (Q q i f) := by
  funext n; simp only [Q]; ring

theorem E_Q_same [Field K] (q : K) (hq : q ≠ 0) (i : Fin r) (f : Seq r K) :
    E i (Q q i f) = fun n => q * Q q i (E i f) n := by
  funext n
  simp only [E, translate, Q, Pi.add_apply, Pi.single_eq_same, zpow_add₀ hq, zpow_one]
  ring

theorem E_Q_distinct [Field K] (q : K) (i j : Fin r) (hij : i ≠ j)
    (f : Seq r K) : E i (Q q j f) = Q q j (E i f) := by
  funext n
  simp [E, translate, Q, Ne.symm hij]

theorem translate_mul [Mul K] (s : Index r) (f g : Seq r K) :
    translate s (f * g) = translate s f * translate s g := rfl

/-- A denominator-cleared shift identity, including its boundary points. -/
def ShiftIdentity [Mul K] (f : Seq r K) (s : Index r) (a b : Seq r K) : Prop :=
  ∀ n, a n * f (n + s) = b n * f n

theorem ShiftIdentity.mul [CommRing K] {f g a b c d : Seq r K} {s : Index r}
    (hf : ShiftIdentity f s a b) (hg : ShiftIdentity g s c d) :
    ShiftIdentity (f * g) s (a * c) (b * d) := by
  intro n
  change (a n * c n) * (f (n+s) * g (n+s)) = (b n * d n) * (f n * g n)
  calc
    _ = (a n * f (n+s)) * (c n * g (n+s)) := by ring
    _ = (b n * f n) * (d n * g n) := by rw [hf n, hg n]
    _ = _ := by ring

end JonesRec.Holonomic
