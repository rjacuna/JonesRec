import JonesRec.Holonomic.PhasedFactorialRecipe
import JonesRec.Holonomic.RecoupleRecipe

/-! Compile the actual crossing twist, keeping the A phase and A² factorial
parameter distinct. A further residue substitution doubles affine slopes
and proves the even quadratic-matrix condition required by the compiler. -/
namespace JonesRec.Holonomic.TwistRecipe
open FactorialRecipe PlatProperAtoms RecoupleRecipe
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def rawPhase (m n p : AffineIndex r) : QuadraticIndex r :=
  QuadraticIndex.add (QuadraticIndex.affineProduct n p)
    (QuadraticIndex.add
      (QuadraticIndex.scale (-1) (QuadraticIndex.add (QuadraticIndex.affineProduct m m)
        (QuadraticIndex.add (QuadraticIndex.affineProduct m n) (QuadraticIndex.affineProduct m p))))
      (QuadraticIndex.scale (-2) (QuadraticIndex.ofAffine m)))

def phase (m n p : AffineIndex r) (pos : Bool) : QuadraticIndex r :=
  if pos then rawPhase m n p else QuadraticIndex.scale (-1) (rawPhase m n p)

theorem rawPhase_eval (m n p : AffineIndex r) (x : Index r) :
    (rawPhase m n p).eval x = twistExponent (m.eval x) (n.eval x) (p.eval x) := by
  simp only [rawPhase, QuadraticIndex.eval_add_index, QuadraticIndex.eval_scale,
    QuadraticIndex.eval_ofAffine, QuadraticIndex.eval_affineProduct, twistExponent]
  ring

theorem phase_eval (m n p : AffineIndex r) (pos : Bool) (x : Index r) :
    (phase m n p pos).eval x =
      if pos then twistExponent (m.eval x) (n.eval x) (p.eval x)
      else -twistExponent (m.eval x) (n.eval x) (p.eval x) := by
  cases pos <;> simp [phase, rawPhase_eval, QuadraticIndex.eval_scale]

theorem phase_even (m n p : AffineIndex r) (pos : Bool)
    (hm : ∀ i, 2 ∣ m.coeff i) (hn : ∀ i, 2 ∣ n.coeff i) :
    ∀ i j, 2 ∣ (phase m n p pos).matrix i j := by
  intro i j
  have he : 2 ∣ (rawPhase m n p).matrix i j := by
    obtain ⟨mi,hmi⟩ := hm i
    obtain ⟨ni,hni⟩ := hn i
    simp only [rawPhase, QuadraticIndex.add, QuadraticIndex.scale,
      QuadraticIndex.ofAffine, QuadraticIndex.affineProduct]
    rw [hmi,hni]
    refine ⟨ni*p.coeff j-mi*m.coeff j-mi*n.coeff j-mi*p.coeff j, ?_⟩
    ring
  cases pos
  · exact dvd_mul_of_dvd_right he (-1)
  · exact he

def sign (m : AffineIndex r) : Data r := ⟨m,[],[]⟩

theorem compiled_actual (A : K) (hA : A ≠ 0) (m n p : AffineIndex r) (pos : Bool) (x : Index r)
    (hm : ∀ i, 2 ∣ m.coeff i) (hn : ∀ i, 2 ∣ n.coeff i)
    (hmx : 0 ≤ m.eval x) (hnx : 0 ≤ n.eval x) (hpx : 0 ≤ p.eval x) :
    PhasedFactorialRecipe.compiled A (sign m) (phase m n p pos) x =
      Engine.twist A ((m.eval x).toNat+(p.eval x).toNat)
        ((m.eval x).toNat+(n.eval x).toNat) ((n.eval x).toNat+(p.eval x).toNat) pos := by
  rw [PhasedFactorialRecipe.compiled_eq A hA _ _ (phase_even m n p pos hm hn), phase_eval]
  simp only [FactorialRecipe.value, sign, List.map_nil, List.prod_nil, mul_one]
  rw [twist_half]
  rw [← zpow_natCast (-1 : K) (m.eval x).toNat]
  simp only [Int.toNat_of_nonneg hmx, Int.toNat_of_nonneg hnx, Int.toNat_of_nonneg hpx]

theorem compiled_residue_actual (A : K) (hA : A ≠ 0) (m n p : AffineIndex r)
    (ρ x : Index r) (pos : Bool)
    (hm : 0 ≤ m.eval (AffineIndex.residuePoint 2 ρ x))
    (hn : 0 ≤ n.eval (AffineIndex.residuePoint 2 ρ x))
    (hp : 0 ≤ p.eval (AffineIndex.residuePoint 2 ρ x)) :
    PhasedFactorialRecipe.compiled A (sign (residue m ρ))
      (phase (residue m ρ) (residue n ρ) (residue p ρ) pos) x =
      Engine.twist A
        ((m.eval (AffineIndex.residuePoint 2 ρ x)).toNat+(p.eval (AffineIndex.residuePoint 2 ρ x)).toNat)
        ((m.eval (AffineIndex.residuePoint 2 ρ x)).toNat+(n.eval (AffineIndex.residuePoint 2 ρ x)).toNat)
        ((n.eval (AffineIndex.residuePoint 2 ρ x)).toNat+(p.eval (AffineIndex.residuePoint 2 ρ x)).toNat) pos := by
  simpa only [residue_eval] using compiled_actual A hA (residue m ρ) (residue n ρ) (residue p ρ)
    pos x (fun i => dvd_mul_right 2 (m.coeff i)) (fun i => dvd_mul_right 2 (n.coeff i))
    (by simpa only [residue_eval] using hm) (by simpa only [residue_eval] using hn)
    (by simpa only [residue_eval] using hp)

#print axioms compiled_actual
#print axioms compiled_residue_actual
end
end JonesRec.Holonomic.TwistRecipe
