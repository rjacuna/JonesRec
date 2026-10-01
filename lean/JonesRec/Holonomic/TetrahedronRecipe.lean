import JonesRec.Holonomic.PlatResidueRecipe

/-! Concrete atom-list compilation of tetrahedron prefactors and summands.
The lists are fixed (12 numerator factors and 6 reciprocal factors in the
prefactor, then 1 and 7 in the summand), independent of color. -/
namespace JonesRec.Holonomic.TetrahedronRecipe
open FactorialRecipe PlatResidueRecipe
noncomputable section
variable {K : Type*} [Field K] {r : ℕ}

def prefactor (a : Fin 4 → AffineIndex r) (b : Fin 3 → AffineIndex r) : Data r :=
  ⟨constant 0,
    [sub (b 0) (a 0),sub (b 0) (a 1),sub (b 0) (a 2),sub (b 0) (a 3),
     sub (b 1) (a 0),sub (b 1) (a 1),sub (b 1) (a 2),sub (b 1) (a 3),
     sub (b 2) (a 0),sub (b 2) (a 1),sub (b 2) (a 2),sub (b 2) (a 3)],
    [sub (add (a 0) (a 1)) (b 0),sub (add (a 2) (a 3)) (b 0),
     sub (add (a 0) (a 2)) (b 1),sub (add (a 1) (a 3)) (b 1),
     sub (add (a 1) (a 2)) (b 2),sub (add (a 0) (a 3)) (b 2)]⟩

def summand (a : Fin 4 → AffineIndex r) (b : Fin 3 → AffineIndex r)
    (k : AffineIndex r) : Data r :=
  ⟨k,[add k (constant 1)],
    [sub k (a 0),sub k (a 1),sub k (a 2),sub k (a 3),
     sub (b 0) k,sub (b 1) k,sub (b 2) k]⟩

theorem prefactor_compiled (v : K) (a : Fin 4 → AffineIndex r)
    (b : Fin 3 → AffineIndex r) (x : Index r) :
    compiled v (prefactor a b) x =
      PlatFactorialZ.tetPZ v (fun i => (a i).eval x) (fun j => (b j).eval x) := by
  rw [compiled_eq_value]
  simp only [value, prefactor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    add_eval, sub_eval, constant_eval, zpow_zero, one_mul, mul_one, PlatFactorialZ.tetPZ]
  ring

theorem summand_compiled (v : K) (a : Fin 4 → AffineIndex r)
    (b : Fin 3 → AffineIndex r) (k : AffineIndex r) (x : Index r) :
    compiled v (summand a b k) x =
      PlatFactorialZ.tetKZ v ((a 0).eval x) ((a 1).eval x) ((a 2).eval x) ((a 3).eval x)
        ((b 0).eval x) ((b 1).eval x) ((b 2).eval x) (k.eval x) := by
  rw [compiled_eq_value]
  simp only [value, summand, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    add_eval, sub_eval, constant_eval, mul_one, PlatFactorialZ.tetKZ]
  ring

def tetrahedron (a : Fin 4 → AffineIndex r) (b : Fin 3 → AffineIndex r)
    (k : AffineIndex r) : Data r := mul (prefactor a b) (summand a b k)

theorem tetrahedron_compiled (v : K) (a : Fin 4 → AffineIndex r)
    (b : Fin 3 → AffineIndex r) (k : AffineIndex r) (x : Index r) :
    compiled v (tetrahedron a b k) x =
      PlatFactorialZ.tetPZ v (fun i => (a i).eval x) (fun j => (b j).eval x) *
      PlatFactorialZ.tetKZ v ((a 0).eval x) ((a 1).eval x) ((a 2).eval x) ((a 3).eval x)
        ((b 0).eval x) ((b 1).eval x) ((b 2).eval x) (k.eval x) := by
  simp only [tetrahedron, compiled_eq_value, mul_value]
  rw [← compiled_eq_value, ← compiled_eq_value, prefactor_compiled, summand_compiled]

def halfParams (a b e c d f : AffineIndex r) (ρ : Index r) : Fin 7 → AffineIndex r :=
  ![halfResidue (add (add a d) e) ρ, halfResidue (add (add b c) e) ρ,
    halfResidue (add (add a b) f) ρ, halfResidue (add (add c d) f) ρ,
    halfResidue (add (add (add a b) c) d) ρ, halfResidue (add (add (add b d) e) f) ρ,
    halfResidue (add (add (add a c) e) f) ρ]

theorem halfParams_eval (a b e c d f : AffineIndex r) (ρ x : Index r)
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hb : 0 ≤ b.eval (AffineIndex.residuePoint 2 ρ x))
    (he : 0 ≤ e.eval (AffineIndex.residuePoint 2 ρ x))
    (hc : 0 ≤ c.eval (AffineIndex.residuePoint 2 ρ x))
    (hd : 0 ≤ d.eval (AffineIndex.residuePoint 2 ρ x))
    (hf : 0 ≤ f.eval (AffineIndex.residuePoint 2 ρ x)) :
    (fun i => (halfParams a b e c d f ρ i).eval x) =
      PlatProperAtoms.tetHalfParams
        (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (e.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (d.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (f.eval (AffineIndex.residuePoint 2 ρ x)).toNat := by
  funext i
  fin_cases i <;> simp [halfParams, halfResidue_eval, add_eval,
    PlatProperAtoms.tetHalfParams] <;> omega

def actualRecipe (a b e c d f k : AffineIndex r) (ρ : Index r) : Data r :=
  let h := halfParams a b e c d f ρ
  tetrahedron (fun i => h ⟨i.val,by omega⟩) (fun j => h ⟨4+j.val,by omega⟩) k

/-- Actual tetrahedron summands have a constructed mixed compiler recipe
on every residue class satisfying their original face guards. -/
theorem actualRecipe_compiled (A : K) (a b e c d f k : AffineIndex r) (ρ x : Index r)
    (ha : 0 ≤ a.eval (AffineIndex.residuePoint 2 ρ x))
    (hb : 0 ≤ b.eval (AffineIndex.residuePoint 2 ρ x))
    (he : 0 ≤ e.eval (AffineIndex.residuePoint 2 ρ x))
    (hc : 0 ≤ c.eval (AffineIndex.residuePoint 2 ρ x))
    (hd : 0 ≤ d.eval (AffineIndex.residuePoint 2 ρ x))
    (hf : 0 ≤ f.eval (AffineIndex.residuePoint 2 ρ x))
    (h1 : Engine.adm (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (d.eval (AffineIndex.residuePoint 2 ρ x)).toNat (e.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true)
    (h2 : Engine.adm (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat (e.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true)
    (h3 : Engine.adm (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat (f.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true)
    (h4 : Engine.adm (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat
      (d.eval (AffineIndex.residuePoint 2 ρ x)).toNat (f.eval (AffineIndex.residuePoint 2 ρ x)).toNat = true) :
    compiled (A^2) (actualRecipe a b e c d f k ρ) x =
      PlatProperAtoms.tetProperSummand A
        (a.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (b.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (e.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (c.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (d.eval (AffineIndex.residuePoint 2 ρ x)).toNat
        (f.eval (AffineIndex.residuePoint 2 ρ x)).toNat (k.eval x) := by
  rw [PlatFactorialZ.properSummand_eq_zeroExtended A _ _ _ _ _ _ h1 h2 h3 h4]
  have hh := halfParams_eval a b e c d f ρ x ha hb he hc hd hf
  simp only [actualRecipe, tetrahedron_compiled, PlatFactorialZ.properSummandZ]
  have hhe (i : Fin 7) := congrFun hh i
  simp only [hhe]
  rfl

#print axioms actualRecipe_compiled
#print axioms tetrahedron_compiled
end
end JonesRec.Holonomic.TetrahedronRecipe
