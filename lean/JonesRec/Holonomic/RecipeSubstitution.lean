import JonesRec.Holonomic.FactorialRecipe
import JonesRec.Holonomic.AffineSourceSubstitution

namespace JonesRec.Holonomic.RecipeSubstitution
open FactorialRecipe
noncomputable section
variable {K : Type*} [Field K] {r s : ℕ}

def substitute (D : Data r) (b : Fin r → AffineIndex s) : Data s :=
  ⟨D.sign.substitute b,D.numerator.map (fun a => a.substitute b),
    D.reciprocal.map (fun a => a.substitute b)⟩

theorem value_substitute (v : K) (D : Data r) (b : Fin r → AffineIndex s) (x : Index s) :
    value v (substitute D b) x = value v D (fun i => (b i).eval x) := by
  simp only [value, substitute, List.map_map, Function.comp_def, AffineIndex.substitute_eval]

theorem compiled_substitute (v : K) (D : Data r) (b : Fin r → AffineIndex s) (x : Index s) :
    compiled v (substitute D b) x = compiled v D (fun i => (b i).eval x) := by
  simp only [compiled_eq_value, value_substitute]

end
end JonesRec.Holonomic.RecipeSubstitution
