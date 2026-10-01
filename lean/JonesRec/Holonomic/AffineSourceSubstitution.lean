import JonesRec.Holonomic.MixedFactorialRelation

/-! Affine substitution of the source indices, as used when an affine
boundary eliminates one coordinate after residue refinement. -/
namespace JonesRec.Holonomic
variable {r s : ℕ}

namespace AffineIndex

def substitute (a : AffineIndex r) (b : Fin r → AffineIndex s) : AffineIndex s where
  constant := a.constant + ∑ i, a.coeff i * (b i).constant
  coeff j := ∑ i, a.coeff i * (b i).coeff j

theorem substitute_eval (a : AffineIndex r) (b : Fin r → AffineIndex s) (n : Index s) :
    (a.substitute b).eval n = a.eval (fun i => (b i).eval n) := by
  simp only [substitute, eval, linear, Finset.sum_mul, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib, mul_assoc]
  rw [Finset.sum_comm]
  ring


end AffineIndex

namespace QuadraticIndex

def ofAffine (a : AffineIndex r) : QuadraticIndex r := ⟨a, fun _ _ => 0⟩
def add (a b : QuadraticIndex r) : QuadraticIndex r where
  affine := ⟨a.affine.constant+b.affine.constant, fun i => a.affine.coeff i+b.affine.coeff i⟩
  matrix i j := a.matrix i j+b.matrix i j
def scale (z : ℤ) (a : QuadraticIndex r) : QuadraticIndex r where
  affine := ⟨z*a.affine.constant, fun i => z*a.affine.coeff i⟩
  matrix i j := z*a.matrix i j
def sum {ι : Type*} (I : Finset ι) (a : ι → QuadraticIndex r) : QuadraticIndex r where
  affine := ⟨∑ t ∈ I, (a t).affine.constant, fun i => ∑ t ∈ I, (a t).affine.coeff i⟩
  matrix i j := ∑ t ∈ I, (a t).matrix i j

def affineProduct (a b : AffineIndex r) : QuadraticIndex r where
  affine := ⟨a.constant*b.constant, fun i => a.constant*b.coeff i+b.constant*a.coeff i⟩
  matrix i j := a.coeff i*b.coeff j

theorem eval_ofAffine (a : AffineIndex r) (n : Index r) :
    (ofAffine a).eval n = a.eval n := by simp [ofAffine, eval, bilinear]
theorem eval_add_index (a b : QuadraticIndex r) (n : Index r) :
    (add a b).eval n = a.eval n+b.eval n := by
  simp only [add, eval, AffineIndex.eval, AffineIndex.linear, bilinear,
    add_mul, Finset.sum_add_distrib]
  ring
theorem eval_scale (z : ℤ) (a : QuadraticIndex r) (n : Index r) :
    (scale z a).eval n = z*a.eval n := by
  simp only [scale, eval, AffineIndex.eval, AffineIndex.linear, bilinear,
    mul_add, Finset.mul_sum, mul_assoc]

theorem eval_sum {ι : Type*} (I : Finset ι) (a : ι → QuadraticIndex r) (n : Index r) :
    (sum I a).eval n = ∑ t ∈ I, (a t).eval n := by
  simp only [sum, eval, AffineIndex.eval, AffineIndex.linear, bilinear,
    Finset.sum_mul, Finset.sum_add_distrib]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := I)]

theorem eval_affineProduct (a b : AffineIndex r) (n : Index r) :
    (affineProduct a b).eval n = a.eval n*b.eval n := by
  simp only [affineProduct, eval, AffineIndex.eval, AffineIndex.linear, bilinear,
    add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  have h1 : (∑ i, a.constant*b.coeff i*n i) = ∑ i, a.constant*(b.coeff i*n i) := by
    apply Finset.sum_congr rfl; intro i _; ring
  have h2 : (∑ i, b.constant*a.coeff i*n i) = ∑ i, a.coeff i*n i*b.constant := by
    apply Finset.sum_congr rfl; intro i _; ring
  have h3 : (∑ i, ∑ j, a.coeff i*b.coeff j*n i*n j) =
      ∑ i, ∑ j, a.coeff i*n i*(b.coeff j*n j) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [h1, h2, h3]
  rw [Finset.sum_comm (f := fun i j => a.coeff i*n i*(b.coeff j*n j))]
  simp only [mul_assoc]
  ring

def substitute (a : QuadraticIndex r) (b : Fin r → AffineIndex s) : QuadraticIndex s :=
  add (ofAffine (a.affine.substitute b))
    (sum Finset.univ (fun i => sum Finset.univ (fun j => scale (a.matrix i j) (affineProduct (b i) (b j)))))

theorem substitute_eval (a : QuadraticIndex r) (b : Fin r → AffineIndex s) (n : Index s) :
    (a.substitute b).eval n = a.eval (fun i => (b i).eval n) := by
  simp only [substitute, eval_add_index, eval_ofAffine, AffineIndex.substitute_eval,
    eval_sum, eval_scale, eval_affineProduct]
  simp only [eval, bilinear, mul_assoc]

end QuadraticIndex
end JonesRec.Holonomic
