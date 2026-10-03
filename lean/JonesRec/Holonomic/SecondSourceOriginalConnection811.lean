import JonesRec.Holonomic.FirstK2RemainingBinding811
import JonesRec.Holonomic.SecondSourceAssembly811

/-! The full symbolic44 second-axis matrix. The eight stored remaining rows
are kernel bound to their actual coefficients, while direct and genuine
child rows retain the existing literal templates. No source transition is
assumed; the actual matrix specialization and source law are proved below. -/
namespace JonesRec.Holonomic.SecondSourceOriginalConnection811
open ThirdEndpointSource811 SecondSourceAssembly811
open FirstK2RemainingRows811 SecondSourceDirectBinding811 SecondSourceDirectVolume811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def originalDirectRow (v N Y Z : K) (i : Fin 8) (t : Fin 4) (c : Fin 44) : K :=
  let jd : Fin 11 × Fin 4 := finProdFinEquiv.symm c
  if h : jd.1.val<10 then
    originalIncidentMatrix v N Y i ⟨jd.1.val,h⟩ *
      tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y) t jd.2
  else 0

def originalChildRow (v N Y Z : K) (t : Fin 4) (c : Fin 44) : K :=
  let jd : Fin 11 × Fin 4 := finProdFinEquiv.symm c
  if jd.1=10 then SecondSourceChild811.flatChildMatrix v N Y Z t jd.2 else 0

def originalConnection44 (v N Y Z : K) : Matrix (Fin 44) (Fin 44) K :=
  fun r c =>
    let it : Fin 11 × Fin 4 := finProdFinEquiv.symm r
    ![originalRemaining v N Y Z 0 it.2 c,
      originalDirectRow v N Y Z 0 it.2 c,
      originalDirectRow v N Y Z 1 it.2 c,
      originalDirectRow v N Y Z 2 it.2 c,
      originalRemaining v N Y Z 1 it.2 c,
      originalDirectRow v N Y Z 3 it.2 c,
      originalDirectRow v N Y Z 4 it.2 c,
      originalDirectRow v N Y Z 5 it.2 c,
      originalDirectRow v N Y Z 6 it.2 c,
      originalDirectRow v N Y Z 7 it.2 c,
      originalChildRow v N Y Z it.2 c] it.1

theorem actual_matrix_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (h2 : k2<n) :
    originalConnection44 v (v^n) ((v^k2)^2) ((v^k3)^2)=serializedMatrix v n k2 k3 := by
  funext r c
  rcases (finProdFinEquiv : Fin 11 × Fin 4 ≃ Fin 44).surjective r with ⟨⟨i,t⟩,rfl⟩
  simp only [originalConnection44,serializedMatrix,Equiv.symm_apply_apply,sourceMatrix]
  fin_cases i <;> simp only [Matrix.cons_val]
  · exact FirstK2RemainingBinding811.original_remaining_matrix_at v n k2 k3 h2 0 t c
  · rfl
  · rfl
  · rfl
  · exact FirstK2RemainingBinding811.original_remaining_matrix_at v n k2 k3 h2 1 t c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem actual_original_source_k2 (v : K) [Ore.QGeneric v]
    (n k2 k3 : ℕ) (h2 : k2<n) :
    serializedSource44 v n (k2+1) k3=
      (originalConnection44 v (v^n) ((v^k2)^2) ((v^k3)^2)).mulVec
        (serializedSource44 v n k2 k3) := by
  rw [actual_matrix_at v n k2 k3 h2]
  exact actual_serialized_k2 v n k2 k3 h2

#print axioms actual_matrix_at
#print axioms actual_original_source_k2
end
end JonesRec.Holonomic.SecondSourceOriginalConnection811
