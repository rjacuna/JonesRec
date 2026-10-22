import JonesRec.SkeinUV.WeylDictionary

/-! Exact monomial-denominator and boundary-lattice transport used before
Weyl descent. The supported numerator keys are shifted by the denominator,
divided by the boundary lattice scales, then adjusted in the A exponent. -/
namespace JonesRec.SkeinUV.CharacterDescent.LaurentDictionary
open scoped BigOperators
open WeylDictionary
noncomputable section

def lattice (den k : Key) : Prop := (k.2.1-den.2.1)%2=0 ∧ (k.2.2-den.2.2)%4=0

def transport (den k : Key) : Key :=
  let i := (k.2.1-den.2.1)/2
  let j := (k.2.2-den.2.2)/4
  (k.1-den.1-2*i-2*j,i,j)

def restore (den k : Key) : Key :=
  (k.1+den.1+2*k.2.1+2*k.2.2,2*k.2.1+den.2.1,4*k.2.2+den.2.2)

theorem restore_transport (den k : Key) (h : lattice den k) : restore den (transport den k)=k := by
  rcases den with ⟨a,b,c⟩
  rcases k with ⟨e,i,j⟩
  simp only [lattice] at h
  simp only [restore,transport,Prod.mk.injEq]
  omega

theorem transport_injective (den a b : Key) (ha : lattice den a) (hb : lattice den b)
    (h : transport den a=transport den b) : a=b := by
  rw [← restore_transport den a ha,← restore_transport den b hb,h]

variable {K : Type*} [Field K]

def supportedLattice (num : Key →₀ K) (den : Key) : Prop := ∀ k ∈ num.support, lattice den k

/-- Division by the one denominator monomial, followed by the exact exponent
transport. Finsupp aggregates contributions; injectivity below proves that
accepted inputs never collide, as required by the source dictionary assignment. -/
def groups (num : Key →₀ K) (den : Key) (dc : K) : Key →₀ K :=
  num.sum fun k c => Finsupp.single (transport den k) (c/dc)

theorem groups_lookup (num : Key →₀ K) (den : Key) (dc : K)
    (hl : supportedLattice num den) (k : Key) (hk : k ∈ num.support) :
    groups num den dc (transport den k)=num k/dc := by
  classical
  rw [groups,Finsupp.sum_apply,Finsupp.sum]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b hb hbk
    apply Finsupp.single_eq_of_ne
    intro heq
    exact hbk (transport_injective den b k (hl b hb) (hl k hk) heq.symm)
  · exact fun hn => (hn hk).elim

/-- The value after dividing by a monomial denominator. This expression also
covers negative shifted exponents and arbitrary nonzero denominator scalar. -/
def value (num : Key →₀ K) (den : Key) (dc : K) (A u v : Kˣ) : K :=
  num.sum fun k c => c/dc *
    ((A^(k.1-den.1):Kˣ):K) * ((u^(k.2.1-den.2.1):Kˣ):K) * ((v^(k.2.2-den.2.2):Kˣ):K)

theorem monomial_transport (den k : Key) (h : lattice den k) (A u v : Kˣ) :
    ((A^(k.1-den.1):Kˣ):K) * ((u^(k.2.1-den.2.1):Kˣ):K) * ((v^(k.2.2-den.2.2):Kˣ):K) =
      monomial A (A^(2:ℤ)*u^(2:ℤ)) (A^(2:ℤ)*v^(4:ℤ)) (transport den k) := by
  have hi : k.2.1-den.2.1=2*((k.2.1-den.2.1)/2) := by have := h.1; omega
  have hj : k.2.2-den.2.2=4*((k.2.2-den.2.2)/4) := by have := h.2; omega
  have ht := lattice_transport A u v (k.1-den.1) ((k.2.1-den.2.1)/2) ((k.2.2-den.2.2)/4)
  calc
    _ = ((A^(k.1-den.1) * u^(2*((k.2.1-den.2.1)/2)) *
        v^(4*((k.2.2-den.2.2)/4)) : Kˣ) : K) := by simp only [Units.val_mul,← hi,← hj]
    _ = _ := by simpa only [Units.val_mul,monomial,transport] using
        (congrArg (fun z : Kˣ => (z:K)) ht)

theorem value_groups (num : Key →₀ K) (den : Key) (dc : K)
    (hl : supportedLattice num den) (A u v : Kˣ) :
    value num den dc A u v =
      (groups num den dc).sum (fun k c => c * monomial A (A^(2:ℤ)*u^(2:ℤ)) (A^(2:ℤ)*v^(4:ℤ)) k) := by
  classical
  rw [groups,Finsupp.sum_sum_index]
  · unfold value
    apply Finsupp.sum_congr
    intro k hk
    rw [Finsupp.sum_single_index (by simp)]
    rw [← monomial_transport den k (hl k hk)]
    ring
  · simp
  · intros; simp [add_mul]

end
end JonesRec.SkeinUV.CharacterDescent.LaurentDictionary
#print axioms JonesRec.SkeinUV.CharacterDescent.LaurentDictionary.restore_transport
#print axioms JonesRec.SkeinUV.CharacterDescent.LaurentDictionary.groups_lookup
#print axioms JonesRec.SkeinUV.CharacterDescent.LaurentDictionary.value_groups

namespace JonesRec.SkeinUV.CharacterDescent.LaurentDictionary
open WeylDictionary
noncomputable section
variable {K L : Type*} [Field K] [Field L]

def valueMap (f : K →+* L) (num : Key →₀ K) (den : Key) (dc : K) (A u v : Lˣ) : L :=
  num.sum fun k c => f (c/dc) *
    ((A^(k.1-den.1):Lˣ):L) * ((u^(k.2.1-den.2.1):Lˣ):L) * ((v^(k.2.2-den.2.2):Lˣ):L)

theorem valueMap_groups (f : K →+* L) (num : Key →₀ K) (den : Key) (dc : K)
    (hl : supportedLattice num den) (A u v : Lˣ) :
    valueMap f num den dc A u v =
      (groups num den dc).sum
        (fun k c => f c * monomial A (A^(2:ℤ)*u^(2:ℤ)) (A^(2:ℤ)*v^(4:ℤ)) k) := by
  classical
  rw [groups,Finsupp.sum_sum_index]
  · unfold valueMap
    apply Finsupp.sum_congr
    intro k hk
    rw [Finsupp.sum_single_index (by simp)]
    rw [← monomial_transport den k (hl k hk)]
    ring
  · simp
  · intros; simp [map_add,add_mul]

def rawValue (f : K →+* L) (num : Key →₀ K) (A u v : Lˣ) : L :=
  num.sum fun k c => f c * monomial A u v k

theorem monomial_sub (k den : Key) (A u v : Lˣ) :
    ((A^(k.1-den.1):Lˣ):L) * ((u^(k.2.1-den.2.1):Lˣ):L) * ((v^(k.2.2-den.2.2):Lˣ):L) =
      monomial A u v k / monomial A u v den := by
  have h : A^(k.1-den.1)*u^(k.2.1-den.2.1)*v^(k.2.2-den.2.2) =
      (A^k.1*u^k.2.1*v^k.2.2)/(A^den.1*u^den.2.1*v^den.2.2) := by
    simp only [zpow_sub,div_eq_mul_inv,mul_inv_rev]
    ac_rfl
  simpa only [monomial,Units.val_mul,Units.val_div_eq_div_val] using congrArg (fun z : Lˣ => (z:L)) h

theorem valueMap_quotient (f : K →+* L) (num : Key →₀ K) (den : Key) (dc : K)
    (A u v : Lˣ) :
    valueMap f num den dc A u v = rawValue f num A u v / (f dc * monomial A u v den) := by
  classical
  unfold valueMap rawValue
  rw [Finsupp.sum,Finsupp.sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    _ = f (num k/dc) * (((A^(k.1-den.1):Lˣ):L) *
      ((u^(k.2.1-den.2.1):Lˣ):L) * ((v^(k.2.2-den.2.2):Lˣ):L)) := by ring
    _ = _ := by rw [monomial_sub,map_div₀]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

end
end JonesRec.SkeinUV.CharacterDescent.LaurentDictionary
#print axioms JonesRec.SkeinUV.CharacterDescent.LaurentDictionary.valueMap_groups
#print axioms JonesRec.SkeinUV.CharacterDescent.LaurentDictionary.valueMap_quotient
