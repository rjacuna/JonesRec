import JonesRec.Ore.GeneratingWindowBounds
import JonesRec.Holonomic.RatFuncHeight

/-! Fraction witnesses which retain the same distinguished parameter A through
an arbitrary tower of auxiliary generating variables. Auxiliary degrees need
not be bounded; the A coefficient degree is bounded uniformly. -/
namespace JonesRec.Holonomic.TowerBaseHeight
open Polynomial JonesRec.Ore
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K F : Type*} [Field K] [Field F]

abbrev band (r B : ℕ) := towerBand (degreeBand K B) r

lemma band_mul {r B C : ℕ} {p q : PolyTower.ring K[X] r}
    (hp : p ∈ band r B) (hq : q ∈ band r C) : p*q ∈ band r (B+C) := by
  induction r with
  | zero => exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq)
  | succ r ih =>
    change ∀ j, ((p : Polynomial (PolyTower.ring K[X] r)) * q).coeff j ∈ band r (B+C)
    intro j
    have he := Polynomial.coeff_mul (p : Polynomial (PolyTower.ring K[X] r)) q j
    exact he.symm ▸ AddSubgroup.sum_mem (band r (B+C))
      (fun z _ => ih (hp z.1) (hq z.2))

lemma band_one (r : ℕ) : (1 : PolyTower.ring K[X] r) ∈ band r 0 := by
  induction r with
  | zero => change (1 : K[X]).natDegree ≤ 0; simp
  | succ r ih =>
    change ∀ j, (1 : Polynomial (PolyTower.ring K[X] r)).coeff j ∈ band r 0
    intro j
    by_cases hj : j=0
    · subst j; simpa using ih
    · simp only [Polynomial.coeff_one,if_neg hj]
      exact (towerBand (degreeBand K 0) r).zero_mem

lemma band_mono {r B C : ℕ} (h : B ≤ C) {p : PolyTower.ring K[X] r}
    (hp : p ∈ band r B) : p ∈ band r C := by
  induction r with
  | zero => exact hp.trans h
  | succ r ih => exact fun j => ih (hp j)

lemma band_prod {r : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → PolyTower.ring K[X] r) (B : ι → ℕ)
    (hp : ∀ i ∈ s, p i ∈ band r (B i)) :
    (∏ i ∈ s, p i) ∈ band r (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using band_one (K:=K) r
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact band_mul (hp i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hp j (Finset.mem_insert_of_mem hj)))

lemma band_C {r B : ℕ} {p : PolyTower.ring K[X] r} (hp : p ∈ band r B) :
    (Polynomial.C p : PolyTower.ring K[X] (r+1)) ∈ band (r+1) B := by
  change ∀ j, (Polynomial.C p : Polynomial (PolyTower.ring K[X] r)).coeff j ∈ band r B
  intro j
  by_cases hj : j=0
  · subst j; simpa using hp
  · simp only [Polynomial.coeff_C,if_neg hj]
    exact (band r B).zero_mem

lemma band_X (r : ℕ) :
    (Polynomial.X : PolyTower.ring K[X] (r+1)) ∈ band (r+1) 0 := by
  change ∀ j, (Polynomial.X : Polynomial (PolyTower.ring K[X] r)).coeff j ∈ band r 0
  intro j
  by_cases hj : j=1
  · subst j; simpa using band_one (K:=K) r
  · simpa only [Polynomial.coeff_X,if_neg (Ne.symm hj)] using (band (K:=K) r 0).zero_mem

/-- A genuine polynomial numerator/denominator in all generating variables.
Both lie in a uniform A-degree band. The denominator is nonzero in the
ambient field; the map need not be surjective. -/
def Bounded (r : ℕ) (φ : PolyTower.ring K[X] r →+* F) (f : F) (B : ℕ) : Prop :=
  ∃ p d : PolyTower.ring K[X] r, φ d ≠ 0 ∧ p ∈ band r B ∧ d ∈ band r B ∧ φ d*f=φ p

lemma mono {r B C : ℕ} {φ : PolyTower.ring K[X] r →+* F} {f : F}
    (hf : Bounded r φ f B) (h : B ≤ C) : Bounded r φ f C := by
  obtain ⟨p,d,hd,hp,hD,he⟩ := hf
  exact ⟨p,d,hd,band_mono h hp,band_mono h hD,he⟩

lemma zero (r : ℕ) (φ : PolyTower.ring K[X] r →+* F) : Bounded r φ 0 0 := by
  exact ⟨0,1,by simp,(band r 0).zero_mem,band_one r,by simp⟩

lemma one (r : ℕ) (φ : PolyTower.ring K[X] r →+* F) : Bounded r φ 1 0 := by
  exact ⟨1,1,by simp,band_one r,band_one r,by simp⟩

lemma polynomial {r B : ℕ} (φ : PolyTower.ring K[X] r →+* F)
    (p : PolyTower.ring K[X] r) (hp : p ∈ band r B) : Bounded r φ (φ p) B := by
  exact ⟨p,1,by simp,hp,band_mono (Nat.zero_le B) (band_one r),by simp⟩

lemma generating_variable (r : ℕ) (φ : PolyTower.ring K[X] (r+1) →+* F) :
    Bounded (r+1) φ (φ Polynomial.X) 0 := polynomial φ _ (band_X r)

lemma mul {r B C : ℕ} {φ : PolyTower.ring K[X] r →+* F} {f g : F}
    (hf : Bounded r φ f B) (hg : Bounded r φ g C) : Bounded r φ (f*g) (B+C) := by
  obtain ⟨p,d,hd,hp,hD,he⟩ := hf
  obtain ⟨p',d',hd',hp',hD',he'⟩ := hg
  refine ⟨p*p',d*d',by rw [map_mul]; exact mul_ne_zero hd hd',
    band_mul hp hp',band_mul hD hD',?_⟩
  rw [map_mul,map_mul,←he,←he']
  ring

lemma add {r B C : ℕ} {φ : PolyTower.ring K[X] r →+* F} {f g : F}
    (hf : Bounded r φ f B) (hg : Bounded r φ g C) : Bounded r φ (f+g) (B+C) := by
  obtain ⟨p,d,hd,hp,hD,he⟩ := hf
  obtain ⟨p',d',hd',hp',hD',he'⟩ := hg
  refine ⟨p*d'+d*p',d*d',by rw [map_mul]; exact mul_ne_zero hd hd',
    (band r (B+C)).add_mem (band_mul hp hD') (band_mul hD hp'),band_mul hD hD',?_⟩
  rw [map_mul,map_add,map_mul,map_mul,←he,←he']
  ring

lemma neg {r B : ℕ} {φ : PolyTower.ring K[X] r →+* F} {f : F}
    (hf : Bounded r φ f B) : Bounded r φ (-f) B := by
  obtain ⟨p,d,hd,hp,hD,he⟩ := hf
  exact ⟨-p,d,hd,(band r B).neg_mem hp,hD,by rw [mul_neg,he,map_neg]⟩

lemma inv {r B : ℕ} {φ : PolyTower.ring K[X] r →+* F} {f : F}
    (hf : Bounded r φ f B) : Bounded r φ f⁻¹ B := by
  by_cases hf0 : f=0
  · subst f; simpa using mono (zero r φ) (Nat.zero_le B)
  obtain ⟨p,d,hd,hp,hD,he⟩ := hf
  have hp0 : φ p ≠ 0 := by rw [←he]; exact mul_ne_zero hd hf0
  refine ⟨d,p,hp0,hD,hp,?_⟩
  rw [←he,mul_assoc,mul_inv_cancel₀ hf0,mul_one]

lemma pow {r B : ℕ} {φ : PolyTower.ring K[X] r →+* F} {f : F}
    (hf : Bounded r φ f B) (n : ℕ) : Bounded r φ (f^n) (n*B) := by
  induction n with
  | zero => simpa using one r φ
  | succ n ih => simpa only [pow_succ,Nat.succ_mul] using mul ih hf

lemma zpow {r B : ℕ} {φ : PolyTower.ring K[X] r →+* F} {f : F}
    (hf : Bounded r φ f B) (n : ℤ) : Bounded r φ (f^n) (n.natAbs*B) := by
  cases n with
  | ofNat n =>
    change Bounded r φ (f^(n:ℤ)) (n*B)
    simpa only [zpow_natCast] using pow hf n
  | negSucc n => simpa only [Int.natAbs_negSucc,zpow_negSucc] using inv (pow hf (n+1))

lemma prod {r : ℕ} {φ : PolyTower.ring K[X] r →+* F} {ι : Type*}
    (s : Finset ι) (f : ι → F) (B : ι → ℕ)
    (hf : ∀ i ∈ s, Bounded r φ (f i) (B i)) :
    Bounded r φ (∏ i ∈ s, f i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one r φ
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma sum {r : ℕ} {φ : PolyTower.ring K[X] r →+* F} {ι : Type*}
    (s : Finset ι) (f : ι → F) (B : ι → ℕ)
    (hf : ∀ i ∈ s, Bounded r φ (f i) (B i)) :
    Bounded r φ (∑ i ∈ s, f i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero r φ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- All coefficients can be cleared in the same generating tower, while
retaining the distinguished parameter degree. -/
theorem common_denominator {r : ℕ} {φ : PolyTower.ring K[X] r →+* F}
    {ι : Type*} [Fintype ι] (f : ι → F) (B : ι → ℕ)
    (hf : ∀ i, Bounded r φ (f i) (B i)) :
    ∃ d : PolyTower.ring K[X] r, φ d ≠ 0 ∧ d ∈ band r (∑ i, B i) ∧
      ∃ p : ι → PolyTower.ring K[X] r, ∀ i,
        p i ∈ band r (∑ j, B j) ∧ φ d*f i = φ (p i) := by
  classical
  choose p d hd hp hD he using hf
  let D := ∏ i, d i
  have hDn : φ D ≠ 0 := by
    rw [show D = ∏ i, d i from rfl,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)
  refine ⟨D,hDn,band_prod _ d B (fun i _ => hD i),
    fun i => (∏ j ∈ Finset.univ.erase i, d j)*p i,?_⟩
  intro i
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have hsplit : D = (∏ j ∈ Finset.univ.erase i, d j)*d i :=
    (Finset.prod_erase_mul _ _ hi).symm
  constructor
  · have hb := band_mul (band_prod (Finset.univ.erase i) d B (fun j _ => hD j)) (hp i)
    simpa only [Finset.sum_erase_add _ _ hi] using hb
  · rw [hsplit,map_mul,map_mul,mul_assoc,he]

/-- Clear a polynomial-Q coefficient family in the same parameter tower.
Q-degree is unchanged and A-degree costs the number of scalar coefficients. -/
theorem clear_polynomial_family {r : ℕ} {ι : Type*} [Fintype ι]
    (φ : PolyTower.ring K[X] r →+* F) (f : ι → F[X]) (D H : ℕ)
    (hD : ∀ i, (f i).natDegree ≤ D)
    (hH : ∀ i (j : Fin (D+1)), Bounded r φ ((f i).coeff j.val) H) :
    ∃ d : PolyTower.ring K[X] r, φ d ≠ 0 ∧
      d ∈ band r (Fintype.card ι*(D+1)*H) ∧
      ∃ p : ι → Polynomial (PolyTower.ring K[X] r),
        (∀ i, (p i).natDegree ≤ D) ∧
        (∀ i j, (p i).coeff j ∈ band r (Fintype.card ι*(D+1)*H)) ∧
        ∀ i, (p i).map φ = Polynomial.C (φ d)*f i := by
  classical
  obtain ⟨d,hd,hdb,a,ha⟩ := common_denominator
    (fun z : ι × Fin (D+1) => (f z.1).coeff z.2.val)
    (fun _ => H) (fun z => hH z.1 z.2)
  have hcount : (∑ _ : ι × Fin (D+1), H) = Fintype.card ι*(D+1)*H := by
    simp [Nat.mul_assoc]
  rw [hcount] at hdb ha
  let p : ι → Polynomial (PolyTower.ring K[X] r) :=
    fun i => Polynomial.ofFn (D+1) (fun j => a (i,j))
  refine ⟨d,hd,hdb,p,?_,?_,?_⟩
  · intro i
    exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) _)
  · intro i j
    by_cases hj : j < D+1
    · simpa only [p,Polynomial.ofFn_coeff_eq_val_of_lt _ hj] using (ha (i,⟨j,hj⟩)).1
    · rw [show (p i).coeff j = 0 from Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj)]
      exact (band r _).zero_mem
  · intro i
    ext j
    rw [Polynomial.coeff_map,Polynomial.coeff_C_mul]
    by_cases hj : j < D+1
    · simpa only [p,Polynomial.ofFn_coeff_eq_val_of_lt _ hj] using (ha (i,⟨j,hj⟩)).2.symm
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hD i) (by omega))]
      simp only [p,Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj),map_zero,mul_zero]

/-- Extend the tower coefficient map by one actual rational generating variable. -/
def lift (r : ℕ) (φ : PolyTower.ring K[X] r →+* F) :
    PolyTower.ring K[X] (r+1) →+* RatFunc F :=
  (algebraMap F[X] (RatFunc F)).comp (Polynomial.mapRingHom φ)

lemma lift_C {r : ℕ} (φ : PolyTower.ring K[X] r →+* F)
    (p : PolyTower.ring K[X] r) :
    lift r φ (Polynomial.C p) = RatFunc.C (φ p) := by
  change algebraMap F[X] (RatFunc F) ((Polynomial.C p).map φ) = _
  rw [Polynomial.map_C,RatFunc.algebraMap_C]

lemma lift_constant {r B : ℕ} {φ : PolyTower.ring K[X] r →+* F} {f : F}
    (hf : Bounded r φ f B) : Bounded (r+1) (lift r φ) (RatFunc.C f) B := by
  obtain ⟨p,d,hd,hp,hD,he⟩ := hf
  refine ⟨Polynomial.C p,Polynomial.C d,?_,band_C hp,band_C hD,?_⟩
  · rw [lift_C]
    simpa only [map_zero] using (RatFunc.C_injective).ne hd
  · rw [lift_C,lift_C,←map_mul,he]

/-- Canonical numerator/denominator coefficients at the lower generating rank
supply an actual upper-rank fraction witness. This bounds the distinguished A,
not the newly adjoined generating variable. -/
theorem lift_ratFunc_of_coefficients {r D H : ℕ}
    (φ : PolyTower.ring K[X] r →+* F) (f : RatFunc F)
    (hN : f.num.natDegree ≤ D) (hD : f.denom.natDegree ≤ D)
    (hH : ∀ b : Bool, ∀ j : Fin (D+1), Bounded r φ
      ((if b then f.num else f.denom).coeff j.val) H) :
    Bounded (r+1) (lift r φ) f (2*(D+1)*H) := by
  classical
  obtain ⟨e,he,heB,c,hc⟩ := common_denominator
    (fun z : Bool × Fin (D+1) => (if z.1 then f.num else f.denom).coeff z.2.val)
    (fun _ => H) (fun z => hH z.1 z.2)
  have hcount : (∑ _ : Bool × Fin (D+1), H) = 2*(D+1)*H := by
    simp [Nat.mul_assoc]
  rw [hcount] at heB hc
  let p : Bool → Polynomial (PolyTower.ring K[X] r) :=
    fun b => Polynomial.ofFn (D+1) (fun j => c (b,j))
  have hpB : ∀ b, (p b : PolyTower.ring K[X] (r+1)) ∈ band (r+1) (2*(D+1)*H) := by
    intro b j
    by_cases hj : j < D+1
    · simpa only [p,Polynomial.ofFn_coeff_eq_val_of_lt _ hj] using (hc (b,⟨j,hj⟩)).1
    · change (p b).coeff j ∈ band r _
      rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj)]
      exact (band r _).zero_mem
  have hmap : ∀ b, (p b).map φ = Polynomial.C (φ e)*(if b then f.num else f.denom) := by
    intro b
    ext j
    rw [Polynomial.coeff_map,Polynomial.coeff_C_mul]
    by_cases hj : j < D+1
    · simpa only [p,Polynomial.ofFn_coeff_eq_val_of_lt _ hj] using (hc (b,⟨j,hj⟩)).2.symm
    · have hb : (if b then f.num else f.denom).natDegree ≤ D := by
        cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> assumption
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb (by omega))]
      simp only [p,Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj),map_zero,mul_zero]
  have hlift : ∀ b, lift r φ (p b) =
      RatFunc.C (φ e)*algebraMap F[X] (RatFunc F) (if b then f.num else f.denom) := by
    intro b
    change algebraMap F[X] (RatFunc F) ((p b).map φ) = _
    rw [hmap,map_mul,RatFunc.algebraMap_C]
  refine ⟨p true,p false,?_,hpB true,hpB false,?_⟩
  · rw [hlift]
    exact mul_ne_zero (by simpa only [map_zero] using ((RatFunc.C_injective).ne he))
      (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
  · rw [hlift,hlift]
    simp only [Bool.false_eq_true,↓reduceIte]
    have hd : algebraMap F[X] (RatFunc F) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero f.denom_ne_zero
    have hf := (eq_div_iff hd).mp f.num_div_denom.symm
    rw [mul_assoc,mul_comm (algebraMap F[X] (RatFunc F) f.denom) f,hf]

universe u
/-- The actual coefficient fields used by repeated generating-variable lifts.
A is adjoined first and remains the distinguished parameter at every rank. -/
structure FieldBundle where
  carrier : Type u
  fieldInst : Field carrier

instance : CoeSort FieldBundle (Type u) := ⟨FieldBundle.carrier⟩
instance (L : FieldBundle) : Field L := L.fieldInst

def field (K : Type u) [Field K] : ℕ → FieldBundle
  | 0 => ⟨RatFunc K,inferInstance⟩
  | r+1 => ⟨RatFunc (field K r),inferInstance⟩

def embedding : (r : ℕ) → PolyTower.ring K[X] r →+* field K r
  | 0 => algebraMap K[X] (RatFunc K)
  | r+1 => lift r (embedding r)

theorem embedding_injective (r : ℕ) : Function.Injective (embedding (K:=K) r) := by
  induction r with
  | zero => exact RatFunc.algebraMap_injective K
  | succ r ih =>
    exact (RatFunc.algebraMap_injective (field K r)).comp (Polynomial.map_injective _ ih)

/-- A finite computed height from the actual canonical rational tower data. -/
def intrinsic : (r : ℕ) → field K r → ℕ
  | 0,f => RatFuncHeight.intrinsic f
  | r+1,f =>
      let D := max f.num.natDegree f.denom.natDegree
      2*(D+1)*(Finset.univ : Finset (Bool × Fin (D+1))).sup
        (fun z => intrinsic r ((if z.1 then f.num else f.denom).coeff z.2.val))

theorem bounded_intrinsic (r : ℕ) (f : field K r) :
    Bounded r (embedding r) f (intrinsic r f) := by
  induction r with
  | zero =>
    obtain ⟨p,d,hd,hp,hD,he⟩ := RatFuncHeight.bounded_intrinsic f
    exact ⟨p,d,RatFunc.algebraMap_ne_zero hd,hp,hD,he⟩
  | succ r ih =>
    let D := max f.num.natDegree f.denom.natDegree
    let H := (Finset.univ : Finset (Bool × Fin (D+1))).sup
      (fun z => intrinsic r ((if z.1 then f.num else f.denom).coeff z.2.val))
    apply lift_ratFunc_of_coefficients (embedding r) f
      (le_max_left _ _) (le_max_right _ _)
    intro b j
    apply mono (ih _)
    exact Finset.le_sup_of_le (Finset.mem_univ (b,j)) le_rfl

end
end JonesRec.Holonomic.TowerBaseHeight

#print axioms JonesRec.Holonomic.TowerBaseHeight.bounded_intrinsic
