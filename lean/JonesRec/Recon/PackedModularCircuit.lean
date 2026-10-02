import JonesRec.Recon.PolynomialCircuit
import JonesRec.Ore.PackedNat

/-! Modular symbolic polynomial checks by carry-free integer packing.
The positive and negative parts are packed separately, so negative carries
cannot alter residues. The check compares digits and requires equal
remaining tails, so their difference is zero. CRT uses a coefficient bound, not a bound on
the huge packed integer. All symbolic variables, including q, are retained.
-/
namespace JonesRec.Recon.PolynomialCircuit
open Polynomial

def pairMul {R : Type*} [CommSemiring R] (a b : R × R) : R × R :=
  (a.1*b.1+a.2*b.2, a.1*b.2+a.2*b.1)

def pairPow {R : Type*} [CommSemiring R] (a : R × R) : ℕ → R × R
  | 0 => (1,0)
  | n+1 => pairMul (pairPow a n) a

def parts {r : ℕ} {R : Type*} [CommSemiring R] (xs : Fin r → R) : Expr r → R × R
  | .int c => if 0 ≤ c then (c.natAbs,0) else (0,c.natAbs)
  | .var i => (xs i,0)
  | .add a b => ( (parts xs a).1+(parts xs b).1, (parts xs a).2+(parts xs b).2 )
  | .mul a b => pairMul (parts xs a) (parts xs b)
  | .pow a n => pairPow (parts xs a) n

theorem pairPow_sum {R : Type*} [CommSemiring R] (a : R × R) (n : ℕ) :
    (pairPow a n).1+(pairPow a n).2 = (a.1+a.2)^n := by
  induction n with
  | zero => simp [pairPow]
  | succ n hn =>
    simp only [pairPow,pairMul,pow_succ]
    calc
      _ = ((pairPow a n).1+(pairPow a n).2)*(a.1+a.2) := by ring
      _ = _ := by rw [hn]

theorem pairPow_diff {R S : Type*} [CommSemiring R] [CommRing S]
    (f : R →+* S) (a : R × R) (n : ℕ) :
    f (pairPow a n).1-f (pairPow a n).2 = (f a.1-f a.2)^n := by
  induction n with
  | zero => simp [pairPow]
  | succ n hn =>
    simp only [pairPow,pairMul,map_add,map_mul,pow_succ]
    calc
      _ = (f (pairPow a n).1-f (pairPow a n).2)*(f a.1-f a.2) := by ring
      _ = _ := by rw [hn]

theorem parts_diff {r : ℕ} {R S : Type*} [CommSemiring R] [CommRing S]
    (f : R →+* S) (xs : Fin r → R) (e : Expr r) :
    f (parts xs e).1-f (parts xs e).2 = eval (fun i => f (xs i)) e := by
  induction e with
  | int c =>
    simp only [parts,eval]
    split_ifs with hc
    · simp only [map_natCast,map_zero,sub_zero]
      have h : (c.natAbs : ℤ) = c := Int.ofNat_natAbs_of_nonneg hc
      simpa using congrArg (Int.castRingHom S) h
    · simp only [map_natCast,map_zero,zero_sub]
      have h : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos (by omega)
      have hh := congrArg (Int.castRingHom S) h
      simpa using congrArg Neg.neg hh
  | var i => simp [parts,eval]
  | add a b ha hb => simp only [parts,eval,map_add]; rw [← ha,← hb]; ring
  | mul a b ha hb => simp only [parts,eval,pairMul,map_add,map_mul]; rw [← ha,← hb]; ring
  | pow a n ha => rw [parts,pairPow_diff,ha]; rfl

theorem parts_map {r : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (xs : Fin r → R) (e : Expr r) :
    (f (parts xs e).1, f (parts xs e).2) = parts (fun i => f (xs i)) e := by
  have hp (a : R × R) (n : ℕ) :
      (f (pairPow a n).1,f (pairPow a n).2) = pairPow (f a.1,f a.2) n := by
    induction n with
    | zero => simp [pairPow]
    | succ n hn => simp only [pairPow,pairMul,map_add,map_mul]; rw [← hn]
  induction e with
  | int c => simp only [parts]; split_ifs <;> simp
  | var i => simp [parts]
  | add a b ha hb => simp only [parts,map_add]; rw [← ha,← hb]
  | mul a b ha hb => simp only [parts,pairMul,map_add,map_mul]; rw [← ha,← hb]
  | pow a n ha => simp only [parts,hp]; rw [ha]

theorem parts_mass {r : ℕ} (e : Expr r) :
    (parts (fun _ => (1 : ℕ)) e).1+(parts (fun _ => (1 : ℕ)) e).2 = mass e := by
  induction e with
  | int c => simp [parts,mass]; split_ifs <;> simp
  | var i => simp [parts,mass]
  | add a b ha hb => simp only [parts,mass]; omega
  | mul a b ha hb =>
    simp only [parts,pairMul,mass]
    calc
      _ = ((parts (fun _ => (1 : ℕ)) a).1+(parts (fun _ => (1 : ℕ)) a).2)*
        ((parts (fun _ => (1 : ℕ)) b).1+(parts (fun _ => (1 : ℕ)) b).2) := by ring
      _ = _ := by rw [ha,hb]
  | pow a n ha => simp only [parts,mass,pairPow_sum,ha]

theorem nat_coeff_le_eval_one (P : ℕ[X]) (k : ℕ) : P.coeff k ≤ P.eval 1 := by
  classical
  by_cases hk : k ∈ P.support
  · rw [Polynomial.eval_eq_sum,Polynomial.sum]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.mp hk]
    exact Nat.zero_le _

def digitsCheck (b p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,a,c => a == c
  | n+1,a,c => if a == c then true else
      (a % b % p == c % b % p) && digitsCheck b p n (a/b) (c/b)

theorem digitsCheck_spec {b p n a c : ℕ} (h : digitsCheck b p n a c = true) :
    ∀ k, (a/b^k)%b%p = (c/b^k)%b%p := by
  induction n generalizing a c with
  | zero => simp only [digitsCheck,beq_iff_eq] at h; simp [h]
  | succ n hn =>
    simp only [digitsCheck] at h
    split_ifs at h with he
    · have he' : a = c := by simpa using he
      simp [he']
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    intro k
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have hh := hn h.2 k
      simpa only [Nat.div_div_eq_div_mul,← pow_succ'] using hh

noncomputable def natParts {r : ℕ} (L : ℕ) (e : Expr r) : ℕ[X] × ℕ[X] :=
  parts (fun i => Polynomial.X ^ ((L+1)^i.val)) e

theorem natParts_bound {r : ℕ} (L : ℕ) (e : Expr r) (k : ℕ) :
    (natParts L e).1.coeff k ≤ mass e ∧ (natParts L e).2.coeff k ≤ mass e := by
  have h := parts_map (Polynomial.evalRingHom (1 : ℕ))
    (fun i : Fin r => Polynomial.X ^ ((L+1)^i.val)) e
  have hs : (natParts L e).1.eval 1+(natParts L e).2.eval 1 = mass e := by
    have hh := congrArg (fun z : ℕ × ℕ => z.1+z.2) h
    simpa [natParts,parts_mass] using hh
  exact ⟨(nat_coeff_le_eval_one _ k).trans (by omega),
    (nat_coeff_le_eval_one _ k).trans (by omega)⟩

theorem packed_parts_diff {r : ℕ} (L : ℕ) (e : Expr r) :
    (natParts L e).1.map (Nat.castRingHom ℤ) -
      (natParts L e).2.map (Nat.castRingHom ℤ) = pack r L (denote e) := by
  rw [pack_denote]
  have h := parts_diff (Polynomial.mapRingHom (Nat.castRingHom ℤ))
    (fun i : Fin r => Polynomial.X ^ ((L+1)^i.val)) e
  simpa [natParts] using h

theorem pairPow_zero_right {R : Type*} [CommSemiring R] (a : R) (n : ℕ) :
    pairPow (a,0) n = (a^n,0) := by
  induction n with
  | zero => simp [pairPow]
  | succ n hn => simp [pairPow,pairMul,hn,pow_succ]

/-- Positive monomials use core big-natural power directly. -/
def fastParts {r : ℕ} (xs : Fin r → ℕ) : Expr r → ℕ × ℕ
  | .int c => if 0 ≤ c then (c.natAbs,0) else (0,c.natAbs)
  | .var i => (xs i,0)
  | .add a b => ((fastParts xs a).1+(fastParts xs b).1,
      (fastParts xs a).2+(fastParts xs b).2)
  | .mul a b => pairMul (fastParts xs a) (fastParts xs b)
  | .pow a n =>
      let z := fastParts xs a
      if z.2 = 0 then (z.1^n,0) else pairPow z n

theorem fastParts_eq {r : ℕ} (xs : Fin r → ℕ) (e : Expr r) :
    fastParts xs e = parts xs e := by
  induction e with
  | int c => rfl
  | var i => rfl
  | add a b ha hb => simp [fastParts,parts,ha,hb]
  | mul a b ha hb => simp [fastParts,parts,ha,hb]
  | pow a n ha =>
    simp only [fastParts,parts,ha]
    split_ifs with hz
    · conv_rhs => rw [show parts xs a = ((parts xs a).1,0) by ext <;> simp [hz]]
      exact (pairPow_zero_right _ n).symm
    · rfl

def packedParts {r : ℕ} (L b : ℕ) (e : Expr r) : ℕ × ℕ :=
  fastParts (fun i => b^((L+1)^i.val)) e

theorem packedParts_eq {r : ℕ} (L b : ℕ) (e : Expr r) :
    ((natParts L e).1.eval b,(natParts L e).2.eval b) = packedParts L b e := by
  have h := parts_map (Polynomial.evalRingHom b)
    (fun i : Fin r => Polynomial.X ^ ((L+1)^i.val)) e
  simpa [natParts,packedParts,fastParts_eq] using h

/-- The executable check proves a full symbolic polynomial identity modulo
p. Both positive and negative coefficient arrays are checked, including the
zero tail; no value of the sequence or of n is sampled. -/
theorem packed_mod_zero {r : ℕ} (L b p fuel : ℕ) (e : Expr r)
    (hb : 0 < b) (hB : mass e < b)
    (hc : digitsCheck b p fuel (packedParts L b e).1 (packedParts L b e).2 = true) :
    (pack r L (denote e)).map (Int.castRingHom (ZMod p)) = 0 := by
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_map,Polynomial.coeff_zero,← packed_parts_diff,
    Polynomial.coeff_sub,Polynomial.coeff_map,Polynomial.coeff_map]
  have h := digitsCheck_spec hc k
  rw [← packedParts_eq] at h
  have hp := JonesRec.Ore.PackedNat.coeff_eq_digit (natParts L e).1 b hb
    (fun j => (natParts_bound L e j).1.trans_lt hB) k
  have hn := JonesRec.Ore.PackedNat.coeff_eq_digit (natParts L e).2 b hb
    (fun j => (natParts_bound L e j).2.trans_lt hB) k
  rw [← hp,← hn] at h
  have he := (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h
  simpa [map_sub,sub_eq_zero] using he

theorem zero_of_packed_modular {r : ℕ} (e : Expr r) (L b : ℕ)
    (hL : 0 < L) (hd : ∀ i, degree e i < L) (hb : 0 < b) (hB : mass e < b)
    (ms : List ℕ) (co : ms.Pairwise Nat.Coprime) (hM : mass e < ms.prod)
    (fuel : ℕ) (hc : ∀ m ∈ ms,
      digitsCheck b m fuel (packedParts L b e).1 (packedParts L b e).2 = true) :
    ∀ {R : Type*} [CommRing R] (xs : Fin r → R), eval xs e = 0 := by
  have hp : pack r L (denote e) = 0 := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    apply int_eq_zero_of_moduli co (packed_coeff_bound L e k) hM
    intro m hm
    have h := congrArg (fun P : Polynomial (ZMod m) => P.coeff k)
      (packed_mod_zero L b m fuel e hb hB (hc m hm))
    simpa only [Polynomial.coeff_map,Polynomial.coeff_zero,Int.coe_castRingHom] using h
  have he := eq_zero_of_pack (denote e) L hL
    (fun s hs i => (MvPolynomial.le_degreeOf_of_mem_support i hs).trans
      (degree_bound e i) |>.trans_lt (hd i)) hp
  intro R _ xs
  rw [← eval_denote,he]
  simp

def check {r : ℕ} (e : Expr r) (L b : ℕ) (ms : List ℕ) (fuel : ℕ) : Bool :=
  decide (0 < L) && (List.finRange r).all (fun i => decide (degree e i < L)) &&
    decide (0 < b) && decide (mass e < b) && decide (mass e < ms.prod) &&
    decide (ms.Pairwise Nat.Coprime) &&
    (let z := packedParts L b e
     ms.all (fun m => digitsCheck b m fuel z.1 z.2))

theorem check_sound {r : ℕ} (e : Expr r) (L b : ℕ) (ms : List ℕ) (fuel : ℕ)
    (hc : check e L b ms fuel = true) :
    ∀ {R : Type*} [CommRing R] (xs : Fin r → R), eval xs e = 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hL,hd⟩,hb⟩,hB⟩,hM⟩,co⟩,hm⟩ := hc
  intro R _ xs
  exact zero_of_packed_modular e L b hL (fun i => hd i (List.mem_finRange i))
    hb hB ms co hM fuel hm xs

end JonesRec.Recon.PolynomialCircuit
