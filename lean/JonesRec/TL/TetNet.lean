import JonesRec.TL.Trees
import JonesRec.TL.Theta

/-!
# The tetrahedral net, padded presentation: definitions and infrastructure (plan §2, §3)

The tetrahedral net `tetNet` of `Trees.lean` is re-presented with **padded positional vertices**: each vertex
has its own source object `C` as a free variable and target `C + 2 * m`, the padding strands past the input box
being implicit.

* `cupsG C q m`, `capsG C q m`: `m` nested cups (caps) at position `q` on `C` strands, the innermost last;
* `PV C p m a b c = ff (C + 2m) a b ∘ cupsG C p m ∘ f C c`, and its mirror `PVs`;
* `HX = S ∘ R ∘ X : e → b ⊗ c`, with `S` in the left-shifted category `T.shiftL b hδ`, joined to `R` by the one
  cast `eqH`; `tetC = tr_e (Y ∘ HX)`; `lam i j = Δ i / Δ (i + j)` up to sign (`[i+1]/[i+j+1]`).

Infrastructure: the `eqH` moves past cups and caps (`cap_eqH`, `eqH_cup`, …), `HX_congr`; the padded copies of the
vertex lemmas (`PV_succ`, `cap_PV`, `ff_PV`, `fA_PV`, `PV_fin`, `PV_zero` and mirrors); the positional interchange
lemmas (`capR_cupsG`, `cupsG_cupR`, `cupsG_cupL`, `capL_cupsG`, `fsh_PV`, `cupsG_add`), `shiftL_capsG`, `wrn_PV`.
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

open JW

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### Definitions (§2) -/

/-- `m` nested cups at position `q` on `C` strands; the innermost, `cup (C + 2 m) (q + m)`, is inserted last. -/
noncomputable def cupsG (C q : ℕ) : (m : ℕ) → T.Hom C (C + 2 * m)
  | 0 => T.id C
  | m + 1 => T.comp (T.cup (C + 2 * m) (q + m)) (cupsG C q m)

/-- `m` nested caps at position `q`, the innermost removed first. -/
noncomputable def capsG (C q : ℕ) : (m : ℕ) → T.Hom (C + 2 * m) C
  | 0 => T.id C
  | m + 1 => T.comp (capsG C q m) (T.cap (C + 2 * m) (q + m))

/-- The padded vertex: out-legs `a` (first `a` strands), `b` (next `b`), in-leg `c` (first `c` of `C`); strands
past `c` are padding. -/
noncomputable def PV (C p m a b c : ℕ) : T.Hom C (C + 2 * m) :=
  T.comp (T.ff (C + 2 * m) a b) (T.comp (T.cupsG C p m) (T.f C c))

/-- The padded dual vertex. -/
noncomputable def PVs (C p m a b c : ℕ) : T.Hom (C + 2 * m) C :=
  T.comp (T.f C c) (T.comp (T.capsG C p m) (T.ff (C + 2 * m) a b))

@[simp] theorem cupsG_zero (C q : ℕ) : T.cupsG C q 0 = T.id C := rfl
@[simp] theorem capsG_zero (C q : ℕ) : T.capsG C q 0 = T.id C := rfl

theorem cupsG_succ (C q m : ℕ) :
    T.cupsG C q (m + 1) = T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m) := rfl

theorem capsG_succ (C q m : ℕ) :
    T.capsG C q (m + 1) = T.comp (T.capsG C q m) (T.cap (C + 2 * m) (q + m)) := rfl

theorem cupsN_eq_cupsG (n p m : ℕ) : T.cupsN n p m = T.cupsG (n + p) p m := by
  induction m with
  | zero => rfl
  | succ m ih => show T.comp _ (T.cupsN n p m) = T.comp _ (T.cupsG (n + p) p m); rw [ih]

theorem capsN_eq_capsG (n p m : ℕ) : T.capsN n p m = T.capsG (n + p) p m := by
  induction m with
  | zero => rfl
  | succ m ih => show T.comp (T.capsN n p m) _ = T.comp (T.capsG (n + p) p m) _; rw [ih]

theorem V_eq_PV (m n p : ℕ) : T.V m n p = T.PV (n + p) p m (p + m) (n + m) (n + p) := by
  unfold V PV; rw [cupsN_eq_cupsG]

theorem Vs_eq_PVs (m n p : ℕ) : T.Vs m n p = T.PVs (n + p) p m (p + m) (n + m) (n + p) := by
  unfold Vs PVs; rw [capsN_eq_capsG]

/-- `H ∘ X : e → b ⊗ c`; `S` lives in the left-shifted category `T.shiftL b hδ`. -/
noncomputable def HX (hδ : T.δ ≠ 0) (e p1 m1 a d p2 m2 b f p3 m3 c : ℕ) (h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3)) :
    T.Hom e (b + c) :=
  T.comp ((T.shiftL b hδ).PVs c p3 m3 f d c)
    (T.comp (T.eqH h) (T.comp (T.PV (e + 2 * m1) p2 m2 b f a) (T.PV e p1 m1 a d e)))

/-- `[i+1]/[i+j+1]` in loop values. -/
noncomputable def lam (δ : K) (i j : ℕ) : K := (-1) ^ j * Δ δ i / Δ δ (i + j)

/-- The network in colours, to be identified with `Trees.tetNet`. -/
noncomputable def tetC (hδ : T.δ ≠ 0) (e p1 m1 a d p2 m2 b f p3 m3 c p4 m4 : ℕ)
    (h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3)) (hbc : b + c = e + 2 * m4) : K :=
  T.tr e (T.comp (T.PVs e p4 m4 b c e) (T.comp (T.eqH hbc) (T.HX hδ e p1 m1 a d p2 m2 b f p3 m3 c h)))

/-- Equal numeric arguments give equal `HX` (the proof argument is irrelevant). -/
theorem HX_congr (hδ : T.δ ≠ 0) (e b c : ℕ) {p1 m1 a d p2 m2 f p3 m3 p1' m1' a' d' p2' m2' f' p3' m3' : ℕ}
    (h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3)) (h' : e + 2 * m1' + 2 * m2' = b + (c + 2 * m3'))
    (e1 : p1 = p1') (e2 : m1 = m1') (e3 : a = a') (e4 : d = d') (e5 : p2 = p2') (e6 : m2 = m2') (e7 : f = f')
    (e8 : p3 = p3') (e9 : m3 = m3') :
    T.HX hδ e p1 m1 a d p2 m2 b f p3 m3 c h = T.HX hδ e p1' m1' a' d' p2' m2' b f' p3' m3' c h' := by
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9; rfl

/-! ### `eqH` past cups and caps -/

theorem cap_eqH {n n' : ℕ} (h : n + 2 = n' + 2) (i : ℕ) :
    T.comp (T.cap n' i) (T.eqH h) = T.comp (T.eqH (by omega : n = n')) (T.cap n i) := by
  obtain rfl : n = n' := by omega
  show T.comp _ (T.id _) = T.comp (T.id _) _; rw [T.comp_id, T.id_comp]

theorem eqH_cap {n n' : ℕ} (h : n = n') (i : ℕ) :
    T.comp (T.eqH h) (T.cap n i) = T.comp (T.cap n' i) (T.eqH (by omega : n + 2 = n' + 2)) := by
  subst h
  show T.comp (T.id _) _ = T.comp _ (T.id _); rw [T.comp_id, T.id_comp]

theorem eqH_cup {n n' : ℕ} (h : n + 2 = n' + 2) (i : ℕ) :
    T.comp (T.eqH h) (T.cup n i) = T.comp (T.cup n' i) (T.eqH (by omega : n = n')) := by
  obtain rfl : n = n' := by omega
  show T.comp (T.id _) _ = T.comp _ (T.id _); rw [T.comp_id, T.id_comp]

theorem cup_eqH {n n' : ℕ} (h : n = n') (i : ℕ) :
    T.comp (T.cup n' i) (T.eqH h) = T.comp (T.eqH (by omega : n + 2 = n' + 2)) (T.cup n i) := by
  subst h
  show T.comp _ (T.id _) = T.comp (T.id _) _; rw [T.comp_id, T.id_comp]

theorem eqH_eq_id {n : ℕ} (h : n = n) : T.eqH h = T.id n := rfl

theorem wr_eqH {n n' : ℕ} (h : n = n') : T.wr (T.eqH h) = T.eqH (by omega : n + 1 = n' + 1) := by
  subst h; exact T.wr_id _

theorem eqH_ff {N N' : ℕ} (h : N = N') (a b : ℕ) :
    T.comp (T.eqH h) (T.ff N a b) = T.comp (T.ff N' a b) (T.eqH h) := by
  subst h; show T.comp (T.id N) _ = T.comp _ (T.id N); rw [T.id_comp, T.comp_id]

/-! ### Padded copies of the vertex lemmas (§3.1) -/

/-- `ff ∘ PV = PV`. -/
theorem ff_PV (C p m a b c : ℕ) (hab : a + b ≤ C + 2 * m) (hΔ : ∀ k, k < C + 2 * m → Δ T.δ k ≠ 0) :
    T.comp (T.ff (C + 2 * m) a b) (T.PV C p m a b c) = T.PV C p m a b c :=
  T.ff_comp_ff (C + 2 * m) a b hab (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)) _

/-- A smaller box on the first strands is absorbed by the `a` box of the vertex. -/
theorem fA_PV (C p m a b c a' : ℕ) (ha' : a' ≤ a) (hab : a + b ≤ C + 2 * m)
    (hΔ : ∀ k, k < C + 2 * m → Δ T.δ k ≠ 0) :
    T.comp (T.f (C + 2 * m) a') (T.PV C p m a b c) = T.PV C p m a b c := by
  unfold PV
  rw [← T.comp_assoc, ← T.mul_def, ff, ← mul_assoc,
    (JW.absorb (T.tl (C + 2 * m)) (m := a') (n := a) ha' (by show a ≤ C + 2 * m; omega)
      (fun k hk => hΔ k (by omega))).2]

/-- A smaller box on the first input strands is absorbed by the input box of the vertex. -/
theorem PV_fin (C p m a b c c' : ℕ) (hc' : c' ≤ c) (hC : c ≤ C) (hΔ : ∀ k, k < c → Δ T.δ k ≠ 0) :
    T.comp (T.PV C p m a b c) (T.f C c') = T.PV C p m a b c := by
  unfold PV
  rw [T.comp_assoc, T.comp_assoc, ← T.mul_def (T.f C c),
    (JW.absorb (T.tl C) (m := c') (n := c) hc' (by show c ≤ C; omega) hΔ).1]

/-- `PV` at level `0` is the input box (absorption). -/
theorem PV_zero (C p a b c : ℕ) (h : a + b = c) (hC : c ≤ C) (hΔ : ∀ k, k < c → Δ T.δ k ≠ 0) :
    T.PV C p 0 a b c = T.f C c := by
  show T.comp (T.ff C a b) (T.comp (T.id C) (T.f C c)) = _
  rw [T.id_comp, ← T.mul_def, ff, mul_assoc, (T.f_mul_fsh C a b c (by omega) hC hΔ).2,
    (JW.absorb (T.tl C) (m := a) (n := c) (by omega) (by show c ≤ C; omega) hΔ).2]

/-- `PV (m + 1) = F ∘ cup₀ ∘ PV m` (`V_succ` padded). -/
theorem PV_succ (C p m n c : ℕ) (hc : c = n + p) (hC : c ≤ C) (hΔ : ∀ k, k < C + 2 * m + 3 → Δ T.δ k ≠ 0) :
    T.PV C p (m + 1) (p + m + 1) (n + m + 1) c =
      T.comp (T.ff (C + 2 * m + 2) (p + m + 1) (n + m + 1))
        (T.comp (T.cup (C + 2 * m) (p + m)) (T.PV C p m (p + m) (n + m) c)) := by
  show T.comp (T.ff (C + 2 * m + 2) (p + m + 1) (n + m + 1))
      (T.comp (T.comp (T.cup (C + 2 * m) (p + m)) (T.cupsG C p m)) (T.f C c)) =
    T.comp (T.ff (C + 2 * m + 2) (p + m + 1) (n + m + 1)) (T.comp (T.cup (C + 2 * m) (p + m))
      (T.comp (T.ff (C + 2 * m) (p + m) (n + m)) (T.comp (T.cupsG C p m) (T.f C c))))
  rw [T.comp_assoc (T.cup _ _) (T.cupsG C p m), ← T.comp_assoc (T.cup _ _) (T.ff _ _ _),
    T.cup_ff _ _ _ (by omega), T.comp_assoc (T.f _ _ * T.fsh _ _ _) (T.cup _ _),
    ← T.comp_assoc (T.ff _ _ _) (T.f _ _ * T.fsh _ _ _), ← T.mul_def,
    T.ff_mul_G (C + 2 * m) (p + m) (n + m) (by omega) (fun k hk => hΔ k (by omega))
      (fun k hk => hΔ k (by omega))]

/-- The innermost cap–cup of level `0` meets two strands of the input box (`n ≥ 1`). -/
theorem e_PV_zero (C p n c : ℕ) (hc : c = n + p) (hC : c ≤ C) (hn : 1 ≤ n) (hΔ : ∀ k, k < c → Δ T.δ k ≠ 0) :
    T.comp (T.e C p) (T.PV C p 0 p n c) = 0 := by
  rw [T.PV_zero C p p n c (by omega) hC hΔ]
  match p, hc with
  | 0, _ => rw [T.e_zero]; exact T.zero_comp _
  | p + 1, hc =>
    have h := JW.e_mul_f (T.tl C) c (by show c ≤ C; omega) hΔ (i := p + 1) (by omega) (by omega)
    rw [tl_e] at h
    exact h

/-- **The padded cap recursion** (`cap_V` padded): `cap₀ ∘ PV (m + 1) = kappa (m + 1) • PV m`. -/
theorem cap_PV (C p m n c : ℕ) (hc : c = n + p) (hC : c ≤ C) (hΔ : ∀ k, k < C + 2 * m + 3 → Δ T.δ k ≠ 0) :
    T.comp (T.cap (C + 2 * m) (p + m)) (T.PV C p (m + 1) (p + m + 1) (n + m + 1) c) =
      kappa T.δ n p (m + 1) • T.PV C p m (p + m) (n + m) c := by
  induction m with
  | zero =>
    have hΔa : JW.Good (T.tl (C + 2 * 0)) (p + 0 + 1) := fun k hk => hΔ k (by omega)
    have hΔb : JW.Good (T.tl (C + 2 * 0)) (n + 0 + 1) := fun k hk => hΔ k (by omega)
    have hff := T.ff_PV C p 0 (p + 0) (n + 0) c (by omega) (fun k hk => hΔ k (by omega))
    rw [T.PV_succ C p 0 n c hc hC hΔ, ← T.comp_assoc (T.ff _ _ _), ← T.comp_assoc, ← T.sand_apply,
      T.sand_F (C + 2 * 0) (p + 0) (n + 0) (by omega) hΔa hΔb,
      T.comp_add_left, T.comp_smul_left, T.comp_smul_left, hff,
      T.mul_def, T.mul_def, T.comp_assoc, T.comp_assoc, hff]
    have h0 : (rho T.δ (p + 0) * rho T.δ (n + 0)) • T.comp (T.ff (C + 2 * 0) (p + 0) (n + 0))
        (T.comp (T.e (C + 2 * 0) (p + 0)) (T.PV C p 0 (p + 0) (n + 0) c)) = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [rho]
      · rw [show T.comp (T.e (C + 2 * 0) (p + 0)) (T.PV C p 0 (p + 0) (n + 0) c) = 0 from
          T.e_PV_zero C p n c hc hC hn (fun k hk => hΔ k (by omega)), T.comp_zero, smul_zero]
    rw [h0, add_zero]
    show _ = (T.δ - rho T.δ (p + 0) - rho T.δ (n + 0) + rho T.δ (p + 0) * rho T.δ (n + 0) * 0) • _
    congr 1; ring
  | succ m ih =>
    have hΔa : JW.Good (T.tl (C + 2 * (m + 1))) (p + (m + 1) + 1) := fun k hk => hΔ k (by omega)
    have hΔb : JW.Good (T.tl (C + 2 * (m + 1))) (n + (m + 1) + 1) := fun k hk => hΔ k (by omega)
    have hff := T.ff_PV C p (m + 1) (p + (m + 1)) (n + (m + 1)) c (by omega) (fun k hk => hΔ k (by omega))
    have hV : T.comp (T.ff (C + 2 * (m + 1)) (p + (m + 1)) (n + (m + 1)))
        (T.comp (T.cup (C + 2 * m) (p + m)) (T.PV C p m (p + m) (n + m) c)) =
          T.PV C p (m + 1) (p + (m + 1)) (n + (m + 1)) c :=
      (T.PV_succ C p m n c hc hC (fun k hk => hΔ k (by omega))).symm
    have ih' : T.comp (T.cap (C + 2 * m) (p + m)) (T.PV C p (m + 1) (p + (m + 1)) (n + (m + 1)) c) =
        kappa T.δ n p (m + 1) • T.PV C p m (p + m) (n + m) c := ih (fun k hk => hΔ k (by omega))
    rw [T.PV_succ C p (m + 1) n c hc hC hΔ, ← T.comp_assoc (T.ff _ _ _), ← T.comp_assoc, ← T.sand_apply,
      T.sand_F (C + 2 * (m + 1)) (p + (m + 1)) (n + (m + 1)) (by omega) hΔa hΔb,
      T.comp_add_left, T.comp_smul_left, T.comp_smul_left, hff,
      T.mul_def, T.mul_def, T.comp_assoc, T.comp_assoc, hff]
    rw [show T.e (C + 2 * (m + 1)) (p + (m + 1)) =
        T.comp (T.cup (C + 2 * m) (p + m)) (T.cap (C + 2 * m) (p + m)) from
        T.e_eq (C + 2 * m) (p + m) (by omega),
      T.comp_assoc, ih', T.comp_smul_right, T.comp_smul_right, hV, smul_smul]
    show _ = (T.δ - rho T.δ (p + (m + 1)) - rho T.δ (n + (m + 1)) +
      rho T.δ (p + (m + 1)) * rho T.δ (n + (m + 1)) * kappa T.δ n p (m + 1)) • _
    rw [add_smul]

/-! ### The mirrors (`PVs`) -/

/-- `PVs ∘ ff = PVs`. -/
theorem ff_PVs (C p m a b c : ℕ) (hab : a + b ≤ C + 2 * m) (hΔ : ∀ k, k < C + 2 * m → Δ T.δ k ≠ 0) :
    T.comp (T.PVs C p m a b c) (T.ff (C + 2 * m) a b) = T.PVs C p m a b c := by
  unfold PVs
  rw [T.comp_assoc, T.comp_assoc, ← T.mul_def (T.ff _ a b),
    T.ff_idem (C + 2 * m) a b hab (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega))]

/-- A smaller box on the first strands is absorbed by the `a` box of the dual vertex. -/
theorem PVs_fA (C p m a b c a' : ℕ) (ha' : a' ≤ a) (hab : a + b ≤ C + 2 * m)
    (hΔ : ∀ k, k < C + 2 * m → Δ T.δ k ≠ 0) :
    T.comp (T.PVs C p m a b c) (T.f (C + 2 * m) a') = T.PVs C p m a b c := by
  unfold PVs
  rw [T.comp_assoc, T.comp_assoc, ← T.mul_def (T.ff _ a b), ff, mul_assoc,
    ← T.f_comm_fsh (C + 2 * m) a' a b (by omega) hab, ← mul_assoc,
    (JW.absorb (T.tl (C + 2 * m)) (m := a') (n := a) ha' (by show a ≤ C + 2 * m; omega)
      (fun k hk => hΔ k (by omega))).1]

/-- A smaller box on the first output strands is absorbed by the output box of the dual vertex. -/
theorem PVs_f (C p m a b c c' : ℕ) (hc' : c' ≤ c) (hC : c ≤ C) (hΔ : ∀ k, k < c → Δ T.δ k ≠ 0) :
    T.comp (T.f C c') (T.PVs C p m a b c) = T.PVs C p m a b c := by
  unfold PVs
  rw [← T.comp_assoc, ← T.mul_def (T.f C c'),
    (JW.absorb (T.tl C) (m := c') (n := c) hc' (by show c ≤ C; omega) hΔ).2]

/-- `PVs` at level `0` is the output box. -/
theorem PVs_zero (C p a b c : ℕ) (h : a + b = c) (hC : c ≤ C) (hΔ : ∀ k, k < c → Δ T.δ k ≠ 0) :
    T.PVs C p 0 a b c = T.f C c := by
  show T.comp (T.f C c) (T.comp (T.id C) (T.ff C a b)) = _
  rw [T.id_comp, ← T.mul_def, ff, ← mul_assoc,
    (JW.absorb (T.tl C) (m := a) (n := c) (by omega) (by show c ≤ C; omega) hΔ).1,
    (T.f_mul_fsh C a b c (by omega) hC hΔ).1]

/-- `PVs (m + 1) = PVs m ∘ cap₀ ∘ F` (`Vs_succ` padded). -/
theorem PVs_succ (C p m n c : ℕ) (hc : c = n + p) (hC : c ≤ C) (hΔ : ∀ k, k < C + 2 * m + 3 → Δ T.δ k ≠ 0) :
    T.PVs C p (m + 1) (p + m + 1) (n + m + 1) c =
      T.comp (T.PVs C p m (p + m) (n + m) c)
        (T.comp (T.cap (C + 2 * m) (p + m)) (T.ff (C + 2 * m + 2) (p + m + 1) (n + m + 1))) := by
  show T.comp (T.f C c) (T.comp (T.comp (T.capsG C p m) (T.cap (C + 2 * m) (p + m)))
      (T.ff (C + 2 * m + 2) (p + m + 1) (n + m + 1))) =
    T.comp (T.comp (T.f C c) (T.comp (T.capsG C p m) (T.ff (C + 2 * m) (p + m) (n + m))))
      (T.comp (T.cap (C + 2 * m) (p + m)) (T.ff (C + 2 * m + 2) (p + m + 1) (n + m + 1)))
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.ff (C + 2 * m) _ _) (T.cap _ _), T.ff_cap _ _ _ (by omega), T.comp_assoc,
    show T.comp (T.f (C + 2 * m + 2) (p + m) * T.fsh (C + 2 * m + 2) (p + m + 2) (n + m))
      (T.ff (C + 2 * m + 2) (p + m + 1) (n + m + 1)) = _ from
      T.G_mul_ff (C + 2 * m) (p + m) (n + m) (by omega) (fun k hk => hΔ k (by omega))
        (fun k hk => hΔ k (by omega))]

/-- The innermost cap–cup of level `0` meets two strands of the output box (`n ≥ 1`). -/
theorem PVs_e_zero (C p n c : ℕ) (hc : c = n + p) (hC : c ≤ C) (hn : 1 ≤ n) (hΔ : ∀ k, k < c → Δ T.δ k ≠ 0) :
    T.comp (T.PVs C p 0 p n c) (T.e C p) = 0 := by
  rw [T.PVs_zero C p p n c (by omega) hC hΔ]
  match p, hc with
  | 0, _ => rw [T.e_zero]; exact T.comp_zero _
  | p + 1, hc =>
    have h := JW.f_mul_e (T.tl C) c (by show c ≤ C; omega) hΔ (i := p + 1) (by omega) (by omega)
    rw [tl_e] at h
    exact h

/-- **The padded cup recursion** (mirror of `cap_PV`): `PVs (m + 1) ∘ cup₀ = kappa (m + 1) • PVs m`. -/
theorem PVs_cup (C p m n c : ℕ) (hc : c = n + p) (hC : c ≤ C) (hΔ : ∀ k, k < C + 2 * m + 3 → Δ T.δ k ≠ 0) :
    T.comp (T.PVs C p (m + 1) (p + m + 1) (n + m + 1) c) (T.cup (C + 2 * m) (p + m)) =
      kappa T.δ n p (m + 1) • T.PVs C p m (p + m) (n + m) c := by
  induction m with
  | zero =>
    have hΔa : JW.Good (T.tl (C + 2 * 0)) (p + 0 + 1) := fun k hk => hΔ k (by omega)
    have hΔb : JW.Good (T.tl (C + 2 * 0)) (n + 0 + 1) := fun k hk => hΔ k (by omega)
    have hff := T.ff_PVs C p 0 (p + 0) (n + 0) c (by omega) (fun k hk => hΔ k (by omega))
    rw [T.PVs_succ C p 0 n c hc hC hΔ, T.comp_assoc, T.comp_assoc, ← T.sand_apply,
      T.sand_F (C + 2 * 0) (p + 0) (n + 0) (by omega) hΔa hΔb,
      T.comp_add_right, T.comp_smul_right, T.comp_smul_right, hff,
      T.mul_def, T.mul_def, ← T.comp_assoc, ← T.comp_assoc, hff]
    have h0 : (rho T.δ (p + 0) * rho T.δ (n + 0)) • T.comp (T.comp (T.PVs C p 0 (p + 0) (n + 0) c)
        (T.e (C + 2 * 0) (p + 0))) (T.ff (C + 2 * 0) (p + 0) (n + 0)) = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [rho]
      · rw [show T.comp (T.PVs C p 0 (p + 0) (n + 0) c) (T.e (C + 2 * 0) (p + 0)) = 0 from
          T.PVs_e_zero C p n c hc hC hn (fun k hk => hΔ k (by omega)), T.zero_comp, smul_zero]
    rw [h0, add_zero]
    show _ = (T.δ - rho T.δ (p + 0) - rho T.δ (n + 0) + rho T.δ (p + 0) * rho T.δ (n + 0) * 0) • _
    congr 1; ring
  | succ m ih =>
    have hΔa : JW.Good (T.tl (C + 2 * (m + 1))) (p + (m + 1) + 1) := fun k hk => hΔ k (by omega)
    have hΔb : JW.Good (T.tl (C + 2 * (m + 1))) (n + (m + 1) + 1) := fun k hk => hΔ k (by omega)
    have hff := T.ff_PVs C p (m + 1) (p + (m + 1)) (n + (m + 1)) c (by omega) (fun k hk => hΔ k (by omega))
    have hV : T.comp (T.PVs C p m (p + m) (n + m) c)
        (T.comp (T.cap (C + 2 * m) (p + m)) (T.ff (C + 2 * (m + 1)) (p + (m + 1)) (n + (m + 1)))) =
          T.PVs C p (m + 1) (p + (m + 1)) (n + (m + 1)) c :=
      (T.PVs_succ C p m n c hc hC (fun k hk => hΔ k (by omega))).symm
    have ih' : T.comp (T.PVs C p (m + 1) (p + (m + 1)) (n + (m + 1)) c) (T.cup (C + 2 * m) (p + m)) =
        kappa T.δ n p (m + 1) • T.PVs C p m (p + m) (n + m) c := ih (fun k hk => hΔ k (by omega))
    rw [T.PVs_succ C p (m + 1) n c hc hC hΔ, T.comp_assoc, T.comp_assoc, ← T.sand_apply,
      T.sand_F (C + 2 * (m + 1)) (p + (m + 1)) (n + (m + 1)) (by omega) hΔa hΔb,
      T.comp_add_right, T.comp_smul_right, T.comp_smul_right, hff,
      T.mul_def, T.mul_def, ← T.comp_assoc, ← T.comp_assoc, hff]
    rw [show T.e (C + 2 * (m + 1)) (p + (m + 1)) =
        T.comp (T.cup (C + 2 * m) (p + m)) (T.cap (C + 2 * m) (p + m)) from
        T.e_eq (C + 2 * m) (p + m) (by omega),
      ← T.comp_assoc, ih', T.comp_smul_left, T.comp_smul_left, T.comp_assoc, hV, smul_smul]
    show _ = (T.δ - rho T.δ (p + (m + 1)) - rho T.δ (n + (m + 1)) +
      rho T.δ (p + (m + 1)) * rho T.δ (n + (m + 1)) * kappa T.δ n p (m + 1)) • _
    rw [add_smul]

/-! ### Interchange as explicit positional lemmas (§3.2) -/

/-- A cap to the RIGHT of the nested cups passes them (its index drops by `2 m`). -/
theorem capR_cupsG (C q m i : ℕ) (hi : q ≤ i) (hiC : i ≤ C) :
    T.comp (T.cap (C + 2 * m) (i + 2 * m))
        (T.comp (T.eqH (by omega : C + 2 + 2 * m = C + 2 * m + 2)) (T.cupsG (C + 2) q m)) =
      T.comp (T.cupsG C q m) (T.cap C i) := by
  induction m with
  | zero =>
    show T.comp (T.cap C i) (T.comp (T.id (C + 2)) (T.id (C + 2))) = T.comp (T.id C) (T.cap C i)
    rw [T.comp_id, T.comp_id, T.id_comp]
  | succ m ih =>
    show T.comp (T.cap (C + 2 * m + 2) (i + 2 * m + 2))
        (T.comp (T.eqH (by omega : C + 2 + 2 * m + 2 = C + 2 * m + 2 + 2))
          (T.comp (T.cup (C + 2 + 2 * m) (q + m)) (T.cupsG (C + 2) q m))) =
      T.comp (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)) (T.cap C i)
    have hcc := T.cap_cup (C + 2 * m) (q + m) (i + m - q) (by omega)
    rw [show q + m + 2 + (i + m - q) = i + 2 * m + 2 by omega, show q + m + (i + m - q) = i + 2 * m by omega] at hcc
    rw [← T.comp_assoc (T.eqH _), T.eqH_cup, T.comp_assoc, ← T.comp_assoc (T.cap _ _), hcc, T.comp_assoc, ih,
      T.comp_assoc]

/-- A cup to the RIGHT of the nested cups passes them (its index rises by `2 m`). -/
theorem cupsG_cupR (C q m i : ℕ) (hi : q ≤ i) (hiC : i ≤ C) :
    T.comp (T.cupsG (C + 2) q m) (T.cup C i) =
      T.comp (T.eqH (by omega : C + 2 * m + 2 = C + 2 + 2 * m)) (T.comp (T.cup (C + 2 * m) (i + 2 * m)) (T.cupsG C q m)) := by
  induction m with
  | zero =>
    show T.comp (T.id (C + 2)) (T.cup C i) = T.comp (T.id (C + 2)) (T.comp (T.cup C i) (T.id C))
    rw [T.comp_id]
  | succ m ih =>
    show T.comp (T.comp (T.cup (C + 2 + 2 * m) (q + m)) (T.cupsG (C + 2) q m)) (T.cup C i) =
      T.comp (T.eqH (by omega : C + 2 * m + 2 + 2 = C + 2 + 2 * m + 2))
        (T.comp (T.cup (C + 2 * m + 2) (i + 2 * m + 2)) (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)))
    have hcc := T.cup_cup (C + 2 * m) (q + m) (i + m - q) (by omega)
    rw [show q + m + 2 + (i + m - q) = i + 2 * m + 2 by omega, show q + m + (i + m - q) = i + 2 * m by omega] at hcc
    rw [T.comp_assoc, ih, ← T.comp_assoc (T.cup _ _) (T.eqH _), T.cup_eqH, T.comp_assoc,
      ← T.comp_assoc (T.cup _ (i + 2 * m + 2)), hcc, T.comp_assoc]

/-- A cup to the LEFT of the nested cups passes them (its index is unchanged; theirs drops by 2). -/
theorem cupsG_cupL (C q m i : ℕ) (hi : i ≤ q) (hiC : q ≤ C) :
    T.comp (T.cupsG (C + 2) (q + 2) m) (T.cup C i) =
      T.comp (T.eqH (by omega : C + 2 * m + 2 = C + 2 + 2 * m)) (T.comp (T.cup (C + 2 * m) i) (T.cupsG C q m)) := by
  induction m with
  | zero =>
    show T.comp (T.id (C + 2)) (T.cup C i) = T.comp (T.id (C + 2)) (T.comp (T.cup C i) (T.id C))
    rw [T.comp_id]
  | succ m ih =>
    show T.comp (T.comp (T.cup (C + 2 + 2 * m) (q + 2 + m)) (T.cupsG (C + 2) (q + 2) m)) (T.cup C i) =
      T.comp (T.eqH (by omega : C + 2 * m + 2 + 2 = C + 2 + 2 * m + 2))
        (T.comp (T.cup (C + 2 * m + 2) i) (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)))
    have hcc := T.cup_cup (C + 2 * m) i (q + m - i) (by omega)
    rw [show i + 2 + (q + m - i) = q + 2 + m by omega, show i + (q + m - i) = q + m by omega] at hcc
    rw [T.comp_assoc, ih, ← T.comp_assoc (T.cup _ _) (T.eqH _), T.cup_eqH, T.comp_assoc,
      ← T.comp_assoc (T.cup _ (q + 2 + m)), hcc, T.comp_assoc]

/-- A cap to the LEFT of the nested cups passes them. -/
theorem capL_cupsG (C q m i : ℕ) (hi : i ≤ q) (hiC : q ≤ C) :
    T.comp (T.cap (C + 2 * m) i)
        (T.comp (T.eqH (by omega : C + 2 + 2 * m = C + 2 * m + 2)) (T.cupsG (C + 2) (q + 2) m)) =
      T.comp (T.cupsG C q m) (T.cap C i) := by
  induction m with
  | zero =>
    show T.comp (T.cap C i) (T.comp (T.id (C + 2)) (T.id (C + 2))) = T.comp (T.id C) (T.cap C i)
    rw [T.comp_id, T.comp_id, T.id_comp]
  | succ m ih =>
    show T.comp (T.cap (C + 2 * m + 2) i)
        (T.comp (T.eqH (by omega : C + 2 + 2 * m + 2 = C + 2 * m + 2 + 2))
          (T.comp (T.cup (C + 2 + 2 * m) (q + 2 + m)) (T.cupsG (C + 2) (q + 2) m))) =
      T.comp (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)) (T.cap C i)
    have hcc := T.cup_cap (C + 2 * m) i (q + m - i) (by omega)
    rw [show i + 2 + (q + m - i) = q + 2 + m by omega, show i + (q + m - i) = q + m by omega] at hcc
    rw [← T.comp_assoc (T.eqH _), T.eqH_cup, T.comp_assoc, ← T.comp_assoc (T.cap _ _), hcc, T.comp_assoc, ih,
      T.comp_assoc]

/-- Two block idempotents on disjoint blocks commute (as `f_comm_fsh`). -/
theorem fsh_comm_fsh (N k a k' b : ℕ) (h : k + a ≤ k') (hN : k' + b ≤ N) :
    T.fsh N k a * T.fsh N k' b = T.fsh N k' b * T.fsh N k a := by
  refine JW.f_rel (T.tlShift N k') (T.tlShift N k') rfl (fun x _ => T.fsh N k a * x = x * T.fsh N k a) ?_ ?_ ?_ b ?_
  · simp
  · intro x x' y y' hx hy
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  · intro c x x' y y' hx hy
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hx, hy]
  · intro j hj1 hj2
    have hc := JW.f_comm (T.tlShift N k) a (k' + j - k) (by omega) (by show k' + j - k < N - k; omega)
    rw [tlShift_e, show k + (k' + j - k) = k' + j by omega] at hc
    exact hc

/-- A block to the right of the nested cups passes them. -/
theorem fsh_cupsG (C p m k' j : ℕ) (hp : p ≤ k') (hj : k' + j ≤ C) :
    T.comp (T.fsh (C + 2 * m) (k' + 2 * m) j) (T.cupsG C p m) = T.comp (T.cupsG C p m) (T.fsh C k' j) := by
  induction m with
  | zero => show T.comp (T.fsh C k' j) (T.id C) = T.comp (T.id C) (T.fsh C k' j); rw [T.comp_id, T.id_comp]
  | succ m ih =>
    show T.comp (T.fsh (C + 2 * m + 2) (k' + 2 * m + 2) j) (T.comp (T.cup (C + 2 * m) (p + m)) (T.cupsG C p m)) =
      T.comp (T.comp (T.cup (C + 2 * m) (p + m)) (T.cupsG C p m)) (T.fsh C k' j)
    rw [← T.comp_assoc, T.fsh_cup (C + 2 * m) (p + m) (k' + 2 * m) j (by omega) (by omega), T.comp_assoc, ih,
      T.comp_assoc]

/-- A block to the right of a vertex passes it (the vertex's legs and input box all lie left of it). -/
theorem fsh_PV (C p m a b c k' j : ℕ) (hc : c ≤ k') (hp : p ≤ k') (hab : a + b ≤ k' + 2 * m) (hj : k' + j ≤ C) :
    T.comp (T.fsh (C + 2 * m) (k' + 2 * m) j) (T.PV C p m a b c) = T.comp (T.PV C p m a b c) (T.fsh C k' j) := by
  have hcomm : T.fsh (C + 2 * m) (k' + 2 * m) j * T.ff (C + 2 * m) a b =
      T.ff (C + 2 * m) a b * T.fsh (C + 2 * m) (k' + 2 * m) j := by
    rw [ff, ← mul_assoc, ← T.f_comm_fsh (C + 2 * m) a (k' + 2 * m) j (by omega) (by omega), mul_assoc,
      ← T.fsh_comm_fsh (C + 2 * m) a b (k' + 2 * m) j hab (by omega), mul_assoc]
  have hc' : T.f C c * T.fsh C k' j = T.fsh C k' j * T.f C c := T.f_comm_fsh C c k' j hc hj
  unfold PV
  rw [← T.comp_assoc, ← T.mul_def, hcomm, T.mul_def, T.comp_assoc, ← T.comp_assoc (T.fsh _ _ _) (T.cupsG _ _ _),
    T.fsh_cupsG C p m k' j hp hj, T.comp_assoc, ← T.mul_def (T.fsh C k' j), ← hc', T.mul_def]
  simp only [T.comp_assoc]

/-- Nested cups compose: `m'` cups at `q + m` after `m` cups at `q` are `m + m'` cups at `q`. -/
theorem cupsG_add (C q m m' : ℕ) :
    T.comp (T.cupsG (C + 2 * m) (q + m) m') (T.cupsG C q m) =
      T.comp (T.eqH (by omega : C + 2 * (m + m') = C + 2 * m + 2 * m')) (T.cupsG C q (m + m')) := by
  induction m' with
  | zero => show T.comp (T.id _) _ = T.comp (T.id _) _; rfl
  | succ m' ih =>
    show T.comp (T.comp (T.cup (C + 2 * m + 2 * m') (q + m + m')) (T.cupsG (C + 2 * m) (q + m) m'))
        (T.cupsG C q m) =
      T.comp (T.eqH (by omega : C + 2 * (m + m') + 2 = C + 2 * m + 2 * m' + 2))
        (T.comp (T.cup (C + 2 * (m + m')) (q + (m + m'))) (T.cupsG C q (m + m')))
    rw [T.comp_assoc, ih, ← T.comp_assoc, T.cup_eqH, T.comp_assoc, Nat.add_assoc q m m']

/-- Shifted nested caps are nested caps of `T` at offset `k`. -/
theorem shiftL_capsG (hδ : T.δ ≠ 0) (k C q m : ℕ) :
    (T.shiftL k hδ).capsG C q m =
      T.comp (T.capsG (k + C) (k + q) m) (T.eqH (by omega : k + (C + 2 * m) = k + C + 2 * m)) := by
  induction m with
  | zero => show T.id (k + C) = T.comp (T.id (k + C)) (T.id (k + C)); rw [T.comp_id]
  | succ m ih =>
    show T.comp ((T.shiftL k hδ).capsG C q m) (T.cap (k + (C + 2 * m)) (k + (q + m))) =
      T.comp (T.comp (T.capsG (k + C) (k + q) m) (T.cap (k + C + 2 * m) (k + q + m)))
        (T.eqH (by omega : k + (C + 2 * m) + 2 = k + C + 2 * m + 2))
    rw [ih, T.comp_assoc, T.eqH_cap, T.comp_assoc, Nat.add_assoc k q m]

/-- Adding a strand on the right of nested cups. -/
theorem wr_cupsG (C q m : ℕ) (hq : q ≤ C) :
    T.wr (T.cupsG C q m) = T.comp (T.eqH (by omega : C + 1 + 2 * m = C + 2 * m + 1)) (T.cupsG (C + 1) q m) := by
  induction m with
  | zero => show T.wr (T.id C) = T.comp (T.id (C + 1)) (T.id (C + 1)); rw [T.wr_id, T.comp_id]
  | succ m ih =>
    show T.wr (T.comp (T.cup (C + 2 * m) (q + m)) (T.cupsG C q m)) =
      T.comp (T.eqH (by omega : C + 1 + 2 * m + 2 = C + 2 * m + 1 + 2))
        (T.comp (T.cup (C + 1 + 2 * m) (q + m)) (T.cupsG (C + 1) q m))
    rw [T.wr_comp, T.wr_cup _ _ (by omega), ih, ← T.comp_assoc, T.cup_eqH, T.comp_assoc]

/-- Adding `j` strands on the right of nested cups. -/
theorem wrn_cupsG (C q m j : ℕ) (hq : q ≤ C) :
    T.wrn j (T.cupsG C q m) = T.comp (T.eqH (by omega : C + j + 2 * m = C + 2 * m + j)) (T.cupsG (C + j) q m) := by
  induction j with
  | zero => show T.cupsG C q m = T.comp (T.id _) (T.cupsG C q m); rw [T.id_comp]
  | succ j ih =>
    show T.wr (T.wrn j (T.cupsG C q m)) = _
    rw [ih, T.wr_comp, T.wr_eqH, T.wr_cupsG (C + j) q m (by omega), ← T.comp_assoc, T.eqH_comp_eqH]
    rfl

/-- Adding `j` strands on the right of a padded vertex pads it further. -/
theorem wrn_PV (C p m a b c j : ℕ) (hab : a + b ≤ C + 2 * m) (hc : c ≤ C) (hp : p ≤ C) :
    T.wrn j (T.PV C p m a b c) =
      T.comp (T.eqH (by omega : C + j + 2 * m = C + 2 * m + j)) (T.PV (C + j) p m a b c) := by
  unfold PV
  rw [T.wrn_comp, T.wrn_comp, T.wrn_ff _ _ _ _ hab, T.wrn_f _ _ _ hc, T.wrn_cupsG C p m j hp, T.comp_assoc (T.eqH _),
    ← T.comp_assoc (T.ff _ _ _) (T.eqH _), ← T.eqH_ff, T.comp_assoc]

/-! ### The `capsG` mirrors -/

/-- A cup to the RIGHT of the nested caps passes them (mirror of `capR_cupsG`). -/
theorem capsG_cupR (C q m i : ℕ) (hi : q ≤ i) (hiC : i ≤ C) :
    T.comp (T.comp (T.capsG (C + 2) q m) (T.eqH (by omega : C + 2 * m + 2 = C + 2 + 2 * m)))
        (T.cup (C + 2 * m) (i + 2 * m)) =
      T.comp (T.cup C i) (T.capsG C q m) := by
  induction m with
  | zero =>
    show T.comp (T.comp (T.id (C + 2)) (T.id (C + 2))) (T.cup C i) = T.comp (T.cup C i) (T.id C)
    rw [T.comp_id, T.comp_id, T.id_comp]
  | succ m ih =>
    show T.comp (T.comp (T.comp (T.capsG (C + 2) q m) (T.cap (C + 2 + 2 * m) (q + m)))
        (T.eqH (by omega : C + 2 * m + 2 + 2 = C + 2 + 2 * m + 2))) (T.cup (C + 2 * m + 2) (i + 2 * m + 2)) =
      T.comp (T.cup C i) (T.comp (T.capsG C q m) (T.cap (C + 2 * m) (q + m)))
    have hcc := T.cup_cap (C + 2 * m) (q + m) (i + m - q) (by omega)
    rw [show q + m + 2 + (i + m - q) = i + 2 * m + 2 by omega, show q + m + (i + m - q) = i + 2 * m by omega] at hcc
    rw [T.comp_assoc (T.capsG _ _ _), T.cap_eqH, T.comp_assoc, T.comp_assoc, hcc, ← T.comp_assoc (T.eqH _),
      ← T.comp_assoc, ← T.comp_assoc, ih, T.comp_assoc]

/-- A cap to the RIGHT of the nested caps passes them (mirror of `cupsG_cupR`). -/
theorem capR_capsG (C q m i : ℕ) (hi : q ≤ i) (hiC : i ≤ C) :
    T.comp (T.cap C i) (T.capsG (C + 2) q m) =
      T.comp (T.capsG C q m) (T.comp (T.cap (C + 2 * m) (i + 2 * m)) (T.eqH (by omega : C + 2 + 2 * m = C + 2 * m + 2))) := by
  induction m with
  | zero =>
    show T.comp (T.cap C i) (T.id (C + 2)) = T.comp (T.id C) (T.comp (T.cap C i) (T.id (C + 2)))
    rw [T.id_comp]
  | succ m ih =>
    show T.comp (T.cap C i) (T.comp (T.capsG (C + 2) q m) (T.cap (C + 2 + 2 * m) (q + m))) =
      T.comp (T.comp (T.capsG C q m) (T.cap (C + 2 * m) (q + m)))
        (T.comp (T.cap (C + 2 * m + 2) (i + 2 * m + 2)) (T.eqH (by omega : C + 2 + 2 * m + 2 = C + 2 * m + 2 + 2)))
    have hcc := T.cap_cap (C + 2 * m) (q + m) (i + m - q) (by omega)
    rw [show q + m + 2 + (i + m - q) = i + 2 * m + 2 by omega, show q + m + (i + m - q) = i + 2 * m by omega] at hcc
    rw [← T.comp_assoc, ih, T.comp_assoc, T.comp_assoc, T.eqH_cap, ← T.comp_assoc (T.cap _ _), ← hcc,
      T.comp_assoc, T.comp_assoc]

/-- A cap to the LEFT of the nested caps passes them (mirror of `cupsG_cupL`). -/
theorem capL_capsG (C q m i : ℕ) (hi : i ≤ q) (hiC : q ≤ C) :
    T.comp (T.cap C i) (T.capsG (C + 2) (q + 2) m) =
      T.comp (T.capsG C q m) (T.comp (T.cap (C + 2 * m) i) (T.eqH (by omega : C + 2 + 2 * m = C + 2 * m + 2))) := by
  induction m with
  | zero =>
    show T.comp (T.cap C i) (T.id (C + 2)) = T.comp (T.id C) (T.comp (T.cap C i) (T.id (C + 2)))
    rw [T.id_comp]
  | succ m ih =>
    show T.comp (T.cap C i) (T.comp (T.capsG (C + 2) (q + 2) m) (T.cap (C + 2 + 2 * m) (q + 2 + m))) =
      T.comp (T.comp (T.capsG C q m) (T.cap (C + 2 * m) (q + m)))
        (T.comp (T.cap (C + 2 * m + 2) i) (T.eqH (by omega : C + 2 + 2 * m + 2 = C + 2 * m + 2 + 2)))
    have hcc := T.cap_cap (C + 2 * m) i (q + m - i) (by omega)
    rw [show i + 2 + (q + m - i) = q + 2 + m by omega, show i + (q + m - i) = q + m by omega] at hcc
    rw [← T.comp_assoc, ih, T.comp_assoc, T.comp_assoc, T.eqH_cap, ← T.comp_assoc (T.cap _ _), hcc,
      T.comp_assoc, T.comp_assoc]

/-- A cup to the LEFT of the nested caps passes them (mirror of `capL_cupsG`). -/
theorem capsG_cupL (C q m i : ℕ) (hi : i ≤ q) (hiC : q ≤ C) :
    T.comp (T.comp (T.capsG (C + 2) (q + 2) m) (T.eqH (by omega : C + 2 * m + 2 = C + 2 + 2 * m)))
        (T.cup (C + 2 * m) i) =
      T.comp (T.cup C i) (T.capsG C q m) := by
  induction m with
  | zero =>
    show T.comp (T.comp (T.id (C + 2)) (T.id (C + 2))) (T.cup C i) = T.comp (T.cup C i) (T.id C)
    rw [T.comp_id, T.comp_id, T.id_comp]
  | succ m ih =>
    show T.comp (T.comp (T.comp (T.capsG (C + 2) (q + 2) m) (T.cap (C + 2 + 2 * m) (q + 2 + m)))
        (T.eqH (by omega : C + 2 * m + 2 + 2 = C + 2 + 2 * m + 2))) (T.cup (C + 2 * m + 2) i) =
      T.comp (T.cup C i) (T.comp (T.capsG C q m) (T.cap (C + 2 * m) (q + m)))
    have hcc := T.cap_cup (C + 2 * m) i (q + m - i) (by omega)
    rw [show i + 2 + (q + m - i) = q + 2 + m by omega, show i + (q + m - i) = q + m by omega] at hcc
    rw [T.comp_assoc (T.capsG _ _ _), T.cap_eqH, T.comp_assoc, T.comp_assoc, hcc, ← T.comp_assoc (T.eqH _),
      ← T.comp_assoc, ← T.comp_assoc, ih, T.comp_assoc]

/-- A block to the right of the nested caps passes them (mirror of `fsh_cupsG`). -/
theorem capsG_fsh (C p m k' j : ℕ) (hp : p ≤ k') (hj : k' + j ≤ C) :
    T.comp (T.capsG C p m) (T.fsh (C + 2 * m) (k' + 2 * m) j) = T.comp (T.fsh C k' j) (T.capsG C p m) := by
  induction m with
  | zero => show T.comp (T.id C) (T.fsh C k' j) = T.comp (T.fsh C k' j) (T.id C); rw [T.comp_id, T.id_comp]
  | succ m ih =>
    show T.comp (T.comp (T.capsG C p m) (T.cap (C + 2 * m) (p + m))) (T.fsh (C + 2 * m + 2) (k' + 2 * m + 2) j) =
      T.comp (T.fsh C k' j) (T.comp (T.capsG C p m) (T.cap (C + 2 * m) (p + m)))
    rw [T.comp_assoc, T.cap_fsh (C + 2 * m) (p + m) (k' + 2 * m) j (by omega) (by omega), ← T.comp_assoc, ih,
      T.comp_assoc]

/-- A block to the right of a dual vertex passes it (mirror of `fsh_PV`). -/
theorem PVs_fsh (C p m a b c k' j : ℕ) (hc : c ≤ k') (hp : p ≤ k') (hab : a + b ≤ k' + 2 * m) (hj : k' + j ≤ C) :
    T.comp (T.PVs C p m a b c) (T.fsh (C + 2 * m) (k' + 2 * m) j) = T.comp (T.fsh C k' j) (T.PVs C p m a b c) := by
  have hcomm : T.ff (C + 2 * m) a b * T.fsh (C + 2 * m) (k' + 2 * m) j =
      T.fsh (C + 2 * m) (k' + 2 * m) j * T.ff (C + 2 * m) a b := by
    rw [ff, mul_assoc, T.fsh_comm_fsh (C + 2 * m) a b (k' + 2 * m) j hab (by omega), ← mul_assoc,
      T.f_comm_fsh (C + 2 * m) a (k' + 2 * m) j (by omega) (by omega), mul_assoc]
  have hc' : T.f C c * T.fsh C k' j = T.fsh C k' j * T.f C c := T.f_comm_fsh C c k' j hc hj
  unfold PVs
  rw [T.comp_assoc, T.comp_assoc, ← T.mul_def (T.ff _ a b), hcomm, T.mul_def, ← T.comp_assoc (T.capsG _ _ _),
    T.capsG_fsh C p m k' j hp hj, ← T.comp_assoc, ← T.comp_assoc, ← T.mul_def (T.f C c), hc', T.mul_def]
  simp only [T.comp_assoc]

/-- Nested caps compose (mirror of `cupsG_add`). -/
theorem capsG_add (C q m m' : ℕ) :
    T.comp (T.capsG C q m) (T.capsG (C + 2 * m) (q + m) m') =
      T.comp (T.capsG C q (m + m')) (T.eqH (by omega : C + 2 * m + 2 * m' = C + 2 * (m + m'))) := by
  induction m' with
  | zero => show T.comp _ (T.id _) = T.comp _ (T.id _); rfl
  | succ m' ih =>
    show T.comp (T.capsG C q m) (T.comp (T.capsG (C + 2 * m) (q + m) m') (T.cap (C + 2 * m + 2 * m') (q + m + m'))) =
      T.comp (T.comp (T.capsG C q (m + m')) (T.cap (C + 2 * (m + m')) (q + (m + m'))))
        (T.eqH (by omega : C + 2 * m + 2 * m' + 2 = C + 2 * (m + m') + 2))
    rw [← T.comp_assoc, ih, T.comp_assoc, T.eqH_cap, T.comp_assoc, Nat.add_assoc q m m']

/-! ### `shiftL` bridges -/

/-- Shifted nested cups are nested cups of `T` at offset `k`. -/
theorem shiftL_cupsG (hδ : T.δ ≠ 0) (k C q m : ℕ) :
    (T.shiftL k hδ).cupsG C q m =
      T.comp (T.eqH (by omega : k + C + 2 * m = k + (C + 2 * m))) (T.cupsG (k + C) (k + q) m) := by
  induction m with
  | zero => show T.id (k + C) = T.comp (T.id (k + C)) (T.id (k + C)); rw [T.comp_id]
  | succ m ih =>
    show T.comp (T.cup (k + (C + 2 * m)) (k + (q + m))) ((T.shiftL k hδ).cupsG C q m) =
      T.comp (T.eqH (by omega : k + C + 2 * m + 2 = k + (C + 2 * m) + 2))
        (T.comp (T.cup (k + C + 2 * m) (k + q + m)) (T.cupsG (k + C) (k + q) m))
    rw [ih, ← T.comp_assoc, T.cup_eqH, T.comp_assoc, Nat.add_assoc k q m]

/-- The shifted padded vertex in terms of `T`. -/
theorem shiftL_PV (hδ : T.δ ≠ 0) (k C p m a b c : ℕ) (hc : c ≤ C) (hab : a + b ≤ C + 2 * m) :
    (T.shiftL k hδ).PV C p m a b c =
      T.comp (T.eqH (by omega : k + C + 2 * m = k + (C + 2 * m)))
        (T.comp (T.fsh (k + C + 2 * m) k a) (T.comp (T.fsh (k + C + 2 * m) (k + a) b)
          (T.comp (T.cupsG (k + C) (k + p) m) (T.fsh (k + C) k c)))) := by
  show T.comp (T.comp ((T.shiftL k hδ).f (C + 2 * m) a) ((T.shiftL k hδ).fsh (C + 2 * m) a b))
      (T.comp ((T.shiftL k hδ).cupsG C p m) ((T.shiftL k hδ).f C c)) = _
  rw [T.shiftL_f k hδ C c hc, T.shiftL_f k hδ (C + 2 * m) a (by omega), T.shiftL_fsh k hδ (C + 2 * m) a b hab,
    T.shiftL_cupsG, T.comp_assoc, T.comp_assoc (T.eqH _), ← T.comp_assoc (T.fsh _ (k + a) b) (T.eqH _),
    ← T.eqH_fsh, T.comp_assoc, ← T.comp_assoc (T.fsh _ k a) (T.eqH _), ← T.eqH_fsh, T.comp_assoc]

/-- The shifted padded dual vertex in terms of `T`. -/
theorem shiftL_PVs (hδ : T.δ ≠ 0) (k C p m a b c : ℕ) (hc : c ≤ C) (hab : a + b ≤ C + 2 * m) :
    (T.shiftL k hδ).PVs C p m a b c =
      T.comp (T.fsh (k + C) k c) (T.comp (T.capsG (k + C) (k + p) m)
        (T.comp (T.fsh (k + C + 2 * m) k a) (T.comp (T.fsh (k + C + 2 * m) (k + a) b)
          (T.eqH (by omega : k + (C + 2 * m) = k + C + 2 * m))))) := by
  show T.comp ((T.shiftL k hδ).f C c) (T.comp ((T.shiftL k hδ).capsG C p m)
      (T.comp ((T.shiftL k hδ).f (C + 2 * m) a) ((T.shiftL k hδ).fsh (C + 2 * m) a b))) = _
  rw [T.shiftL_f k hδ C c hc, T.shiftL_f k hδ (C + 2 * m) a (by omega), T.shiftL_fsh k hδ (C + 2 * m) a b hab,
    T.shiftL_capsG, T.comp_assoc, ← T.comp_assoc (T.eqH _) (T.fsh _ k a), T.eqH_fsh, T.comp_assoc,
    T.eqH_fsh]

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's three standard axioms (or fewer).
#print axioms JonesRec.TLC.TLCat.V_eq_PV
#print axioms JonesRec.TLC.TLCat.Vs_eq_PVs
#print axioms JonesRec.TLC.TLCat.HX_congr
#print axioms JonesRec.TLC.TLCat.PV_succ
#print axioms JonesRec.TLC.TLCat.cap_PV
#print axioms JonesRec.TLC.TLCat.PVs_succ
#print axioms JonesRec.TLC.TLCat.PVs_cup
#print axioms JonesRec.TLC.TLCat.PV_zero
#print axioms JonesRec.TLC.TLCat.PVs_zero
#print axioms JonesRec.TLC.TLCat.capR_cupsG
#print axioms JonesRec.TLC.TLCat.cupsG_cupR
#print axioms JonesRec.TLC.TLCat.cupsG_cupL
#print axioms JonesRec.TLC.TLCat.capL_cupsG
#print axioms JonesRec.TLC.TLCat.fsh_PV
#print axioms JonesRec.TLC.TLCat.PVs_fsh
#print axioms JonesRec.TLC.TLCat.cupsG_add
#print axioms JonesRec.TLC.TLCat.capsG_add
#print axioms JonesRec.TLC.TLCat.shiftL_capsG
#print axioms JonesRec.TLC.TLCat.shiftL_PVs
#print axioms JonesRec.TLC.TLCat.wrn_PV
