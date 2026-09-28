import JonesRec.TL.TetAssembly
import JonesRec.TL.TetEngineRec
import JonesRec.TL.Moves

/-!
# The tetrahedral net is the engine's tetrahedron (plan §4.4, §6)

* `tetNet_eq_tetC`: the net `Trees.tetNet` of an admissible sextuple, written in the colours of its four vertices,
  is the padded network `tetC` of `TetNet.lean`;
* `tetC_eq`: induction on `a + d + f` with the recursions `HX_Rf`, `HX_Ra`, `HX_Rd` (and their zero variants) and
  the base `HX_base`, matched against `engine_Rf_gen`, `engine_Ra_gen`, `engine_Rd_gen` and `engine_base`;
* **`tetNet_eq`**: `T.tetNet hδ a b e c d f = Engine.tet A a b e c d f` for every admissible sextuple, with `Δ`
  nonvanishing up to the largest level of the net;
* `hTet_of_tetNet_eq`: the `hTet` argument of `Moves.moves`.

All three recursions (`TetAssembly.HX_Rf`, `HX_Ra`, `HX_Rd` and their zero variants) assume `Δ k ≠ 0` only up to
the top level of the net, so `tetNet_eq` holds with `Δ` up to the largest level
`max (a + d) (b + f + d) (b + c) e` exactly as planned (which `Moves.moves` supplies at its labels).
-/

namespace JonesRec
namespace TLC

universe u

namespace TLCat

open JW

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### `tetC` is linear in `HX` (with the numeric arguments matched by `omega`) -/

/-- Two-term step: an `HX` recursion gives the same recursion of `tetC`. -/
theorem tetC_step2 (hδ : T.δ ≠ 0) {e b c p4 m4 : ℕ} {p1 m1 a d p2 m2 f p3 m3 : ℕ}
    {p1' m1' a' d' p2' m2' f' p3' m3' p1'' m1'' a'' d'' p2'' m2'' f'' p3'' m3'' : ℕ}
    {h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3)} {h' : e + 2 * m1' + 2 * m2' = b + (c + 2 * m3')}
    {h'' : e + 2 * m1'' + 2 * m2'' = b + (c + 2 * m3'')} {k1 k2 v1 v2 : K}
    (hH : T.HX hδ e p1 m1 a d p2 m2 b f p3 m3 c h =
      k1 • T.HX hδ e p1' m1' a' d' p2' m2' b f' p3' m3' c h' + k2 • T.HX hδ e p1'' m1'' a'' d'' p2'' m2'' b f'' p3'' m3'' c h'')
    (hbc : b + c = e + 2 * m4)
    (hv1 : T.tetC hδ e p1' m1' a' d' p2' m2' b f' p3' m3' c p4 m4 h' hbc = v1)
    (hv2 : T.tetC hδ e p1'' m1'' a'' d'' p2'' m2'' b f'' p3'' m3'' c p4 m4 h'' hbc = v2)
    {E Q1 N1 Aa D Q2 N2 B F Q3 N3 Cc : ℕ} {H : E + 2 * N1 + 2 * N2 = B + (Cc + 2 * N3)} {HBC : B + Cc = E + 2 * m4}
    (heq : E = e ∧ Q1 = p1 ∧ N1 = m1 ∧ Aa = a ∧ D = d ∧ Q2 = p2 ∧ N2 = m2 ∧ B = b ∧ F = f ∧ Q3 = p3 ∧ N3 = m3 ∧
      Cc = c) :
    T.tetC hδ E Q1 N1 Aa D Q2 N2 B F Q3 N3 Cc p4 m4 H HBC = k1 * v1 + k2 * v2 := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  subst hv1 hv2
  unfold tetC
  rw [hH, T.comp_add_right, T.comp_add_right, T.comp_smul_right, T.comp_smul_right, T.comp_smul_right,
    T.comp_smul_right, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- One-term step. -/
theorem tetC_step1 (hδ : T.δ ≠ 0) {e b c p4 m4 : ℕ} {p1 m1 a d p2 m2 f p3 m3 : ℕ}
    {p1' m1' a' d' p2' m2' f' p3' m3' : ℕ}
    {h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3)} {h' : e + 2 * m1' + 2 * m2' = b + (c + 2 * m3')} {k1 v1 : K}
    (hH : T.HX hδ e p1 m1 a d p2 m2 b f p3 m3 c h = k1 • T.HX hδ e p1' m1' a' d' p2' m2' b f' p3' m3' c h')
    (hbc : b + c = e + 2 * m4)
    (hv1 : T.tetC hδ e p1' m1' a' d' p2' m2' b f' p3' m3' c p4 m4 h' hbc = v1)
    {E Q1 N1 Aa D Q2 N2 B F Q3 N3 Cc : ℕ} {H : E + 2 * N1 + 2 * N2 = B + (Cc + 2 * N3)} {HBC : B + Cc = E + 2 * m4}
    (heq : E = e ∧ Q1 = p1 ∧ N1 = m1 ∧ Aa = a ∧ D = d ∧ Q2 = p2 ∧ N2 = m2 ∧ B = b ∧ F = f ∧ Q3 = p3 ∧ N3 = m3 ∧
      Cc = c) :
    T.tetC hδ E Q1 N1 Aa D Q2 N2 B F Q3 N3 Cc p4 m4 H HBC = k1 * v1 := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  subst hv1
  unfold tetC
  rw [hH, T.comp_smul_right, T.comp_smul_right, map_smul, smul_eq_mul]

/-- Zero step. -/
theorem tetC_step0 (hδ : T.δ ≠ 0) {e b c p4 m4 : ℕ} {p1 m1 a d p2 m2 f p3 m3 : ℕ}
    {h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3)}
    (hH : T.HX hδ e p1 m1 a d p2 m2 b f p3 m3 c h = 0)
    {E Q1 N1 Aa D Q2 N2 B F Q3 N3 Cc : ℕ} {H : E + 2 * N1 + 2 * N2 = B + (Cc + 2 * N3)} {HBC : B + Cc = E + 2 * m4}
    (heq : E = e ∧ Q1 = p1 ∧ N1 = m1 ∧ Aa = a ∧ D = d ∧ Q2 = p2 ∧ N2 = m2 ∧ B = b ∧ F = f ∧ Q3 = p3 ∧ N3 = m3 ∧
      Cc = c) :
    T.tetC hδ E Q1 N1 Aa D Q2 N2 B F Q3 N3 Cc p4 m4 H HBC = 0 := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  unfold tetC
  rw [hH, T.comp_zero, T.comp_zero, map_zero]

/-- The base: when `HX` is the vertex `V(b, c; e)`, `tetC` is the theta net. -/
theorem tetC_base (hδ : T.δ ≠ 0) {e b c p4 m4 n4 : ℕ} {p1 m1 a d p2 m2 f p3 m3 : ℕ}
    {h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3)} (hbc' : e + 2 * m4 = b + c)
    (hH : T.HX hδ e p1 m1 a d p2 m2 b f p3 m3 c h = T.comp (T.eqH hbc') (T.PV e p4 m4 b c e))
    (he : e = n4 + p4) (hb : b = p4 + m4) (hc : c = n4 + m4) {HBC : b + c = e + 2 * m4} :
    T.tetC hδ e p1 m1 a d p2 m2 b f p3 m3 c p4 m4 h HBC = T.theta m4 n4 p4 := by
  unfold tetC
  rw [hH, ← T.comp_assoc (T.eqH HBC), T.eqH_comp_eqH, T.eqH_self, T.id_comp]
  subst he hb hc
  rw [theta, V_eq_PV, Vs_eq_PVs]

end TLCat

/-! ### The engine side of a step, with the numeric arguments matched by `omega` -/

theorem tet_fin2 {K : Type*} [Field K] {A k1 k2 c1 c2 : K} {a b e c d f a1 b1 e1 c1' d1 f1 a2 b2 e2 c2' d2 f2 : ℕ}
    {a' b' e' c' d' f' a1' b1' e1' c1'' d1' f1' a2' b2' e2' c2'' d2' f2' : ℕ}
    (hE : Engine.tet A a b e c d f = c1 * Engine.tet A a1 b1 e1 c1' d1 f1 + c2 * Engine.tet A a2 b2 e2 c2' d2 f2)
    (hk1 : k1 = c1) (hk2 : k2 = c2)
    (heq : a' = a ∧ b' = b ∧ e' = e ∧ c' = c ∧ d' = d ∧ f' = f ∧ a1' = a1 ∧ b1' = b1 ∧ e1' = e1 ∧ c1'' = c1' ∧
      d1' = d1 ∧ f1' = f1 ∧ a2' = a2 ∧ b2' = b2 ∧ e2' = e2 ∧ c2'' = c2' ∧ d2' = d2 ∧ f2' = f2) :
    k1 * Engine.tet A a1' b1' e1' c1'' d1' f1' + k2 * Engine.tet A a2' b2' e2' c2'' d2' f2' =
      Engine.tet A a' b' e' c' d' f' := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  rw [hE, hk1, hk2]

theorem tet_fin1 {K : Type*} [Field K] {A k1 c1 : K} {a b e c d f a1 b1 e1 c1' d1 f1 : ℕ}
    {a' b' e' c' d' f' a1' b1' e1' c1'' d1' f1' : ℕ}
    (hE : Engine.tet A a b e c d f = c1 * Engine.tet A a1 b1 e1 c1' d1 f1) (hk1 : k1 = c1)
    (heq : a' = a ∧ b' = b ∧ e' = e ∧ c' = c ∧ d' = d ∧ f' = f ∧ a1' = a1 ∧ b1' = b1 ∧ e1' = e1 ∧ c1'' = c1' ∧
      d1' = d1 ∧ f1' = f1) :
    k1 * Engine.tet A a1' b1' e1' c1'' d1' f1' = Engine.tet A a' b' e' c' d' f' := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  rw [hE, hk1]

theorem tet_fin0 {K : Type*} [Field K] {A c1 : K} {a b e c d f a1 b1 e1 c1' d1 f1 : ℕ} {a' b' e' c' d' f' : ℕ}
    (hE : Engine.tet A a b e c d f = c1 * Engine.tet A a1 b1 e1 c1' d1 f1) (hc1 : c1 = 0)
    (heq : a' = a ∧ b' = b ∧ e' = e ∧ c' = c ∧ d' = d ∧ f' = f) :
    (0 : K) = Engine.tet A a' b' e' c' d' f' := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  rw [hE, hc1, zero_mul]

namespace TLCat

open JW

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### The coefficient dictionary in the forms produced by `engine_R*_gen` -/

theorem kappa_gen (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) {δ : K}
    (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n p m : ℕ)
    (hp : ∀ k, k ≤ p + m → Δ δ k ≠ 0) (hn : ∀ k, k ≤ n + m → Δ δ k ≠ 0) :
    kappa δ n p (m + 1) = -(Engine.qint A (m + 1) * Engine.qint A (m + 1 + n + p + 1)) /
      (Engine.qint A (p + (m + 1)) * Engine.qint A (n + (m + 1))) := by
  rw [kappa_engine A hA h4 hδ n p m hp hn, show m + n + p + 1 + 1 = m + 1 + n + p + 1 by omega,
    show m + p + 1 = p + (m + 1) by omega, show m + n + 1 = n + (m + 1) by omega]

/-- The Lemma-2 coefficient of `R_a` and `R_d` (`i, j` = the reduced corner colours at X). -/
theorem lamA_engine (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) {δ : K}
    (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (i j i' j' : ℕ) (h : i' + j' = i + j)
    (hΔ : ∀ k, k ≤ i + j + 1 → Δ δ k ≠ 0) :
    -rho δ (i + j + 1) * lam δ i j * lam δ i' j' =
      Engine.qint A (i + 1) * Engine.qint A (i' + 1) /
        (Engine.qint A (i + 1 + (j + 1)) * Engine.qint A (i + 1 + (j + 1) - 1)) := by
  rw [show i + 1 + (j + 1) = i + j + 2 by omega, show i + j + 2 - 1 = i + j + 1 by omega]
  exact lam2_engine A hA h4 hδ (i + j) i j i' j' rfl h hΔ

/-- The Lemma-2 coefficient of `R_f` (`i = m2`, `j = n2` at R). -/
theorem lamB_engine (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) {δ : K}
    (hδ : δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (i j i' j' : ℕ) (h : i' + j' = i + j)
    (hΔ : ∀ k, k ≤ j + i + 1 → Δ δ k ≠ 0) :
    -rho δ (j + i + 1) * lam δ i j * lam δ i' j' =
      Engine.qint A (i + 1) * Engine.qint A (i' + 1) /
        (Engine.qint A (j + 1 + (i + 1)) * Engine.qint A (j + 1 + (i + 1) - 1)) := by
  rw [show j + 1 + (i + 1) = i + j + 2 by omega, show i + j + 2 - 1 = i + j + 1 by omega,
    show j + i + 1 = i + j + 1 by omega]
  exact lam2_engine A hA h4 hδ (i + j) i j i' j' rfl h (fun k hk => hΔ k (by omega))

theorem qint_zero_coef1 (A x y z : K) : -(Engine.qint A 0 * x) / (y * z) = 0 := by
  rw [engine_qint_zero]; ring

theorem qint_zero_coef2 (A x y : K) : Engine.qint A 0 * x / y = 0 := by
  rw [engine_qint_zero]; ring

theorem qint_zero_coef3 (A x y : K) : x * Engine.qint A 0 / y = 0 := by
  rw [engine_qint_zero]; ring

end TLCat

theorem tet_fin1a {K : Type*} [Field K] {A k1 c1 c2 : K} {a b e c d f a1 b1 e1 c1' d1 f1 a2 b2 e2 c2' d2 f2 : ℕ}
    {a' b' e' c' d' f' a1' b1' e1' c1'' d1' f1' : ℕ}
    (hE : Engine.tet A a b e c d f = c1 * Engine.tet A a1 b1 e1 c1' d1 f1 + c2 * Engine.tet A a2 b2 e2 c2' d2 f2)
    (hk1 : k1 = c1) (hc2 : c2 = 0)
    (heq : a' = a ∧ b' = b ∧ e' = e ∧ c' = c ∧ d' = d ∧ f' = f ∧ a1' = a1 ∧ b1' = b1 ∧ e1' = e1 ∧ c1'' = c1' ∧
      d1' = d1 ∧ f1' = f1) :
    k1 * Engine.tet A a1' b1' e1' c1'' d1' f1' = Engine.tet A a' b' e' c' d' f' := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  rw [hE, hk1, hc2, zero_mul, add_zero]

theorem tet_fin1b {K : Type*} [Field K] {A k2 c1 c2 : K} {a b e c d f a1 b1 e1 c1' d1 f1 a2 b2 e2 c2' d2 f2 : ℕ}
    {a' b' e' c' d' f' a2' b2' e2' c2'' d2' f2' : ℕ}
    (hE : Engine.tet A a b e c d f = c1 * Engine.tet A a1 b1 e1 c1' d1 f1 + c2 * Engine.tet A a2 b2 e2 c2' d2 f2)
    (hc1 : c1 = 0) (hk2 : k2 = c2)
    (heq : a' = a ∧ b' = b ∧ e' = e ∧ c' = c ∧ d' = d ∧ f' = f ∧ a2' = a2 ∧ b2' = b2 ∧ e2' = e2 ∧ c2'' = c2' ∧
      d2' = d2 ∧ f2' = f2) :
    k2 * Engine.tet A a2' b2' e2' c2'' d2' f2' = Engine.tet A a' b' e' c' d' f' := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
  rw [hE, hk2, hc1, zero_mul, zero_add]

namespace TLCat

open JW

variable {K : Type*} [Field K] (T : TLCat.{u} K)

/-! ### The induction (plan §6) -/

set_option maxHeartbeats 4000000 in
/-- The induction on `N ≥ a + d + f`, with Y's colours `(m4, n4, p4)` (so `b`, `c`, `e`) fixed and `Δ` nonvanishing up
to a fixed level `M` above the net. The labels `e, a, d, b, f, c` are free, tied to the colours by `hlab`. -/
theorem tetC_eq_aux (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (hδ : T.δ ≠ 0) (n4 p4 m4 M : ℕ)
    (hΔ : ∀ k, k ≤ M → JW.Δ T.δ k ≠ 0) :
    ∀ N (m1 n1 p1 m2 n2 p2 m3 n3 p3 : ℕ) {e a d b f c : ℕ} {h : e + 2 * m1 + 2 * m2 = b + (c + 2 * m3)}
      {hbc : b + c = e + 2 * m4},
      (e = n1 + p1 ∧ a = p1 + m1 ∧ d = n1 + m1 ∧ b = p2 + m2 ∧ f = n2 + m2 ∧ c = n3 + p3) →
      (p1 + m1 = n2 + p2 ∧ n1 + m1 = n3 + m3 ∧ n2 + m2 = p3 + m3 ∧ n1 + p1 = n4 + p4 ∧ p2 + m2 = p4 + m4 ∧
        n3 + p3 = n4 + m4) →
      a + d + f ≤ N → (a + d ≤ M ∧ b + f + d ≤ M ∧ b + c ≤ M ∧ e ≤ M) →
      T.tetC hδ e p1 m1 a d p2 m2 b f p3 m3 c p4 m4 h hbc = Engine.tet A a b e c d f := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro m1 n1 p1 m2 n2 p2 m3 n3 p3 e a d b f c h hbc hlab hedge hN hM
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hlab
  obtain ⟨ha, hd, hf, he, hb, hc⟩ := hedge
  have hq : ∀ j, 1 ≤ j → j ≤ M + 1 → Engine.qint A j ≠ 0 :=
    qint_ne_zero_of_Δ A hA h4 hδA (L := M + 1) (fun k hk => hΔ k (by omega))
  by_cases hbase : m1 = 0 ∧ m3 = 0 ∨ n2 = 0 ∧ m3 = 0 ∨ m1 = 0 ∧ n2 = 0
  · -- the base: `HX` is `V(b, c; e)`, so the net is the theta net
    have hB := T.HX_base hδ (n1 + p1) p1 m1 (p1 + m1) (n1 + m1) p2 m2 (p2 + m2) (n2 + m2) p3 m3 (n3 + p3) p4 m4 h
      (by omega) ⟨rfl, by omega⟩ ⟨rfl, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) (by omega)
      (fun k hk => hΔ k (by omega))
    rw [T.tetC_base hδ _ hB (n4 := n4) (by omega) (by omega) (by omega),
      T.theta_eq A hA h4 hδA hδ m4 n4 p4 (fun k hk => hΔ k (by omega))]
    rw [he]
    exact (engine_base A m1 n1 p1 m2 n2 p2 m3 n3 p3 m4 n4 p4 ha hd he hb hc hf (by omega)
      (fun j hj1 hj2 => hq j hj1 (by omega))).symm
  rcases (show (1 ≤ n2 ∧ 1 ≤ m3) ∨ (m3 = 0 ∧ 1 ≤ m1 ∧ 1 ≤ n2) ∨ (n2 = 0 ∧ 1 ≤ m1 ∧ 1 ≤ m3) by omega) with
    ⟨hn2, hm3⟩ | ⟨hm3, hm1, hn2⟩ | ⟨hn2, hm1, hm3⟩
  · -- `R_f`
    obtain ⟨n2, rfl⟩ : ∃ k, n2 = k + 1 := ⟨n2 - 1, by omega⟩
    obtain ⟨m3, rfl⟩ : ∃ k, m3 = k + 1 := ⟨m3 - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m1 with rfl | hm1
    · -- `m1 = 0`: the `kappa` term is absent (and `m2, p3 ≥ 1`, else the net is not admissible)
      obtain ⟨m2, rfl⟩ : ∃ k, m2 = k + 1 := ⟨m2 - 1, by omega⟩
      obtain ⟨p3, rfl⟩ : ∃ k, p3 = k + 1 := ⟨p3 - 1, by omega⟩
      refine (T.tetC_step1 hδ (T.HX_Rf_X0 hδ (n1 + p1) n1 p1 n2 p2 m2 n3 p3 m3 _ _ rfl (by omega) (by omega)
          (by omega) rfl rfl (fun k hk => hΔ k (by omega))) (by omega)
        (IH (N - 2) (by omega) 0 n1 p1 m2 n2 (p2 + 1) m3 (n3 + 1) p3 (by omega) (by omega) (by omega) (by omega))
        (by omega)).trans ?_
      exact tet_fin1b (engine_Rf_gen A hA 0 n1 p1 (m2 + 1) (n2 + 1) p2 (m3 + 1) n3 (p3 + 1) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by simp only [Engine.adm_iff]; omega) (M + 1) (by omega) hq)
        (qint_zero_coef1 A _ _ _) (lamB_engine A hA h4 hδA m2 n2 p3 m3 (by omega) (fun k hk => hΔ k (by omega)))
        (by omega)
    obtain ⟨m1, rfl⟩ : ∃ k, m1 = k + 1 := ⟨m1 - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m2 with rfl | hm2
    · -- `m2 = 0`: the second term is absent
      refine (T.tetC_step1 hδ (T.HX_Rf_R0 hδ n1 p1 m1 n2 p2 n3 p3 m3 _ _ (by omega) (by omega) (by omega) rfl rfl
          (fun k hk => hΔ k (by omega))) (by omega)
        (IH (N - 2) (by omega) m1 n1 p1 0 n2 p2 m3 n3 p3 (by omega) (by omega) (by omega) (by omega))
        (by omega)).trans ?_
      exact tet_fin1a (engine_Rf_gen A hA (m1 + 1) n1 p1 0 (n2 + 1) p2 (m3 + 1) n3 p3 (by omega) (by omega)
          (by omega) (by omega) (by omega) (by simp only [Engine.adm_iff]; omega) (M + 1) (by omega) hq)
        (kappa_gen A hA h4 hδA n1 p1 m1 (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)))
        (qint_zero_coef2 A _ _) (by omega)
    obtain ⟨m2, rfl⟩ : ∃ k, m2 = k + 1 := ⟨m2 - 1, by omega⟩
    rcases Nat.eq_zero_or_pos p3 with rfl | hp3
    · -- `p3 = 0`: the second term is absent
      refine (T.tetC_step1 hδ (T.HX_Rf_S0 hδ n1 p1 m1 n2 p2 m2 n3 m3 _ _ (by omega) (by omega) (by omega) rfl rfl
          (fun k hk => hΔ k (by omega))) (by omega)
        (IH (N - 2) (by omega) m1 n1 p1 (m2 + 1) n2 p2 m3 n3 0 (by omega) (by omega) (by omega) (by omega))
        (by omega)).trans ?_
      exact tet_fin1a (engine_Rf_gen A hA (m1 + 1) n1 p1 (m2 + 1) (n2 + 1) p2 (m3 + 1) n3 0 (by omega) (by omega)
          (by omega) (by omega) (by omega) (by simp only [Engine.adm_iff]; omega) (M + 1) (by omega) hq)
        (kappa_gen A hA h4 hδA n1 p1 m1 (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)))
        (qint_zero_coef3 A _ _) (by omega)
    obtain ⟨p3, rfl⟩ : ∃ k, p3 = k + 1 := ⟨p3 - 1, by omega⟩
    refine (T.tetC_step2 hδ (T.HX_Rf hδ n1 p1 m1 n2 p2 m2 n3 p3 m3 _ _ (by omega) (by omega) (by omega) rfl rfl
        (fun k hk => hΔ k (by omega))) (by omega)
      (IH (N - 2) (by omega) m1 n1 p1 (m2 + 1) n2 p2 m3 n3 (p3 + 1) (by omega) (by omega) (by omega) (by omega))
      (IH (N - 2) (by omega) (m1 + 1) n1 p1 m2 n2 (p2 + 1) m3 (n3 + 1) p3 (by omega) (by omega) (by omega)
        (by omega))
      (by omega)).trans ?_
    exact tet_fin2 (engine_Rf_gen A hA (m1 + 1) n1 p1 (m2 + 1) (n2 + 1) p2 (m3 + 1) n3 (p3 + 1) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by simp only [Engine.adm_iff]; omega) (M + 1) (by omega) hq)
      (kappa_gen A hA h4 hδA n1 p1 m1 (fun k hk => hΔ k (by omega)) (fun k hk => hΔ k (by omega)))
      (lamB_engine A hA h4 hδA m2 n2 p3 m3 (by omega) (fun k hk => hΔ k (by omega))) (by omega)
  · -- `R_a` (`m3 = 0`)
    subst hm3
    obtain ⟨n2, rfl⟩ : ∃ k, n2 = k + 1 := ⟨n2 - 1, by omega⟩
    obtain ⟨m1, rfl⟩ : ∃ k, m1 = k + 1 := ⟨m1 - 1, by omega⟩
    rcases Nat.eq_zero_or_pos p1 with rfl | hp1
    · -- X's corner `p1 = 0`: the net vanishes
      refine (T.tetC_step0 hδ (T.HX_Ra_pX0 hδ n1 m1 n2 p2 m2 n3 p3 (by omega) (by omega) (by omega)
        (fun k hk => hΔ k (by omega))) (by omega)).trans ?_
      exact tet_fin0 (engine_Ra_gen A hA (m1 + 1) n1 0 m2 (n2 + 1) p2 n3 p3 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by simp only [Engine.adm_iff]; omega) (M + 1) (by omega) hq)
        (qint_zero_coef2 A _ _) (by omega)
    obtain ⟨p1, rfl⟩ : ∃ k, p1 = k + 1 := ⟨p1 - 1, by omega⟩
    rcases Nat.eq_zero_or_pos p2 with rfl | hp2
    · -- R's corner `p2 = 0`: the net vanishes
      refine (T.tetC_step0 hδ (T.HX_Ra_pR0 hδ n1 p1 m1 n2 m2 n3 p3 (by omega) (by omega) (by omega)
        (fun k hk => hΔ k (by omega))) (by omega)).trans ?_
      exact tet_fin0 (engine_Ra_gen A hA (m1 + 1) n1 (p1 + 1) m2 (n2 + 1) 0 n3 p3 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by simp only [Engine.adm_iff]; omega) (M + 1) (by omega) hq)
        (qint_zero_coef3 A _ _) (by omega)
    obtain ⟨p2, rfl⟩ : ∃ k, p2 = k + 1 := ⟨p2 - 1, by omega⟩
    refine (T.tetC_step1 hδ (T.HX_Ra hδ n1 p1 m1 n2 p2 m2 n3 p3 (by omega) (by omega) (by omega)
        (fun k hk => hΔ k (by omega))) (by omega)
      (IH (N - 2) (by omega) m1 (n1 + 1) p1 (m2 + 1) n2 p2 0 n3 p3 (by omega) (by omega) (by omega) (by omega))
      (by omega)).trans ?_
    exact tet_fin1 (engine_Ra_gen A hA (m1 + 1) n1 (p1 + 1) m2 (n2 + 1) (p2 + 1) n3 p3 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by simp only [Engine.adm_iff]; omega) (M + 1) (by omega) hq)
      (lamA_engine A hA h4 hδA p1 m1 p2 n2 (by omega) (fun k hk => hΔ k (by omega))) (by omega)
  · -- `R_d` (`n2 = 0`)
    subst hn2
    obtain ⟨m1, rfl⟩ : ∃ k, m1 = k + 1 := ⟨m1 - 1, by omega⟩
    obtain ⟨m3, rfl⟩ : ∃ k, m3 = k + 1 := ⟨m3 - 1, by omega⟩
    rcases Nat.eq_zero_or_pos n3 with rfl | hn3
    · -- S's corner `n3 = 0`: the net vanishes
      refine (T.tetC_step0 hδ (T.HX_Rd_S0 hδ n1 p1 m1 p2 m2 p3 m3 (by omega) (by omega) (by omega)
        (fun k hk => hΔ k (by omega))) (by omega)).trans ?_
      exact tet_fin0 (engine_Rd_gen A hA (m1 + 1) n1 p1 m2 p2 (m3 + 1) 0 p3 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by simp only [Engine.adm_iff]; omega) (M + 1) (by omega) hq)
        (qint_zero_coef3 A _ _) (by omega)
    obtain ⟨n3, rfl⟩ : ∃ k, n3 = k + 1 := ⟨n3 - 1, by omega⟩
    rcases Nat.eq_zero_or_pos n1 with rfl | hn1
    · -- X's corner `n1 = 0`: the net vanishes
      refine (T.tetC_step0 hδ (T.HX_Rd_X0 hδ p1 m1 p2 m2 n3 p3 m3 (by omega) (by omega) (by omega)
        (fun k hk => hΔ k (by omega))) (by omega)).trans ?_
      exact tet_fin0 (engine_Rd_gen A hA (m1 + 1) 0 p1 m2 p2 (m3 + 1) (n3 + 1) p3 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by simp only [Engine.adm_iff]; omega) (M + 1) (by omega) hq)
        (qint_zero_coef2 A _ _) (by omega)
    obtain ⟨n1, rfl⟩ : ∃ k, n1 = k + 1 := ⟨n1 - 1, by omega⟩
    refine (T.tetC_step1 hδ (T.HX_Rd hδ n1 p1 m1 p2 m2 n3 p3 m3 (by omega) (by omega) (by omega)
        (fun k hk => hΔ k (by omega))) (by omega)
      (IH (N - 2) (by omega) m1 n1 (p1 + 1) m2 0 p2 m3 n3 (p3 + 1) (by omega) (by omega) (by omega) (by omega))
      (by omega)).trans ?_
    exact tet_fin1 (engine_Rd_gen A hA (m1 + 1) (n1 + 1) p1 m2 p2 (m3 + 1) (n3 + 1) p3 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by simp only [Engine.adm_iff]; omega) (M + 1) (by omega) hq)
      (lamA_engine A hA h4 hδA n1 m1 n3 m3 (by omega) (fun k hk => hΔ k (by omega))) (by omega)

/-- **Plan §6, `tetC_eq`**: with Y's colours `(m4, n4, p4)` fixed, the padded net is the engine's tetrahedron. -/
theorem tetC_eq (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (hδ : T.δ ≠ 0) (n4 p4 m4 : ℕ) :
    ∀ N (m1 n1 p1 m2 n2 p2 m3 n3 p3 : ℕ) (ha : p1 + m1 = n2 + p2) (hd : n1 + m1 = n3 + m3)
      (he : n1 + p1 = n4 + p4) (hb : p2 + m2 = p4 + m4) (hc : n3 + p3 = n4 + m4) (hf : n2 + m2 = p3 + m3)
      (_hN : (p1 + m1) + (n1 + m1) + (n2 + m2) ≤ N)
      (_hΔ : ∀ k, k ≤ max (max (p1 + m1 + (n1 + m1)) (p2 + m2 + (n2 + m2) + (n1 + m1)))
        (max (p4 + m4 + (n4 + m4)) (n4 + p4)) → JW.Δ T.δ k ≠ 0),
      T.tetC hδ (n4 + p4) p1 m1 (p1 + m1) (n1 + m1) p2 m2 (p2 + m2) (n2 + m2) p3 m3 (n3 + p3) p4 m4
          (by omega) (by omega) =
        Engine.tet A (p1 + m1) (p2 + m2) (n4 + p4) (n3 + p3) (n1 + m1) (n2 + m2) := by
  intro N m1 n1 p1 m2 n2 p2 m3 n3 p3 ha hd he hb hc hf hN hΔ
  exact T.tetC_eq_aux A hA h4 hδA hδ n4 p4 m4 _ hΔ N m1 n1 p1 m2 n2 p2 m3 n3 p3 (by omega) (by omega) (by omega)
    (by omega)

/-! ### The bridge to `Trees.tetNet` (plan §4.4) -/

theorem castV_PV {z M m n p x y : ℕ} (h1 : n + p = z) (h2 : n + p + 2 * m = M) (hx : x = p + m)
    (hy : y = n + m) :
    T.castV m n p h1 h2 = T.comp (T.eqH (by omega : z + 2 * m = M)) (T.PV z p m x y z) := by
  subst h1 h2 hx hy
  rw [eqH_self, T.id_comp]
  exact T.V_eq_PV m n p

theorem castVs_PVs {z M m n p x y : ℕ} (h1 : n + p = z) (h2 : n + p + 2 * m = M) (hx : x = p + m)
    (hy : y = n + m) :
    T.castVs m n p h1 h2 = T.comp (T.PVs z p m x y z) (T.eqH (by omega : M = z + 2 * m)) := by
  subst h1 h2 hx hy
  rw [eqH_self, T.comp_id]
  exact T.Vs_eq_PVs m n p

theorem wrn_eqH {n n' : ℕ} (h : n = n') (j : ℕ) : T.wrn j (T.eqH h) = T.eqH (by omega : n + j = n' + j) := by
  subst h; exact T.wrn_id _ _

theorem shiftL_eqH' (k : ℕ) (hδ : T.δ ≠ 0) {n n' : ℕ} (h : n = n') :
    (T.shiftL k hδ).eqH h = T.eqH (by omega : k + n = k + n') := by
  subst h; rfl

theorem PV_eqH {C C' : ℕ} (h : C = C') (p m a b c : ℕ) :
    T.comp (T.PV C' p m a b c) (T.eqH h) = T.comp (T.eqH (by omega : C + 2 * m = C' + 2 * m)) (T.PV C p m a b c) := by
  subst h; rw [eqH_self, eqH_self, T.comp_id, T.id_comp]

theorem eqH_comp_eqH_assoc {n n' n'' z : ℕ} (h : n = n') (h' : n' = n'') (X : T.Hom z n) :
    T.comp (T.eqH h') (T.comp (T.eqH h) X) = T.comp (T.eqH (h.trans h')) X := by
  rw [← T.comp_assoc, T.eqH_comp_eqH]

/-- **Plan §4.4**: the net `Trees.tetNet` of an admissible sextuple, in the colours of its four vertices, is the
padded network `tetC`. -/
theorem tetNet_eq_tetC (hδ : T.δ ≠ 0) (m1 n1 p1 m2 n2 p2 m3 n3 p3 m4 n4 p4 : ℕ)
    (ha : p1 + m1 = n2 + p2) (hd : n1 + m1 = n3 + m3) (he : n1 + p1 = n4 + p4)
    (hb : p2 + m2 = p4 + m4) (hc : n3 + p3 = n4 + m4) (hf : n2 + m2 = p3 + m3) :
    T.tetNet hδ (p1 + m1) (p2 + m2) (n4 + p4) (n3 + p3) (n1 + m1) (n2 + m2) =
      T.tetC hδ (n4 + p4) p1 m1 (p1 + m1) (n1 + m1) p2 m2 (p2 + m2) (n2 + m2) p3 m3 (n3 + p3) p4 m4
        (by omega) (by omega) := by
  unfold tetNet tetC HX
  simp only [Vg, Vsg]
  rw [T.VgM_of_adm m1 n1 p1 he (by omega) rfl rfl, T.castV_PV _ _ rfl rfl,
    T.VgM_of_adm m2 n2 p2 (by omega) (by omega) rfl rfl, T.castV_PV _ _ rfl rfl,
    (T.shiftL (p2 + m2) hδ).VsgM_of_adm m3 n3 p3 rfl (by omega) (by omega) (by omega),
    (T.shiftL (p2 + m2) hδ).castVs_PVs _ _ (by omega) (by omega), T.shiftL_eqH', T.shiftL_comp,
    T.VsgM_of_adm m4 n4 p4 rfl (by omega) (by omega) (by omega), T.castVs_PVs _ _ (by omega) (by omega),
    T.wrn_comp, T.wrn_eqH, T.wrn_PV _ _ _ _ _ _ _ (by omega) le_rfl (by omega)]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.PV (p1 + m1 + (n1 + m1)) _ _ _ _ _) (T.eqH _), T.PV_eqH]
  simp only [T.comp_assoc, T.eqH_comp_eqH_assoc]

/-! ### The final theorem -/

/-- An admissible triple is the leg triple `(p + m, n + m; n + p)` of a vertex. -/
theorem adm_colours (x y z : ℕ) (h0 : (x + y + z) % 2 = 0) (h1 : x ≤ y + z) (h2 : y ≤ x + z) (h3 : z ≤ x + y) :
    ∃ m n p, x = p + m ∧ y = n + m ∧ z = n + p :=
  ⟨(x + y - z) / 2, (y + z - x) / 2, (x + z - y) / 2, by omega, by omega, by omega⟩

/-- **The tetrahedral net is the engine's tetrahedron** (plan §6): for an admissible sextuple, with `Δ` nonvanishing
up to the largest level of the net. -/
theorem tetNet_eq (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (hδ : T.δ ≠ 0) (a b e c d f : ℕ)
    (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true) (h3 : Engine.adm a b f = true)
    (h4' : Engine.adm c d f = true)
    (hΔ : ∀ k, k ≤ max (max (a + d) (b + f + d)) (max (b + c) e) → JW.Δ T.δ k ≠ 0) :
    T.tetNet hδ a b e c d f = Engine.tet A a b e c d f := by
  rw [Engine.adm_iff] at h1 h2 h3 h4'
  obtain ⟨m1, n1, p1, rfl, rfl, rfl⟩ := adm_colours a d e h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  obtain ⟨m2, n2, p2, rfl, rfl, ha⟩ := adm_colours b f (p1 + m1) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨m3, n3, p3, hf, hd, rfl⟩ := adm_colours (n2 + m2) (n1 + m1) c (by omega) (by omega) (by omega) (by omega)
  obtain ⟨m4, n4, p4, hb, hc, he⟩ := adm_colours (p2 + m2) (n3 + p3) (n1 + p1) (by omega) (by omega) (by omega)
    (by omega)
  have hΔ' : ∀ k, k ≤ max (max (p1 + m1 + (n1 + m1)) (p2 + m2 + (n2 + m2) + (n1 + m1)))
      (max (p4 + m4 + (n4 + m4)) (n4 + p4)) → JW.Δ T.δ k ≠ 0 := fun k hk => hΔ k (by omega)
  rw [he]
  rw [T.tetNet_eq_tetC hδ m1 n1 p1 m2 n2 p2 m3 n3 p3 m4 n4 p4 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  exact T.tetC_eq A hA h4 hδA hδ n4 p4 m4 _ m1 n1 p1 m2 n2 p2 m3 n3 p3 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) le_rfl hΔ'

/-- **The `hTet` argument of `Moves.moves`**: at the table's labels every level of the net is at most `3 n`. -/
theorem hTet_of_tetNet_eq (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n j : ℕ) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) :
    ∀ y e, y ∈ Engine.channels n j → e ∈ Engine.channels n j →
      T.tetNet hδ y n j e n n = Engine.tet A y n j e n n := by
  intro y e hy he
  have hy' := Table.mem_channels hy
  have he' := Table.mem_channels he
  exact T.tetNet_eq A hA h4 hδA hδ y n j e n n (by rw [Engine.adm_iff]; omega) (by rw [Engine.adm_iff]; omega)
    (by rw [Engine.adm_iff]; omega) (by rw [Engine.adm_iff]; omega) (fun k hk => hΔ k (by omega))

/-- `hTet_of_tetNet_eq` feeds `Moves.moves`: the `KL.Moves` instance of `T` needs no Tet hypothesis any more. -/
noncomputable example (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0) (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0)
    (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ))) (n j : ℕ) (hj : j ≤ 3 * n) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) :
    KL.Moves K ℕ (T.Vsand n n j) (Fin (Engine.dim n j)) (Fin (Engine.dim n j)) :=
  T.moves D hδ A hA h4 hδA n j hj hΔ (T.hTet_of_tetNet_eq hδ A hA h4 hδA n j hΔ)

/-- **End to end, with the tetrahedron discharged**: in a TL calculus `T` with a dagger, each y-tree `vY` at a
channel is the combination of the e-trees `vE` with coefficients `Engine.sixjDirect A n j`. -/
theorem recouple_of_TL_tet (D : Dagger T) (hδ : T.δ ≠ 0) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδA : T.δ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)))
    (n j : ℕ) (hj : j ≤ 3 * n) (hΔ : ∀ k ≤ 3 * n, JW.Δ T.δ k ≠ 0) (i : Fin (Engine.dim n j)) :
    T.vY n n j ((Engine.channels n j).get i)
      = ∑ k, Engine.sixjDirect A n j i k • T.vE hδ n n j ((Engine.channels n j).get k) :=
  T.recouple_of_TL D hδ A hA h4 hδA n j hj hΔ (T.hTet_of_tetNet_eq hδ A hA h4 hδA n j hΔ) i

end TLCat
end TLC
end JonesRec

-- No `sorry`: each prints only Lean's standard axioms (or a subset).
#print axioms JonesRec.TLC.TLCat.tetC_eq_aux
#print axioms JonesRec.TLC.TLCat.tetC_eq
#print axioms JonesRec.TLC.TLCat.tetNet_eq_tetC
#print axioms JonesRec.TLC.TLCat.tetNet_eq
#print axioms JonesRec.TLC.TLCat.hTet_of_tetNet_eq
#print axioms JonesRec.TLC.TLCat.recouple_of_TL_tet
