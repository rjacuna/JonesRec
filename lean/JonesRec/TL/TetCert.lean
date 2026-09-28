import JonesRec.QSeries.Basic

/-!
# The Kauffman–Lins tetrahedron sum: the telescoping certificate (plan §5, E3/E4)

Pure `QSeries`.  At `v = A ^ 2` the Kauffman–Lins tetrahedron is `tetZ v a1 a2 a3 a4 b1 b2 b3` below (plan E1), a
prefactor `tetP` times the sum of the summands `tetK`.  With `B = a1 + a2 - b1`, `D = a2 + a3 - b3`,
`E = a1 + a3 - b2`,

    tetZ(a; b) = c1 · tetZ(a1-1, a2-1, a3-1, a4; b1-1, b2-1, b3-1) + c2 · tetZ(a1-1, a2-1, a3, a4; b1, b2-1, b3-1)

with `c1 = -[a3+1][b1-a4] / ([D][E])` and `c2 = [b2-a3][b3-a3] / ([B][B-1])` (`tetZ_rec`), by telescoping the
pointwise certificate `tet_cert_step`:

    L(k) - c1 T1(k-1) - c2 T2(k-1) = G(k+1) - G(k),    G(k) = [b2-k+1][b3-k+1] / ([b2-a4][b3-a4]) · L(k-1).

Every term is a product of q-integers times one envelope (`tetEnvP` · `tetEnvS`); what is left is the five-term
identity `tet_scalar` in the atoms `X = v^k`, `v^{a_i}`, `v^{b_j}`.  The degenerate cases `b1 = a4` (resp.
`b2 = a3`, `b3 = a3`), where `c1 = 0` (resp. `c2 = 0`) because of a `[0]` in the numerator, are absorbed in the term
lemmas: the generic q-integer multiple of the envelope vanishes there too.  `B = 1` needs no separate lemma: with
`b2, b3 ≥ a4 + 1` it forces `b2 = b3 = a3`.
-/

namespace JonesRec
namespace QSeries

variable {K : Type*} [Field K]

/-! ### Pilot P3: the scalar core -/

/-- **The scalar core of the certificate** (after dividing out the envelope and the common factor
`[b2-k+1][b3-k+1]`):

    [b2-a4][b3-a4][k+1][b1-k+1] - [a3+1][B][k-a4][b1-k+1] + [b1-a1+1][b1-a2+1][k-a3][k-a4]
      = [b2-k][b3-k][k+1][b1-k+1] + [k-a1][k-a2][k-a3][k-a4],

in the atoms `X = v^k`, `Ai = v^{a_i}`, `Bj = v^{b_j}`, with `v^{b3} = A1 A2 A3 A4 / (B1 B2)`. -/
theorem tet_scalar (v X A1 A2 A3 A4 B1 B2 : K) (hv : v ≠ 0) (hX : X ≠ 0) (h1 : A1 ≠ 0) (h2 : A2 ≠ 0)
    (h3 : A3 ≠ 0) (h4 : A4 ≠ 0) (hb1 : B1 ≠ 0) (hb2 : B2 ≠ 0) :
    Q v (B2 / A4) * Q v (A1 * A2 * A3 * A4 / (B1 * B2) / A4) * Q v (v * X) * Q v (v * B1 / X)
      - Q v (v * A3) * Q v (A1 * A2 / B1) * Q v (X / A4) * Q v (v * B1 / X)
      + Q v (v * B1 / A1) * Q v (v * B1 / A2) * Q v (X / A3) * Q v (X / A4)
    = Q v (B2 / X) * Q v (A1 * A2 * A3 * A4 / (B1 * B2) / X) * Q v (v * X) * Q v (v * B1 / X)
      + Q v (X / A1) * Q v (X / A2) * Q v (X / A3) * Q v (X / A4) := by
  unfold Q
  field_simp
  ring

/-! ### The Kauffman–Lins sum (plan E1 definitions) -/

variable (v : K)

/-- The Kauffman–Lins summand at `k`. -/
noncomputable def tetK (a1 a2 a3 a4 b1 b2 b3 k : ℤ) : K :=
  (-1 : K) ^ k * qfac v (k + 1).toNat * rf v (k - a1) * rf v (k - a2) * rf v (k - a3) * rf v (k - a4)
    * rf v (b1 - k) * rf v (b2 - k) * rf v (b3 - k)

/-- The Kauffman–Lins prefactor: the twelve `[b_j - a_i]!` over the six edge factorials. -/
noncomputable def tetP (a1 a2 a3 a4 b1 b2 b3 : ℤ) : K :=
  qfac v (b1 - a1).toNat * qfac v (b1 - a2).toNat * qfac v (b1 - a3).toNat * qfac v (b1 - a4).toNat
    * qfac v (b2 - a1).toNat * qfac v (b2 - a2).toNat * qfac v (b2 - a3).toNat * qfac v (b2 - a4).toNat
    * qfac v (b3 - a1).toNat * qfac v (b3 - a2).toNat * qfac v (b3 - a3).toNat * qfac v (b3 - a4).toNat
    * rf v (a1 + a2 - b1) * rf v (a3 + a4 - b1) * rf v (a1 + a3 - b2) * rf v (a2 + a4 - b2)
    * rf v (a2 + a3 - b3) * rf v (a1 + a4 - b3)

/-- The Kauffman–Lins tetrahedron in the `(a; b)` labels. -/
noncomputable def tetZ (a1 a2 a3 a4 b1 b2 b3 : ℤ) : K :=
  tetP v a1 a2 a3 a4 b1 b2 b3 * ∑ k ∈ Finset.range ((b1 + b2 + b3).toNat + 1), tetK v a1 a2 a3 a4 b1 b2 b3 k

/-! ### The certificate's terms -/

/-- The summand with its prefactor, `L(k)`. -/
noncomputable def tetL (a1 a2 a3 a4 b1 b2 b3 k : ℤ) : K :=
  tetP v a1 a2 a3 a4 b1 b2 b3 * tetK v a1 a2 a3 a4 b1 b2 b3 k

/-- `c1 = -[a3+1][b1-a4] / ([D][E])`, `D = a2 + a3 - b3`, `E = a1 + a3 - b2`. -/
noncomputable def tetC1 (a1 a2 a3 a4 b1 b2 b3 : ℤ) : K :=
  -(qn v (a3 + 1) * qn v (b1 - a4)) / (qn v (a2 + a3 - b3) * qn v (a1 + a3 - b2))

/-- `c2 = [b2-a3][b3-a3] / ([B][B-1])`, `B = a1 + a2 - b1`. -/
noncomputable def tetC2 (a1 a2 a3 _a4 b1 b2 b3 : ℤ) : K :=
  qn v (b2 - a3) * qn v (b3 - a3) / (qn v (a1 + a2 - b1) * qn v (a1 + a2 - b1 - 1))

/-- The certificate `G(k) = [b2-k+1][b3-k+1] / ([b2-a4][b3-a4]) · L(k-1)`. -/
noncomputable def tetG (a1 a2 a3 a4 b1 b2 b3 k : ℤ) : K :=
  qn v (b2 - k + 1) * qn v (b3 - k + 1) / (qn v (b2 - a4) * qn v (b3 - a4)) * tetL v a1 a2 a3 a4 b1 b2 b3 (k - 1)

/-- The prefactor envelope: every `[x]!` at the smallest, every `rf` at the largest argument used. -/
noncomputable def tetEnvP (a1 a2 a3 a4 b1 b2 b3 : ℤ) : K :=
  qfac v (b1 - a1).toNat * qfac v (b1 - a2).toNat * qfac v (b1 - a3).toNat * qfac v (b1 - a4).toNat
    * qfac v (b2 - a1).toNat * qfac v (b2 - a2).toNat * qfac v (b2 - a3).toNat * qfac v (b2 - a4 - 1).toNat
    * qfac v (b3 - a1).toNat * qfac v (b3 - a2).toNat * qfac v (b3 - a3).toNat * qfac v (b3 - a4 - 1).toNat
    * rf v (a1 + a2 - b1) * rf v (a3 + a4 - b1) * rf v (a1 + a3 - b2) * rf v (a2 + a4 - b2)
    * rf v (a2 + a3 - b3) * rf v (a1 + a4 - b3)

/-- The summand envelope at `k`. -/
noncomputable def tetEnvS (a1 a2 a3 a4 b1 b2 b3 k : ℤ) : K :=
  (-1 : K) ^ k * qfac v k.toNat * rf v (k - a1) * rf v (k - a2) * rf v (k - a3) * rf v (k - a4)
    * rf v (b1 - k + 1) * rf v (b2 - k + 1) * rf v (b3 - k + 1)

/-! ### Shift helpers with the argument equation as a hypothesis -/

theorem qn_congr {m n : ℤ} (h : m = n) : qn v m = qn v n := by rw [h]
theorem rf_congr {m n : ℤ} (h : m = n) : rf v m = rf v n := by rw [h]
theorem qfac_congr {m n : ℤ} (h : m = n) : qfac v m.toNat = qfac v n.toNat := by rw [h]

theorem qfac_up (m n : ℤ) (h : m + 1 = n) (hm : 0 ≤ m) : qfac v n.toNat = qfac v m.toNat * qn v n := by
  subst h
  rw [show (m + 1).toNat = m.toNat + 1 by omega, qfac_succ]
  congr 2
  omega

theorem rf_up {v : K} {L : ℕ} (hg : Generic v L) (m n : ℤ) (h : m + 1 = n) (hn : n ≤ L) :
    rf v m = qn v n * rf v n := by
  subst h; exact rf_shift hg m (by omega)

theorem rf_up2 {v : K} {L : ℕ} (hg : Generic v L) (m n : ℤ) (h : m + 2 = n) (hn : n ≤ L) :
    rf v m = qn v (n - 1) * qn v n * rf v n := by
  rw [rf_up hg m (n - 1) (by omega) (by omega), rf_up hg (n - 1) n (by omega) hn]; ring

theorem neg_one_zpow_pred (k : ℤ) : (-1 : K) ^ (k - 1) = -(-1 : K) ^ k := by
  rw [zpow_sub₀ (by norm_num : (-1 : K) ≠ 0), zpow_one, div_neg, div_one]

theorem qn_ne {v : K} {L : ℕ} (hg : Generic v L) (n : ℤ) (h1 : 1 ≤ n) (h2 : n ≤ L) : qn v n ≠ 0 := by
  have := hg n.toNat (by omega) (by omega)
  rwa [show ((n.toNat : ℕ) : ℤ) = n by omega] at this

/-! ### Every term as a q-integer multiple of the envelope -/

section Terms

variable {v} {L : ℕ} (hg : Generic v L) {a1 a2 a3 a4 b1 b2 b3 k : ℤ}

omit hg in
theorem tetP_eq (hβ : a4 + 1 ≤ b2) (hj : a4 + 1 ≤ b3) :
    tetP v a1 a2 a3 a4 b1 b2 b3 = qn v (b2 - a4) * qn v (b3 - a4) * tetEnvP v a1 a2 a3 a4 b1 b2 b3 := by
  unfold tetP tetEnvP
  rw [qfac_up v (b2 - a4 - 1) (b2 - a4) (by ring) (by omega),
    qfac_up v (b3 - a4 - 1) (b3 - a4) (by ring) (by omega)]
  ring

include hg

theorem tetK_eq (hk : 0 ≤ k) (h1 : b1 - k + 1 ≤ L) (h2 : b2 - k + 1 ≤ L) (h3 : b3 - k + 1 ≤ L) :
    tetK v a1 a2 a3 a4 b1 b2 b3 k = qn v (k + 1) * qn v (b1 - k + 1) * qn v (b2 - k + 1) * qn v (b3 - k + 1)
      * tetEnvS v a1 a2 a3 a4 b1 b2 b3 k := by
  unfold tetK tetEnvS
  rw [qfac_up v k (k + 1) rfl hk, rf_up hg (b1 - k) (b1 - k + 1) rfl h1,
    rf_up hg (b2 - k) (b2 - k + 1) rfl h2, rf_up hg (b3 - k) (b3 - k + 1) rfl h3]
  ring

theorem tetK_pred_eq (hkL : k - a1 ≤ L ∧ k - a2 ≤ L ∧ k - a3 ≤ L ∧ k - a4 ≤ L) :
    tetK v a1 a2 a3 a4 b1 b2 b3 (k - 1) = -(qn v (k - a1) * qn v (k - a2) * qn v (k - a3) * qn v (k - a4))
      * tetEnvS v a1 a2 a3 a4 b1 b2 b3 k := by
  unfold tetK tetEnvS
  rw [neg_one_zpow_pred, qfac_congr v (show k - 1 + 1 = k by ring),
    rf_up hg (k - 1 - a1) (k - a1) (by ring) hkL.1, rf_up hg (k - 1 - a2) (k - a2) (by ring) hkL.2.1,
    rf_up hg (k - 1 - a3) (k - a3) (by ring) hkL.2.2.1, rf_up hg (k - 1 - a4) (k - a4) (by ring) hkL.2.2.2,
    rf_congr v (show b1 - (k - 1) = b1 - k + 1 by ring), rf_congr v (show b2 - (k - 1) = b2 - k + 1 by ring),
    rf_congr v (show b3 - (k - 1) = b3 - k + 1 by ring)]
  ring

theorem tetK_T1_eq (h4 : k - a4 ≤ L) (h1 : b1 - k + 1 ≤ L) (h2 : b2 - k + 1 ≤ L) (h3 : b3 - k + 1 ≤ L) :
    tetK v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1) (k - 1)
      = -(qn v (k - a4) * qn v (b1 - k + 1) * qn v (b2 - k + 1) * qn v (b3 - k + 1))
        * tetEnvS v a1 a2 a3 a4 b1 b2 b3 k := by
  unfold tetK tetEnvS
  rw [neg_one_zpow_pred, qfac_congr v (show k - 1 + 1 = k by ring),
    rf_congr v (show k - 1 - (a1 - 1) = k - a1 by ring), rf_congr v (show k - 1 - (a2 - 1) = k - a2 by ring),
    rf_congr v (show k - 1 - (a3 - 1) = k - a3 by ring), rf_up hg (k - 1 - a4) (k - a4) (by ring) h4,
    rf_up hg (b1 - 1 - (k - 1)) (b1 - k + 1) (by ring) h1,
    rf_up hg (b2 - 1 - (k - 1)) (b2 - k + 1) (by ring) h2,
    rf_up hg (b3 - 1 - (k - 1)) (b3 - k + 1) (by ring) h3]
  ring

theorem tetK_T2_eq (h3a : k - a3 ≤ L) (h4a : k - a4 ≤ L) (h2 : b2 - k + 1 ≤ L) (h3 : b3 - k + 1 ≤ L) :
    tetK v (a1 - 1) (a2 - 1) a3 a4 b1 (b2 - 1) (b3 - 1) (k - 1)
      = -(qn v (k - a3) * qn v (k - a4) * qn v (b2 - k + 1) * qn v (b3 - k + 1))
        * tetEnvS v a1 a2 a3 a4 b1 b2 b3 k := by
  unfold tetK tetEnvS
  rw [neg_one_zpow_pred, qfac_congr v (show k - 1 + 1 = k by ring),
    rf_congr v (show k - 1 - (a1 - 1) = k - a1 by ring), rf_congr v (show k - 1 - (a2 - 1) = k - a2 by ring),
    rf_up hg (k - 1 - a3) (k - a3) (by ring) h3a, rf_up hg (k - 1 - a4) (k - a4) (by ring) h4a,
    rf_congr v (show b1 - (k - 1) = b1 - k + 1 by ring),
    rf_up hg (b2 - 1 - (k - 1)) (b2 - k + 1) (by ring) h2,
    rf_up hg (b3 - 1 - (k - 1)) (b3 - k + 1) (by ring) h3]
  ring

omit hg in
theorem tetC1_P1 (h14 : a4 + 1 ≤ b1)
    (hD : qn v (a2 + a3 - b3) ≠ 0) (hE : qn v (a1 + a3 - b2) ≠ 0) (hgB : Generic v L)
    (hLB : a1 + a2 - b1 ≤ L) (hLD : a2 + a3 - b3 ≤ L) (hLE : a1 + a3 - b2 ≤ L) :
    tetC1 v a1 a2 a3 a4 b1 b2 b3 * tetP v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1)
      = -(qn v (a3 + 1) * qn v (a1 + a2 - b1)) * tetEnvP v a1 a2 a3 a4 b1 b2 b3 := by
  unfold tetC1 tetP tetEnvP
  rw [qfac_congr v (show b1 - 1 - (a1 - 1) = b1 - a1 by ring), qfac_congr v (show b1 - 1 - (a2 - 1) = b1 - a2 by ring),
    qfac_congr v (show b1 - 1 - (a3 - 1) = b1 - a3 by ring), qfac_congr v (show b2 - 1 - (a1 - 1) = b2 - a1 by ring),
    qfac_congr v (show b2 - 1 - (a2 - 1) = b2 - a2 by ring), qfac_congr v (show b2 - 1 - (a3 - 1) = b2 - a3 by ring),
    qfac_congr v (show b2 - 1 - a4 = b2 - a4 - 1 by ring), qfac_congr v (show b3 - 1 - (a1 - 1) = b3 - a1 by ring),
    qfac_congr v (show b3 - 1 - (a2 - 1) = b3 - a2 by ring), qfac_congr v (show b3 - 1 - (a3 - 1) = b3 - a3 by ring),
    qfac_congr v (show b3 - 1 - a4 = b3 - a4 - 1 by ring),
    rf_up hgB (a1 - 1 + (a2 - 1) - (b1 - 1)) (a1 + a2 - b1) (by ring) hLB,
    rf_congr v (show a3 - 1 + a4 - (b1 - 1) = a3 + a4 - b1 by ring),
    rf_up hgB (a1 - 1 + (a3 - 1) - (b2 - 1)) (a1 + a3 - b2) (by ring) hLE,
    rf_congr v (show a2 - 1 + a4 - (b2 - 1) = a2 + a4 - b2 by ring),
    rf_up hgB (a2 - 1 + (a3 - 1) - (b3 - 1)) (a2 + a3 - b3) (by ring) hLD,
    rf_congr v (show a1 - 1 + a4 - (b3 - 1) = a1 + a4 - b3 by ring),
    qfac_up v (b1 - 1 - a4) (b1 - a4) (by ring) (by omega)]
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hD hE)]
  ring

omit hg in
theorem tetC2_P2 (hab : 0 ≤ b1 - a1 ∧ 0 ≤ b1 - a2) (h23 : a3 + 1 ≤ b2) (h33 : a3 + 1 ≤ b3)
    (hB : qn v (a1 + a2 - b1) ≠ 0) (hB1 : qn v (a1 + a2 - b1 - 1) ≠ 0) (hgB : Generic v L)
    (hLB : a1 + a2 - b1 ≤ L) :
    tetC2 v a1 a2 a3 a4 b1 b2 b3 * tetP v (a1 - 1) (a2 - 1) a3 a4 b1 (b2 - 1) (b3 - 1)
      = qn v (b1 - a1 + 1) * qn v (b1 - a2 + 1) * tetEnvP v a1 a2 a3 a4 b1 b2 b3 := by
  unfold tetC2 tetP tetEnvP
  rw [qfac_up v (b1 - a1) (b1 - (a1 - 1)) (by ring) hab.1, qfac_up v (b1 - a2) (b1 - (a2 - 1)) (by ring) hab.2,
    qfac_congr v (show b2 - 1 - (a1 - 1) = b2 - a1 by ring), qfac_congr v (show b2 - 1 - (a2 - 1) = b2 - a2 by ring),
    qfac_congr v (show b2 - 1 - a4 = b2 - a4 - 1 by ring), qfac_congr v (show b3 - 1 - (a1 - 1) = b3 - a1 by ring),
    qfac_congr v (show b3 - 1 - (a2 - 1) = b3 - a2 by ring), qfac_congr v (show b3 - 1 - a4 = b3 - a4 - 1 by ring),
    rf_up2 hgB (a1 - 1 + (a2 - 1) - b1) (a1 + a2 - b1) (by ring) hLB,
    rf_congr v (show a1 - 1 + a3 - (b2 - 1) = a1 + a3 - b2 by ring),
    rf_congr v (show a2 - 1 + a4 - (b2 - 1) = a2 + a4 - b2 by ring),
    rf_congr v (show a2 - 1 + a3 - (b3 - 1) = a2 + a3 - b3 by ring),
    rf_congr v (show a1 - 1 + a4 - (b3 - 1) = a1 + a4 - b3 by ring),
    qfac_up v (b2 - 1 - a3) (b2 - a3) (by ring) (by omega), qfac_up v (b3 - 1 - a3) (b3 - a3) (by ring) (by omega),
    qn_congr v (show b1 - (a1 - 1) = b1 - a1 + 1 by ring), qn_congr v (show b1 - (a2 - 1) = b1 - a2 + 1 by ring)]
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hB hB1)]
  ring

/-- The `T1` term; at `b1 = a4` both sides vanish (`c1` has the factor `[0]`, the right side is supported on
`k ∈ {a4, a4 + 1}` where `[k - a4][b1 - k + 1] = 0`). -/
theorem tetC1_T1 (h14 : a4 ≤ b1) (h4 : k - a4 ≤ L) (h1 : b1 - k + 1 ≤ L)
    (h2 : b2 - k + 1 ≤ L) (h3 : b3 - k + 1 ≤ L) (hD : qn v (a2 + a3 - b3) ≠ 0) (hE : qn v (a1 + a3 - b2) ≠ 0)
    (hLB : a1 + a2 - b1 ≤ L) (hLD : a2 + a3 - b3 ≤ L) (hLE : a1 + a3 - b2 ≤ L) :
    tetC1 v a1 a2 a3 a4 b1 b2 b3 * tetL v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1) (k - 1)
      = qn v (a3 + 1) * qn v (a1 + a2 - b1) * qn v (k - a4) * qn v (b1 - k + 1) * qn v (b2 - k + 1)
        * qn v (b3 - k + 1) * tetEnvP v a1 a2 a3 a4 b1 b2 b3 * tetEnvS v a1 a2 a3 a4 b1 b2 b3 k := by
  rcases eq_or_lt_of_le h14 with h | h
  · have hc : tetC1 v a1 a2 a3 a4 b1 b2 b3 = 0 := by
      unfold tetC1; rw [show b1 - a4 = 0 by omega, qn_zero]; simp
    rw [hc, zero_mul]
    unfold tetEnvS
    rcases lt_trichotomy k a4 with hk4 | hk4 | hk4
    · rw [rf_of_neg v (show k - a4 < 0 by omega)]; ring
    · rw [show k - a4 = 0 by omega, qn_zero]; ring
    · rcases eq_or_lt_of_le (show a4 + 1 ≤ k by omega) with hk5 | hk5
      · rw [show b1 - k + 1 = 0 by omega, qn_zero]; ring
      · rw [rf_of_neg v (show b1 - k + 1 < 0 by omega)]; ring
  · unfold tetL
    rw [tetK_T1_eq hg h4 h1 h2 h3, ← mul_assoc, tetC1_P1 (by omega) hD hE hg hLB hLD hLE]
    ring

/-- The `T2` term; at `b2 = a3` or `b3 = a3` both sides vanish.  (`B = 1` forces this case.) -/
theorem tetC2_T2 (_h0 : 0 ≤ a3 ∧ 0 ≤ a4) (hab : a1 ≤ b1 ∧ a2 ≤ b1 ∧ a3 ≤ b2 ∧ a3 ≤ b3)
    (hβ : a4 + 1 ≤ b2) (hj : a4 + 1 ≤ b3) (hsum : a1 + a2 + a3 + a4 = b1 + b2 + b3)
    (hB : 1 ≤ a1 + a2 - b1) (h3a : k - a3 ≤ L) (h4a : k - a4 ≤ L)
    (h2 : b2 - k + 1 ≤ L) (h3 : b3 - k + 1 ≤ L) (hLB : a1 + a2 - b1 ≤ L) :
    tetC2 v a1 a2 a3 a4 b1 b2 b3 * tetL v (a1 - 1) (a2 - 1) a3 a4 b1 (b2 - 1) (b3 - 1) (k - 1)
      = -(qn v (b1 - a1 + 1) * qn v (b1 - a2 + 1) * qn v (k - a3) * qn v (k - a4) * qn v (b2 - k + 1)
        * qn v (b3 - k + 1)) * tetEnvP v a1 a2 a3 a4 b1 b2 b3 * tetEnvS v a1 a2 a3 a4 b1 b2 b3 k := by
  by_cases hdeg : b2 = a3 ∨ b3 = a3
  · have hc : tetC2 v a1 a2 a3 a4 b1 b2 b3 = 0 := by
      unfold tetC2
      rcases hdeg with h | h
      · rw [show b2 - a3 = 0 by omega, qn_zero]; simp
      · rw [show b3 - a3 = 0 by omega, qn_zero]; simp
    rw [hc, zero_mul]
    unfold tetEnvS
    rcases lt_trichotomy k a3 with hk4 | hk4 | hk4
    · rw [rf_of_neg v (show k - a3 < 0 by omega)]; ring
    · rw [show k - a3 = 0 by omega, qn_zero]; ring
    · rcases hdeg with h | h
      · rcases eq_or_lt_of_le (show a3 + 1 ≤ k by omega) with hk5 | hk5
        · rw [show b2 - k + 1 = 0 by omega, qn_zero]; ring
        · rw [rf_of_neg v (show b2 - k + 1 < 0 by omega)]; ring
      · rcases eq_or_lt_of_le (show a3 + 1 ≤ k by omega) with hk5 | hk5
        · rw [show b3 - k + 1 = 0 by omega, qn_zero]; ring
        · rw [rf_of_neg v (show b3 - k + 1 < 0 by omega)]; ring
  · have hB2 : 2 ≤ a1 + a2 - b1 := by omega
    unfold tetL
    rw [tetK_T2_eq hg h3a h4a h2 h3, ← mul_assoc,
      tetC2_P2 ⟨by omega, by omega⟩ (by omega) (by omega) (qn_ne hg _ (by omega) hLB)
        (qn_ne hg _ (by omega) (by omega)) hg hLB]
    ring

theorem tetG_succ_eq (hβ : a4 + 1 ≤ b2) (hj : a4 + 1 ≤ b3) (hk : 0 ≤ k) (h1 : b1 - k + 1 ≤ L)
    (h2 : b2 - k + 1 ≤ L) (h3 : b3 - k + 1 ≤ L) (hβL : b2 - a4 ≤ L) (hjL : b3 - a4 ≤ L) :
    tetG v a1 a2 a3 a4 b1 b2 b3 (k + 1)
      = qn v (b2 - k) * qn v (b3 - k) * qn v (k + 1) * qn v (b1 - k + 1) * qn v (b2 - k + 1) * qn v (b3 - k + 1)
        * tetEnvP v a1 a2 a3 a4 b1 b2 b3 * tetEnvS v a1 a2 a3 a4 b1 b2 b3 k := by
  unfold tetG tetL
  rw [show k + 1 - 1 = k by ring, tetP_eq hβ hj, tetK_eq hg hk h1 h2 h3,
    qn_congr v (show b2 - (k + 1) + 1 = b2 - k by ring), qn_congr v (show b3 - (k + 1) + 1 = b3 - k by ring),
    div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (qn_ne hg _ (by omega) hβL) (qn_ne hg _ (by omega) hjL))]
  ring

theorem tetG_eq (hβ : a4 + 1 ≤ b2) (hj : a4 + 1 ≤ b3)
    (hkL : k - a1 ≤ L ∧ k - a2 ≤ L ∧ k - a3 ≤ L ∧ k - a4 ≤ L) (hβL : b2 - a4 ≤ L) (hjL : b3 - a4 ≤ L) :
    tetG v a1 a2 a3 a4 b1 b2 b3 k
      = -(qn v (b2 - k + 1) * qn v (b3 - k + 1) * qn v (k - a1) * qn v (k - a2) * qn v (k - a3) * qn v (k - a4))
        * tetEnvP v a1 a2 a3 a4 b1 b2 b3 * tetEnvS v a1 a2 a3 a4 b1 b2 b3 k := by
  unfold tetG tetL
  rw [tetP_eq hβ hj, tetK_pred_eq hg hkL,
    div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (qn_ne hg _ (by omega) hβL) (qn_ne hg _ (by omega) hjL))]
  ring

end Terms

/-! ### E3: the pointwise certificate -/

theorem qn_to_Q {v : K} {m : ℤ} {z : K} (h : v ^ m = z) : qn v m = Q v z := by
  rw [qn_eq_Q, h]

/-- **E3, the certificate step**: `L(k) - c1 T1(k-1) - c2 T2(k-1) = G(k+1) - G(k)` for every `k ∈ ℤ`.
(`1 ≤ B` suffices; at `B = 1` the hypotheses force `b2 = b3 = a3`, so `c2 = 0` and `T2 = 0`.)
Genericity is support-restricted: only `b_j - a_i + 1 ≤ L` and the three edges `B, D, E ≤ L` are needed, since
outside `max a ≤ k ≤ b1 + 1` every term vanishes. -/
theorem tet_cert_step (v : K) (hv : v ≠ 0) {L : ℕ} (hg : Generic v L) (a1 a2 a3 a4 b1 b2 b3 k : ℤ)
    (hsum : a1 + a2 + a3 + a4 = b1 + b2 + b3) (hj : a4 + 1 ≤ b3) (hβ : a4 + 1 ≤ b2) (hB : 1 ≤ a1 + a2 - b1)
    (hab : ∀ x ∈ [a1, a2, a3, a4], ∀ y ∈ [b1, b2, b3], x ≤ y) (h0 : ∀ x ∈ [a1, a2, a3, a4], 0 ≤ x)
    (hL : ∀ x ∈ [a1, a2, a3, a4], ∀ y ∈ [b1, b2, b3], y - x + 1 ≤ L)
    (hLe : a1 + a2 - b1 ≤ L ∧ a2 + a3 - b3 ≤ L ∧ a1 + a3 - b2 ≤ L) :
    tetL v a1 a2 a3 a4 b1 b2 b3 k
        - tetC1 v a1 a2 a3 a4 b1 b2 b3 * tetL v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1) (k - 1)
        - tetC2 v a1 a2 a3 a4 b1 b2 b3 * tetL v (a1 - 1) (a2 - 1) a3 a4 b1 (b2 - 1) (b3 - 1) (k - 1)
      = tetG v a1 a2 a3 a4 b1 b2 b3 (k + 1) - tetG v a1 a2 a3 a4 b1 b2 b3 k := by
  have h03 := h0 a3 (by simp); have h04 := h0 a4 (by simp)
  have h11 := hab a1 (by simp) b1 (by simp); have h21 := hab a2 (by simp) b1 (by simp)
  have h41 := hab a4 (by simp) b1 (by simp); have h32 := hab a3 (by simp) b2 (by simp)
  have h33 := hab a3 (by simp) b3 (by simp)
  have l11 := hL a1 (by simp) b1 (by simp); have l21 := hL a2 (by simp) b1 (by simp)
  have l31 := hL a3 (by simp) b1 (by simp); have l41 := hL a4 (by simp) b1 (by simp)
  have l42 := hL a4 (by simp) b2 (by simp); have l43 := hL a4 (by simp) b3 (by simp)
  obtain ⟨hLB, hLD, hLE⟩ := hLe
  rcases lt_or_ge k a1 with hk | hk1
  · unfold tetG tetL tetK
    rw [rf_of_neg v (show k - a1 < 0 by omega), rf_of_neg v (show k - 1 - (a1 - 1) < 0 by omega),
      rf_of_neg v (show k + 1 - 1 - a1 < 0 by omega), rf_of_neg v (show k - 1 - a1 < 0 by omega)]
    ring
  rcases lt_or_ge k a2 with hk | hk2
  · unfold tetG tetL tetK
    rw [rf_of_neg v (show k - a2 < 0 by omega), rf_of_neg v (show k - 1 - (a2 - 1) < 0 by omega),
      rf_of_neg v (show k + 1 - 1 - a2 < 0 by omega), rf_of_neg v (show k - 1 - a2 < 0 by omega)]
    ring
  rcases lt_or_ge k a3 with hk | hk3
  · unfold tetG tetL tetK
    rw [rf_of_neg v (show k - a3 < 0 by omega), rf_of_neg v (show k - 1 - (a3 - 1) < 0 by omega),
      rf_of_neg v (show k + 1 - 1 - a3 < 0 by omega), rf_of_neg v (show k - 1 - a3 < 0 by omega)]
    ring
  rcases lt_or_ge k a4 with hk | hk4
  · unfold tetG tetL tetK
    rw [rf_of_neg v (show k - a4 < 0 by omega), rf_of_neg v (show k - 1 - a4 < 0 by omega),
      rf_of_neg v (show k + 1 - 1 - a4 < 0 by omega)]
    ring
  rcases lt_or_ge (b1 + 1) k with hk' | hk'
  · unfold tetG tetL tetK
    rw [rf_of_neg v (show b1 - k < 0 by omega), rf_of_neg v (show b1 - 1 - (k - 1) < 0 by omega),
      rf_of_neg v (show b1 - (k - 1) < 0 by omega), rf_of_neg v (show b1 - (k + 1 - 1) < 0 by omega)]
    ring
  have hk : 0 ≤ k := by omega
  have hB1 : b1 - k + 1 ≤ L := by omega
  have hB2 : b2 - k + 1 ≤ L := by omega
  have hB3 : b3 - k + 1 ≤ L := by omega
  have hka : k - a1 ≤ L ∧ k - a2 ≤ L ∧ k - a3 ≤ L ∧ k - a4 ≤ L := ⟨by omega, by omega, by omega, by omega⟩
  rw [tetC1_T1 hg h41 hka.2.2.2 hB1 hB2 hB3 (qn_ne hg _ (by omega) hLD) (qn_ne hg _ (by omega) hLE)
      hLB hLD hLE,
    tetC2_T2 hg ⟨h03, h04⟩ ⟨h11, h21, h32, h33⟩ hβ hj hsum hB hka.2.2.1 hka.2.2.2 hB2 hB3 hLB,
    tetG_succ_eq hg hβ hj hk hB1 hB2 hB3 (by omega) (by omega),
    tetG_eq hg hβ hj hka (by omega) (by omega)]
  unfold tetL
  rw [tetP_eq hβ hj, tetK_eq hg hk hB1 hB2 hB3]
  have key : qn v (b2 - a4) * qn v (b3 - a4) * qn v (k + 1) * qn v (b1 - k + 1)
        - qn v (a3 + 1) * qn v (a1 + a2 - b1) * qn v (k - a4) * qn v (b1 - k + 1)
        + qn v (b1 - a1 + 1) * qn v (b1 - a2 + 1) * qn v (k - a3) * qn v (k - a4)
      = qn v (b2 - k) * qn v (b3 - k) * qn v (k + 1) * qn v (b1 - k + 1)
        + qn v (k - a1) * qn v (k - a2) * qn v (k - a3) * qn v (k - a4) := by
    obtain rfl : b3 = a1 + a2 + a3 + a4 - b1 - b2 := by omega
    have hz : ∀ m : ℤ, v ^ m ≠ 0 := fun m => zpow_ne_zero m hv
    rw [qn_to_Q (z := v ^ b2 / v ^ a4) (by rw [zpow_sub₀ hv]),
      qn_to_Q (m := a1 + a2 + a3 + a4 - b1 - b2 - a4)
        (z := v ^ a1 * v ^ a2 * v ^ a3 * v ^ a4 / (v ^ b1 * v ^ b2) / v ^ a4)
        (by simp only [zpow_add₀ hv, zpow_sub₀ hv]; field_simp),
      qn_to_Q (z := v * v ^ k) (by rw [zpow_add₀ hv, zpow_one]; ring),
      qn_to_Q (m := b1 - k + 1) (z := v * v ^ b1 / v ^ k) (by rw [zpow_add₀ hv, zpow_sub₀ hv, zpow_one]; ring),
      qn_to_Q (m := a3 + 1) (z := v * v ^ a3) (by rw [zpow_add₀ hv, zpow_one]; ring),
      qn_to_Q (m := a1 + a2 - b1) (z := v ^ a1 * v ^ a2 / v ^ b1) (by rw [zpow_sub₀ hv, zpow_add₀ hv]),
      qn_to_Q (m := k - a4) (z := v ^ k / v ^ a4) (by rw [zpow_sub₀ hv]),
      qn_to_Q (m := b1 - a1 + 1) (z := v * v ^ b1 / v ^ a1) (by rw [zpow_add₀ hv, zpow_sub₀ hv, zpow_one]; ring),
      qn_to_Q (m := b1 - a2 + 1) (z := v * v ^ b1 / v ^ a2) (by rw [zpow_add₀ hv, zpow_sub₀ hv, zpow_one]; ring),
      qn_to_Q (m := k - a3) (z := v ^ k / v ^ a3) (by rw [zpow_sub₀ hv]),
      qn_to_Q (m := b2 - k) (z := v ^ b2 / v ^ k) (by rw [zpow_sub₀ hv]),
      qn_to_Q (m := a1 + a2 + a3 + a4 - b1 - b2 - k)
        (z := v ^ a1 * v ^ a2 * v ^ a3 * v ^ a4 / (v ^ b1 * v ^ b2) / v ^ k)
        (by simp only [zpow_add₀ hv, zpow_sub₀ hv]; field_simp),
      qn_to_Q (m := k - a1) (z := v ^ k / v ^ a1) (by rw [zpow_sub₀ hv]),
      qn_to_Q (m := k - a2) (z := v ^ k / v ^ a2) (by rw [zpow_sub₀ hv])]
    exact tet_scalar v (v ^ k) (v ^ a1) (v ^ a2) (v ^ a3) (v ^ a4) (v ^ b1) (v ^ b2) hv (hz k) (hz a1) (hz a2)
      (hz a3) (hz a4) (hz b1) (hz b2)
  linear_combination (qn v (b2 - k + 1) * qn v (b3 - k + 1) * tetEnvP v a1 a2 a3 a4 b1 b2 b3
    * tetEnvS v a1 a2 a3 a4 b1 b2 b3 k) * key

/-! ### E4: telescoping -/

/-- A sum over `range n` of a function vanishing from `c` on is its sum over `range c`. -/
theorem sum_range_of_vanish (f : ℕ → K) {c n : ℕ} (hc : c ≤ n) (hf : ∀ j, c ≤ j → f j = 0) :
    ∑ j ∈ Finset.range n, f j = ∑ j ∈ Finset.range c, f j := by
  induction n, hc using Nat.le_induction with
  | base => rfl
  | succ n hcn ih => rw [Finset.sum_range_succ, ih, hf n hcn, add_zero]

/-- Shifting the summation index by one, when the summand vanishes at `-1`. -/
theorem sum_range_pred (f : ℤ → K) (hf : f (-1) = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f ((k : ℤ) - 1) = ∑ k ∈ Finset.range n, f (k : ℤ) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_sub, hf, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1; push_cast; ring

/-- `tetK` vanishes past `b1`. -/
theorem tetK_eq_zero_of_gt {a1 a2 a3 a4 b1 b2 b3 k : ℤ} (hk : b1 < k) : tetK v a1 a2 a3 a4 b1 b2 b3 k = 0 := by
  unfold tetK; rw [rf_of_neg v (show b1 - k < 0 by omega)]; ring

/-- `tetK` vanishes below `a4`. -/
theorem tetK_eq_zero_of_lt {a1 a2 a3 a4 b1 b2 b3 k : ℤ} (hk : k < a4) : tetK v a1 a2 a3 a4 b1 b2 b3 k = 0 := by
  unfold tetK; rw [rf_of_neg v (show k - a4 < 0 by omega)]; ring

/-- The sum of `tetZ`, cut at any length past `b1`. -/
theorem tetZ_sum_eq {a1 a2 a3 a4 b1 b2 b3 : ℤ} (n : ℕ) (hb : b1 + 1 ≤ b1 + b2 + b3 + 1) (h0 : 0 ≤ b1)
    (hn : b1 + 1 ≤ n) :
    ∑ k ∈ Finset.range n, tetK v a1 a2 a3 a4 b1 b2 b3 k
      = ∑ k ∈ Finset.range ((b1 + b2 + b3).toNat + 1), tetK v a1 a2 a3 a4 b1 b2 b3 k := by
  rw [sum_range_of_vanish (fun k : ℕ => tetK v a1 a2 a3 a4 b1 b2 b3 (k : ℤ)) (c := b1.toNat + 1) (by omega)
      (fun j hj => tetK_eq_zero_of_gt v (by omega)),
    sum_range_of_vanish (fun k : ℕ => tetK v a1 a2 a3 a4 b1 b2 b3 (k : ℤ)) (c := b1.toNat + 1) (n := (b1 + b2 + b3).toNat + 1) (by omega)
      (fun j hj => tetK_eq_zero_of_gt v (by omega))]

/-- `y = 0`: at `b1 = a4` the first shifted tetrahedron vanishes termwise. -/
theorem tetZ_T1_zero {a1 a2 a3 a4 b1 b2 b3 : ℤ} (h : b1 = a4) :
    tetZ v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1) = 0 := by
  unfold tetZ
  rw [Finset.sum_eq_zero fun k _ => ?_, mul_zero]
  rcases lt_or_ge (k : ℤ) a4 with hk | hk
  · exact tetK_eq_zero_of_lt v hk
  · exact tetK_eq_zero_of_gt v (by omega)

/-- **E4, the recursion of the Kauffman–Lins tetrahedron**, by telescoping `tet_cert_step`:
`tetZ(a; b) = c1 · tetZ(a1-1, a2-1, a3-1, a4; b1-1, b2-1, b3-1) + c2 · tetZ(a1-1, a2-1, a3, a4; b1, b2-1, b3-1)`,
under the support-restricted genericity of `tet_cert_step` (`tetZ_rec_total`: the cruder `b1 + b2 + b3 + 2 ≤ L`). -/
theorem tetZ_rec (v : K) (hv : v ≠ 0) {L : ℕ} (hg : Generic v L) (a1 a2 a3 a4 b1 b2 b3 : ℤ)
    (hsum : a1 + a2 + a3 + a4 = b1 + b2 + b3) (hj : a4 + 1 ≤ b3) (hβ : a4 + 1 ≤ b2) (hB : 1 ≤ a1 + a2 - b1)
    (hab : ∀ x ∈ [a1, a2, a3, a4], ∀ y ∈ [b1, b2, b3], x ≤ y) (h0 : ∀ x ∈ [a1, a2, a3, a4], 0 ≤ x)
    (hL : ∀ x ∈ [a1, a2, a3, a4], ∀ y ∈ [b1, b2, b3], y - x + 1 ≤ L)
    (hLe : a1 + a2 - b1 ≤ L ∧ a2 + a3 - b3 ≤ L ∧ a1 + a3 - b2 ≤ L) :
    tetZ v a1 a2 a3 a4 b1 b2 b3
      = tetC1 v a1 a2 a3 a4 b1 b2 b3 * tetZ v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1)
        + tetC2 v a1 a2 a3 a4 b1 b2 b3 * tetZ v (a1 - 1) (a2 - 1) a3 a4 b1 (b2 - 1) (b3 - 1) := by
  have h04 := h0 a4 (by simp)
  have h11 := hab a1 (by simp) b1 (by simp); have h21 := hab a2 (by simp) b1 (by simp)
  set M := (b1 + b2 + b3).toNat with hM
  have hLs : ∑ k ∈ Finset.range (M + 1 + 1), tetL v a1 a2 a3 a4 b1 b2 b3 (k : ℤ) = tetZ v a1 a2 a3 a4 b1 b2 b3 := by
    unfold tetL tetZ
    rw [← Finset.mul_sum, tetZ_sum_eq v _ (by omega) (by omega) (by omega)]
  have hT1 : ∑ k ∈ Finset.range (M + 1 + 1), tetL v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1) ((k : ℤ) - 1)
      = tetZ v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1) := by
    unfold tetL tetZ
    rw [← Finset.mul_sum, sum_range_pred (fun k => tetK v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1) k)
        (tetK_eq_zero_of_lt v (by omega)), tetZ_sum_eq v _ (by omega) (by omega) (by omega)]
  have hT2 : ∑ k ∈ Finset.range (M + 1 + 1), tetL v (a1 - 1) (a2 - 1) a3 a4 b1 (b2 - 1) (b3 - 1) ((k : ℤ) - 1)
      = tetZ v (a1 - 1) (a2 - 1) a3 a4 b1 (b2 - 1) (b3 - 1) := by
    unfold tetL tetZ
    rw [← Finset.mul_sum, sum_range_pred (fun k => tetK v (a1 - 1) (a2 - 1) a3 a4 b1 (b2 - 1) (b3 - 1) k)
        (tetK_eq_zero_of_lt v (by omega)), tetZ_sum_eq v _ (by omega) (by omega) (by omega)]
  have hG : ∀ k : ℤ, (k ≤ 0 ∨ b1 + 2 ≤ k) → tetG v a1 a2 a3 a4 b1 b2 b3 k = 0 := by
    intro k hk
    unfold tetG tetL
    rcases hk with hk | hk
    · rw [tetK_eq_zero_of_lt v (show k - 1 < a4 by omega)]; ring
    · rw [tetK_eq_zero_of_gt v (show b1 < k - 1 by omega)]; ring
  have htel : ∑ k ∈ Finset.range (M + 1 + 1), (tetL v a1 a2 a3 a4 b1 b2 b3 (k : ℤ)
      - tetC1 v a1 a2 a3 a4 b1 b2 b3 * tetL v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1) ((k : ℤ) - 1)
      - tetC2 v a1 a2 a3 a4 b1 b2 b3 * tetL v (a1 - 1) (a2 - 1) a3 a4 b1 (b2 - 1) (b3 - 1) ((k : ℤ) - 1)) = 0 := by
    rw [Finset.sum_congr rfl fun (k : ℕ) _ =>
      tet_cert_step v hv hg a1 a2 a3 a4 b1 b2 b3 (k : ℤ) hsum hj hβ hB hab h0 hL hLe]
    have := Finset.sum_range_sub (fun k : ℕ => tetG v a1 a2 a3 a4 b1 b2 b3 (k : ℤ)) (M + 1 + 1)
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [this, hG _ (Or.inr (by omega)), hG _ (Or.inl (by simp)), sub_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hLs, hT1, hT2] at htel
  linear_combination htel

/-- `tetZ_rec` with the single genericity bound `b1 + b2 + b3 + 2 ≤ L`. -/
theorem tetZ_rec_total (v : K) (hv : v ≠ 0) {L : ℕ} (hg : Generic v L) (a1 a2 a3 a4 b1 b2 b3 : ℤ)
    (hsum : a1 + a2 + a3 + a4 = b1 + b2 + b3) (hj : a4 + 1 ≤ b3) (hβ : a4 + 1 ≤ b2) (hB : 1 ≤ a1 + a2 - b1)
    (hab : ∀ x ∈ [a1, a2, a3, a4], ∀ y ∈ [b1, b2, b3], x ≤ y) (h0 : ∀ x ∈ [a1, a2, a3, a4], 0 ≤ x)
    (hL : b1 + b2 + b3 + 2 ≤ L) :
    tetZ v a1 a2 a3 a4 b1 b2 b3
      = tetC1 v a1 a2 a3 a4 b1 b2 b3 * tetZ v (a1 - 1) (a2 - 1) (a3 - 1) a4 (b1 - 1) (b2 - 1) (b3 - 1)
        + tetC2 v a1 a2 a3 a4 b1 b2 b3 * tetZ v (a1 - 1) (a2 - 1) a3 a4 b1 (b2 - 1) (b3 - 1) := by
  have h01 := h0 a1 (by simp); have h02 := h0 a2 (by simp); have h03 := h0 a3 (by simp)
  have h04 := h0 a4 (by simp)
  have h11 := hab a1 (by simp) b1 (by simp); have h22 := hab a2 (by simp) b2 (by simp)
  have h33 := hab a3 (by simp) b3 (by simp)
  refine tetZ_rec v hv hg a1 a2 a3 a4 b1 b2 b3 hsum hj hβ hB hab h0 ?_ ⟨by omega, by omega, by omega⟩
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega

end QSeries
end JonesRec

#print axioms JonesRec.QSeries.tet_scalar
#print axioms JonesRec.QSeries.tet_cert_step
#print axioms JonesRec.QSeries.tetZ_rec
#print axioms JonesRec.QSeries.tetZ_rec_total
#print axioms JonesRec.QSeries.tetZ_T1_zero
