import JonesRec.SixJFormula
import JonesRec.TL.Kappa

/-!
# Facts about the engine's closed forms used by the `KL.Moves` assembly

Scalar identities about `Engine.theta`, `Engine.tet` and `Engine.channels`, with no diagrams in them:

* `engine_theta_swap12`, `engine_theta_cyc`: the theta net is symmetric in its three labels (together with
  `Table.engine_theta_swap`, the swap of the last two);
* `Engine.tet_rot`: a rotation of the tetrahedron, carrying the faces `(a,d,e), (b,c,e), (a,b,f), (c,d,f)` to
  themselves; it turns the network `pair(vY y, vE e)` into the table's `Engine.tet A n j y n n e`;
* `channels_nodup`, `mem_channels_of`: the channel list has no repetitions, and the admissibility conditions put a
  label in it (the converse is `Table.mem_channels`);
* `engine_theta_ne_zero`: the theta net at an admissible triple is nonzero when the quantum integers up to
  `(a + b + c) / 2 + 1` are.
-/

namespace JonesRec
variable {K : Type*} [Field K]

theorem engine_theta_swap12 (A : K) (a b c : ℕ) : Engine.theta A a b c = Engine.theta A b a c := by
  simp only [Engine.theta]
  rw [Nat.add_comm b a, Nat.add_comm b c, Nat.add_comm a c]
  ring_nf

theorem engine_theta_cyc (A : K) (a b c : ℕ) : Engine.theta A a b c = Engine.theta A b c a := by
  rw [engine_theta_swap12, Table.engine_theta_swap]

theorem channels_nodup (n j : ℕ) : (Engine.channels n j).Nodup := by
  unfold Engine.channels
  exact (List.nodup_range.map (fun a b h => by simpa using h)).filter _

theorem mem_channels_of {c n j : ℕ} (hc : c % 2 = 0) (hcn : c ≤ 2 * n) (h1 : (c + n + j) % 2 = 0)
    (h2 : c ≤ n + j) (h3 : n ≤ c + j) (h4 : j ≤ c + n) : c ∈ Engine.channels n j := by
  unfold Engine.channels
  rw [List.mem_filter, List.mem_map]
  refine ⟨⟨c / 2, List.mem_range.2 (by omega), by omega⟩, ?_⟩
  rw [Engine.adm_iff]
  omega

theorem engine_theta_ne_zero (A : K) {L : ℕ} (hq : ∀ i, 1 ≤ i → i ≤ L → Engine.qint A i ≠ 0) {a b c : ℕ}
    (hadm : (a + b + c) % 2 = 0 ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b) (hL : (a + b + c) / 2 + 1 ≤ L) :
    Engine.theta A a b c ≠ 0 := by
  have hf := TLC.qfact_ne_zero_of A hq
  simp only [Engine.theta]
  apply div_ne_zero
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (hf _ (by omega))) (hf _ (by omega))) (hf _ (by omega))) (hf _ (by omega))
  · exact mul_ne_zero (mul_ne_zero (hf _ (by omega)) (hf _ (by omega))) (hf _ (by omega))

end JonesRec

namespace JonesRec.Engine
variable {K : Type*} [Field K]
/-- A rotation of the tetrahedron: faces `(a,d,e),(b,c,e),(a,b,f),(c,d,f)` are carried to themselves. -/
theorem tet_rot (A : K) (a b e c d f : ℕ) : tet A a b e c d f = tet A b e a d f c := by
  simp only [tet, List.foldl, List.map, List.prod_cons, List.prod_nil, mul_one]
  have h1 : (b + f + a) / 2 = (a + b + f) / 2 := by ring_nf
  have h2 : (e + d + a) / 2 = (a + d + e) / 2 := by ring_nf
  have h3 : (b + e + c) / 2 = (b + c + e) / 2 := by ring_nf
  have h4 : (d + f + c) / 2 = (c + d + f) / 2 := by ring_nf
  have h5 : (e + f + a + c) / 2 = (a + c + e + f) / 2 := by ring_nf
  have h6 : (b + d + a + c) / 2 = (a + b + c + d) / 2 := by ring_nf
  have h7 : (b + e + d + f) / 2 = (b + d + e + f) / 2 := by ring_nf
  rw [h1, h2, h3, h4, h5, h6, h7]
  generalize (a + d + e) / 2 = u0, (b + c + e) / 2 = u1, (a + b + f) / 2 = u2, (c + d + f) / 2 = u3
  generalize (b + d + e + f) / 2 = v0, (a + c + e + f) / 2 = v1, (a + b + c + d) / 2 = v2
  have hm : max (max (max (max 0 u2) u0) u1) u3 = max (max (max (max 0 u0) u1) u2) u3 := by
    simp only [max_comm, max_left_comm]
  have hM : min (min (min v0 v1) v2) v0 = min (min (min v2 v0) v1) v2 := by
    clear h1 h2 h3 h4 h5 h6 h7 hm; omega
  rw [hm, hM]
  generalize max (max (max (max 0 u0) u1) u2) u3 = m
  generalize min (min (min v2 v0) v1) v2 = M
  congr 1
  · ring
  · congr 2; funext t; ring
end JonesRec.Engine

#print axioms JonesRec.engine_theta_swap12
#print axioms JonesRec.engine_theta_cyc
#print axioms JonesRec.channels_nodup
#print axioms JonesRec.mem_channels_of
#print axioms JonesRec.engine_theta_ne_zero
#print axioms JonesRec.Engine.tet_rot
