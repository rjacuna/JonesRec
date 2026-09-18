import JonesRec.SixJ

/-!
# The 6j inverse relation from the local moves

`JonesRec/SixJ.lean` proves the identity from two hypotheses: that each fusion basis is orthogonal for the network
pairing, with given squared norms, and that the recoupling matrix changes one basis into the other.  The first of
those was posited with the norms written in.  Here it is pushed down one level: the norms are **computed** from the
two local moves of the Kauffman–Lins calculus, so nothing about `θ` or `Δ` has to be assumed in the shape the engine
happens to use.

Assumed (published, KL ch. 9), and still not rebuilt:

* **the bubble move** — gluing two trivalent vertices `(a,b;c)` and `(a,b;c')` along their `a` and `b` edges gives
  zero unless `c = c'`, and then `θ a b c / Δ c` times the identity edge;
* **the theta net** — closing a glued pair of `(a,b;c)` vertices evaluates to `θ a b c`;
* **the recoupling theorem** — one fusion tree expanded in the other, with the 6j matrix.

Derived here: that the pairing of two trees, obtained by applying those moves in order, is orthogonal with squared
norms `θ(x,n,y) θ(y,n,z) / Δ y` and `θ(x,e,z) θ(n,n,e) / Δ e` — and hence the engine's inverse relation, for every
colour and every pair of labels.
-/

namespace JonesRec
namespace KL

open Finset

variable {K Lab V Y E : Type*} [CommRing K] [DecidableEq Lab] [AddCommGroup V] [Module K V]
variable [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- The Kauffman–Lins data behind one recoupling: two families of trees between the outer labels `x` and `z` through
three colour-`n` strands, paired by gluing and closing.  The two `pairY` / `pairE` fields say that the pairing is what
the local moves give: bubble the inner pair of vertices, then close the rest into a theta net. -/
structure Pairing (K Lab V Y E : Type*) [CommRing K] [DecidableEq Lab] [AddCommGroup V] [Module K V]
    [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] where
  /-- The theta net of an admissible triple. -/
  θ : Lab → Lab → Lab → K
  /-- The inverse loop value; `Δ c` is a unit in the Kauffman–Lins calculus. -/
  Δinv : Lab → K
  /-- The left outer label. -/
  x : Lab
  /-- The colour of the strands. -/
  n : Lab
  /-- The right outer label. -/
  z : Lab
  /-- The middle label of a `y`-tree. -/
  yl : Y → Lab
  /-- The channel of an `e`-tree. -/
  el : E → Lab
  yl_inj : Function.Injective yl
  el_inj : Function.Injective el
  /-- Gluing two trees along their boundary and evaluating. -/
  pair : V →ₗ[K] V →ₗ[K] K
  vY : Y → V
  vE : E → V
  /-- The recoupling coefficients. -/
  F : Y → E → K
  /-- Bubble the `(n, z)` vertices, then close the `(x, n)` pair into a theta net. -/
  pairY : ∀ y y', pair (vY y) (vY y')
      = (if yl y = yl y' then θ n z (yl y) * Δinv (yl y) else 0) * θ x n (yl y)
  /-- Bubble the `(n, n)` vertices, then close the `(x, ·, z)` pair into a theta net. -/
  pairE : ∀ e e', pair (vE e) (vE e')
      = (if el e = el e' then θ n n (el e) * Δinv (el e) else 0) * θ x (el e) z
  /-- The recoupling theorem. -/
  expand : ∀ y, vY y = ∑ e, F y e • vE e

variable (d : Pairing K Lab V Y E)

/-- The squared norm of a `y`-tree, as the moves give it: `θ(x,n,y) * θ(y,n,z) / Δ y`. -/
def normY (y : Y) : K := d.θ d.x d.n (d.yl y) * (d.θ d.n d.z (d.yl y) * d.Δinv (d.yl y))

/-- The squared norm of an `e`-tree: `θ(x,e,z) * θ(n,n,e) / Δ e` -- the weight the engine calls `w`. -/
def normE (e : E) : K := d.θ d.n d.n (d.el e) * d.Δinv (d.el e) * d.θ d.x (d.el e) d.z

theorem orth_Y (y y' : Y) : d.pair (d.vY y) (d.vY y') = if y = y' then normY d y else 0 := by
  rw [d.pairY y y']
  by_cases h : y = y'
  · subst h
    rw [if_pos rfl, if_pos rfl, normY]
    ring
  · have hne : d.yl y ≠ d.yl y' := fun hy => h (d.yl_inj hy)
    rw [if_neg hne, if_neg h, zero_mul]

theorem orth_E (e e' : E) : d.pair (d.vE e) (d.vE e') = if e = e' then normE d e else 0 := by
  rw [d.pairE e e']
  by_cases h : e = e'
  · subst h
    rw [if_pos rfl, if_pos rfl, normE]
  · have hne : d.el e ≠ d.el e' := fun he => h (d.el_inj he)
    rw [if_neg hne, if_neg h, zero_mul]

/-- The local moves give exactly the data `JonesRec.Recoupling` asks for. -/
def toRecoupling : Recoupling K V Y E where
  pair := d.pair
  vY := d.vY
  vE := d.vE
  normY := normY d
  normE := normE d
  F := d.F
  orthY := orth_Y d
  orthE := orth_E d
  expand := d.expand

/-- **The engine's identity, from the local moves.**  With `w e = θ(n,n,e) θ(x,e,z) / Δ e` the weight of the
`e`-channel, the recoupling matrix satisfies `∑ e, F y e * w e * F y' e = δ y y' * θ(x,n,y) θ(y,n,z) / Δ y`,
for every colour and every pair of labels. -/
theorem sixj_inverse_of_moves (y y' : Y) :
    ∑ e, d.F y e * (d.θ d.n d.n (d.el e) * d.Δinv (d.el e) * d.θ d.x (d.el e) d.z) * d.F y' e
      = if y = y' then d.θ d.x d.n (d.yl y) * (d.θ d.n d.z (d.yl y) * d.Δinv (d.yl y)) else 0 :=
  sixj_orthogonality (toRecoupling d) y y'

/-- The same in the shape `σ₂` uses, with `D y = Δ y / (θ(x,n,y) θ(y,n,z))` the reciprocal weight. -/
theorem sixj_inverse_of_moves' (D : Y → K) (hD : ∀ y, normY d y * D y = 1) (y y' : Y) :
    (∑ e, d.F y e * (d.θ d.n d.n (d.el e) * d.Δinv (d.el e) * d.θ d.x (d.el e) d.z) * d.F y' e) * D y'
      = if y = y' then 1 else 0 :=
  sixj_inverse (toRecoupling d) D hD y y'

end KL
end JonesRec

-- No `sorry`: these print only Lean's three standard axioms.
#print axioms JonesRec.KL.orth_Y
#print axioms JonesRec.KL.orth_E
#print axioms JonesRec.KL.sixj_inverse_of_moves
#print axioms JonesRec.KL.sixj_inverse_of_moves'
