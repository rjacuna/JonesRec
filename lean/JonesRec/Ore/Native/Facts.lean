import JonesRec.Ore.Native.IrrQ
import JonesRec.Ore.Native.Phi0Div

/-!
# `SysFacts` of a system record from two computable checks

`Sys/System.lean`'s certificate theorem `no_rightFactor_of_system` takes `SysFacts c r`: the irreducibility over `ℚ`
of every canonical orbit polynomial, and the window divisibility `π_a^{∑ ord p_n} ∣ Φ₀` of every orbit.  Both are
decidable here, on the orbit list alone (so one check serves every record of the same operator):

* `IrrOK os cert`: for every orbit, with its certificate `(p, D)` (`cert` aligned with `os`), `p` is prime and
  `IrrQOK p can D` (Rabin's test mod `p` of `D^e can(x / D)`, `JonesRec/Ore/Native/IrrQ.lean`);
* `DivsOK g n r os`: `g ≠ 0`, and for every orbit the canonical polynomial is monic and `DivOK` holds
  (`Φ₀` modulo `π_a^s` is zero, `JonesRec/Ore/Native/Phi0Div.lean`).

**Headlines** (namespace `JonesRec.Ore.Native`): `IrrOK`, `DivsOK` (decidable), **`sysFacts_of_ok`**.

No `native_decide` here.
-/

namespace JonesRec.Ore.Native

open Polynomial JonesRec.Ore JonesRec.Ore.Sys JonesRec.Ore.DCurv

/-- The irreducibility certificates of an orbit list: one `(p, D)` per orbit, in order. -/
def IrrOK (os : List OrbitRec) (cert : List (ℕ × ℕ)) : Prop :=
  os.length ≤ cert.length ∧ ∀ oc ∈ os.zip cert, oc.2.1.Prime ∧ IrrQOK oc.2.1 oc.1.can oc.2.2

instance (os : List OrbitRec) (cert : List (ℕ × ℕ)) : Decidable (IrrOK os cert) := by
  unfold IrrOK; infer_instance

/-- The window checks of an orbit list, for the operator with coefficient lists `r 0, …, r n` and `σ(x) = g x`. -/
def DivsOK (g : ℤ) (n : ℕ) (r : ℕ → List ℤ) (os : List OrbitRec) : Prop :=
  (g : ℚ) ≠ 0 ∧ ∀ O ∈ os, O.can.getD (O.can.length - 1) 0 = 1 ∧
    DivOK g r n O.can O.a (∑ t ∈ Finset.range (O.b - O.a + 1).toNat, O.ordpn (O.a + t)) (O.b - O.a + 1).toNat

instance (g : ℤ) (n : ℕ) (r : ℕ → List ℤ) (os : List OrbitRec) : Decidable (DivsOK g n r os) := by
  unfold DivsOK; infer_instance

theorem irr_of_irrOK {os : List OrbitRec} {cert : List (ℕ × ℕ)} (h : IrrOK os cert) :
    ∀ O ∈ os, Irreducible (polyQ O.can) := by
  intro O hO
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hO
  have hlen := h.1
  have hmem : (os[i], cert[i]'(by omega)) ∈ os.zip cert := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
  obtain ⟨hp, hirr⟩ := h.2 _ hmem
  haveI : Fact (cert[i]'(by omega)).1.Prime := ⟨hp⟩
  exact irreducible_polyQ_of_irrQOK hirr

/-- **`SysFacts` from the two checks.** -/
theorem sysFacts_of_ok (c : SysCert) (r : ℕ → List ℤ) (cert : List (ℕ × ℕ)) (hirr : IrrOK c.orbits cert)
    (hdiv : DivsOK c.g c.n r c.orbits) : SysFacts c r := by
  refine ⟨irr_of_irrOK hirr, fun o i j => ?_⟩
  obtain ⟨hlc, hok⟩ := hdiv.2 _ (List.get_mem _ _)
  exact dvd_Phi0_of_divOK hdiv.1 hlc hok i j

end JonesRec.Ore.Native
