import JonesRec.Character.RileyFamilyCharacters

/-!
# Character algebras and epimorphisms

The character algebra here is the algebra of trace functions on all K-valued
SL(2) representations. A surjection of groups gives a surjection of these
algebras, hence a closed immersion of their affine spectra. This construction
is reduced by definition; it makes no assertion about scheme nilpotents.
-/
namespace JonesRec.Character
open Riley

abbrev SLRepresentation (G K : Type*) [Group G] [Field K] := G →* SL2 K

def character {G K : Type*} [Group G] [Field K] (ρ : SLRepresentation G K) : G → K :=
  fun g => Matrix.trace (ρ g : Mat K)

def traceFunction {G : Type*} (K : Type*) [Group G] [Field K] (g : G) :
    SLRepresentation G K → K := fun ρ => character ρ g

noncomputable def traceAlgebra (G K : Type*) [Group G] [Field K] :
    Subalgebra K (SLRepresentation G K → K) := Algebra.adjoin K (Set.range (traceFunction K))

abbrev CharacterRing (G K : Type*) [Group G] [Field K] := ↥(traceAlgebra G K)

def restrictFunctions {G H : Type*} (K : Type*) [Group G] [Group H] [Field K]
    (f : G →* H) : (SLRepresentation G K → K) →ₐ[K] (SLRepresentation H K → K) where
  toFun a := fun ρ => a (ρ.comp f)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem restrict_trace {G H K : Type*} [Group G] [Group H] [Field K]
    (f : G →* H) (g : G) : restrictFunctions K f (traceFunction K g) = traceFunction K (f g) := rfl

theorem traceAlgebra_map_le {G H : Type*} (K : Type*) [Group G] [Group H] [Field K]
    (f : G →* H) : (traceAlgebra G K).map (restrictFunctions K f) ≤ traceAlgebra H K := by
  rw [traceAlgebra, AlgHom.map_adjoin]
  apply Algebra.adjoin_le
  rintro _ ⟨_, ⟨g,rfl⟩,rfl⟩
  exact Algebra.subset_adjoin ⟨f g,rfl⟩

theorem traceAlgebra_map_eq {G H : Type*} (K : Type*) [Group G] [Group H] [Field K]
    (f : G →* H) (hf : Function.Surjective f) :
    (traceAlgebra G K).map (restrictFunctions K f) = traceAlgebra H K := by
  apply le_antisymm (traceAlgebra_map_le K f)
  apply Algebra.adjoin_le
  rintro _ ⟨h,rfl⟩
  obtain ⟨g,rfl⟩ := hf h
  exact ⟨traceFunction K g, Algebra.subset_adjoin ⟨g,rfl⟩, rfl⟩

noncomputable def characterRestriction {G H : Type*} (K : Type*)
    [Group G] [Group H] [Field K] (f : G →* H) : CharacterRing G K →ₐ[K] CharacterRing H K :=
  ((restrictFunctions K f).comp (traceAlgebra G K).val).codRestrict (traceAlgebra H K)
    (fun a => traceAlgebra_map_le K f ⟨a.val,a.property,rfl⟩)

theorem characterRestriction_surjective {G H : Type*} (K : Type*)
    [Group G] [Group H] [Field K] (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (characterRestriction K f) := by
  intro a
  have ha : a.val ∈ (traceAlgebra G K).map (restrictFunctions K f) := by
    simpa only [traceAlgebra_map_eq K f hf] using a.property
  obtain ⟨b,hb,he⟩ := ha
  exact ⟨⟨b,hb⟩, Subtype.ext he⟩

noncomputable def characterQuotientEquiv {G H : Type*} (K : Type*)
    [Group G] [Group H] [Field K] (f : G →* H) (hf : Function.Surjective f) :
    (CharacterRing G K ⧸ RingHom.ker (characterRestriction K f)) ≃ₐ[K] CharacterRing H K :=
  Ideal.quotientKerAlgEquivOfSurjective (characterRestriction_surjective K f hf)

theorem character_pullback_eq_iff {G H K : Type*} [Group G] [Group H] [Field K]
    (f : G →* H) (hf : Function.Surjective f) (ρ σ : SLRepresentation H K) :
    character (ρ.comp f) = character (σ.comp f) ↔ character ρ = character σ := by
  constructor
  · intro h
    ext g
    obtain ⟨a,rfl⟩ := hf g
    exact congrFun h a
  · intro h
    ext g
    exact congrFun h (f g)

/-- Pullback has exactly the same image, so irreducibility is preserved. -/
theorem representation_pullback_range {G H K : Type*} [Group G] [Group H] [Field K]
    (f : G →* H) (hf : Function.Surjective f) (ρ : SLRepresentation H K) :
    (ρ.comp f).range = ρ.range := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩; exact ⟨f g,rfl⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨g,rfl⟩ := hf h
    exact ⟨g,rfl⟩

end JonesRec.Character

#print axioms JonesRec.Character.characterRestriction_surjective
#print axioms JonesRec.Character.character_pullback_eq_iff
#print axioms JonesRec.Character.representation_pullback_range
