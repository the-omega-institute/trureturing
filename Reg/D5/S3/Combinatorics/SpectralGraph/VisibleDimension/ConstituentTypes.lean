import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ConstituentTypes
import Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of characters and character multiplicities of irreducible constituents. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ConstituentTypes

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Module
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.Complexification
open _root_.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ConstituentTypes
open _root_.Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength
open scoped ComplexConjugate

set_option linter.checkUnivs false

universe u v w x

/-- The character of the permutation representation on one point is constant with value one. -/
private theorem character_point :
    (⊤ : Subrepresentation (permRepC PUnit.{u + 1} PUnit.{v + 1})).toRepresentation.character =
      fun _ => 1 := by
  funext g
  rw [Subsingleton.elim g 1, Representation.char_one]
  have h : finrank ℂ (⊤ : Submodule ℂ (PUnit.{v + 1} → ℂ)) = 1 := by
    rw [finrank_top]
    simp
  exact_mod_cast h

private theorem finrank_point : finrank ℂ (PUnit.{v + 1} → ℂ) = 1 := by simp

namespace NcardCharacterEqFinrank

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ G : Type u, Σ _ : Group G, Σ Y : Type v, Σ _ : MulAction G Y, Σ ι : Type w,
      ι → Subrepresentation (permRepC G Y))
    (fun p => p.2.2.2.2.1) (fun p => p.1 → ℂ)

private noncomputable def actual : Realization signature.{u, v, w} :=
  realize signature (fun _ p i =>
    letI := p.2.1; letI := p.2.2.2.1
    (p.2.2.2.2.2 i).toRepresentation.character) (fun e => nomatch e)

/-- Every character of a constituent is replaced by zero. -/
private noncomputable def rejected : Realization signature.{u, v, w} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v, w}
  Law R := ∀ {G : Type u} [gG : Group G] {Y : Type v} [aY : MulAction G Y] [Finite Y]
    [MulAction.IsPretransitive G Y] (y : Y)
    {ι : Type w} [DecidableEq ι] {V : ι → Subrepresentation (permRepC G Y)}
    (_ : DirectSum.IsInternal fun i => (V i).toSubmodule)
    (_ : ∀ i, (V i).toRepresentation.IsIrreducible)
    {E : Type x} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ G E) (_ : ρ.IsIrreducible),
    {i | R.readout () ⟨G, gG, Y, aY, ι, V⟩ i = ρ.character}.ncard
        = finrank ℂ (Representation.invariants (ρ.comp (MulAction.stabilizer G y).subtype)) ∧
      ((∀ g : G, g • y = y → g = 1) →
        {i | (V i).toRepresentation.character = ρ.character}.ncard = finrank ℂ E)

private theorem rejected_fails : ¬ arena.{u, v, w, x}.Law rejected := by
  intro law
  have h := (law (G := PUnit.{u + 1}) PUnit.unit.{v + 1}
    (ι := PUnit.{w + 1}) (V := fun _ => ⊤) top_internal
    (fun _ => top_irreducible _ finrank_point) _
    (top_irreducible (permRepC PUnit.{u + 1} PUnit.{x + 1}) finrank_point)).1
  have h' := ncard_character_eq_finrank (G := PUnit.{u + 1}) PUnit.unit.{v + 1}
    (ι := PUnit.{w + 1}) (V := fun _ => ⊤) top_internal
    (fun _ => top_irreducible _ finrank_point) _
    (top_irreducible (permRepC PUnit.{u + 1} PUnit.{x + 1}) finrank_point)
  rw [← h'.1, h'.2 fun _ _ => rfl, character_point] at h
  have h1 : finrank ℂ (⊤ : Submodule ℂ (PUnit.{x + 1} → ℂ)) = 1 := by
    rw [finrank_top]
    simp
  have h2 : {i : PUnit.{w + 1} | (0 : PUnit.{u + 1} → ℂ) = fun _ => 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => zero_ne_one (congrFun h PUnit.unit)
  have h3 : {i : PUnit.{w + 1} | (0 : PUnit.{u + 1} → ℂ) = fun _ => 1}.ncard = 1 := h.trans h1
  rw [h2, Set.ncard_empty] at h3
  exact zero_ne_one h3

private theorem dependence : ObservationalDependence signature.{u, v, w} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, PUnit.{v + 1}, inferInstance, ULift.{w} Bool,
    fun i => if i.down then ⊤ else ⊥⟩, (⟨true⟩ : ULift.{w} Bool), (⟨false⟩ : ULift.{w} Bool),
    fun h => ?_⟩
  have h1 : (⊤ : Subrepresentation
        (permRepC PUnit.{u + 1} PUnit.{v + 1})).toRepresentation.character =
      (⊥ : Subrepresentation
        (permRepC PUnit.{u + 1} PUnit.{v + 1})).toRepresentation.character := h
  have h2 := congrFun h1 1
  rw [character_point, Representation.char_one] at h2
  have h3 : finrank ℂ (⊥ : Submodule ℂ (PUnit.{v + 1} → ℂ)) = 0 := finrank_bot ℂ _
  exact one_ne_zero (α := ℂ) (h2.trans (by exact_mod_cast h3))

noncomputable def source :
    Registration arena.{u, v, w, x} (type_of% @ncard_character_eq_finrank.{u, v, w, x}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ncard_character_eq_finrank.{u, v, w, x}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ncard_character_eq_finrank.{u, v, w, x})
    (Realization signature.{u, v, w}) Unit Unit where
  unitName := .str ``ncard_character_eq_finrank "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w, x}⟩
  objectArena := .source ⟨arena.{u, v, w, x}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w, x} ⟨source.{u, v, w, x}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p i =>
      letI := p.2.1; letI := p.2.2.2.1
      (p.2.2.2.2.2 i).toRepresentation.character) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ConstituentTypes
    definition := none
    coordinates := #[0, 2, 7, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg",
        "arg", "body", "fn", "arg"]
      stateBinder := 17
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NcardCharacterEqFinrank

namespace IrrLengthEqTypes

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ G : Type u, Σ _ : Group G, Σ Y : Type v, Σ _ : MulAction G Y, Σ ι : Type w,
      ι → Subrepresentation (permRepC G Y))
    (fun p => p.1 → ℂ) (fun _ => ℕ)

private noncomputable def actual : Realization signature.{u, v, w} :=
  realize signature (fun _ p χ =>
    letI := p.2.1; letI := p.2.2.2.1
    {i | (p.2.2.2.2.2 i).toRepresentation.character = χ}.ncard) (fun e => nomatch e)

/-- The number of constituents with a given character is replaced by zero. -/
private def rejected : Realization signature.{u, v, w} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v, w}
  Law R := ∀ {G : Type u} [gG : Group G] {Y : Type v} [aY : MulAction G Y] [Fintype Y],
    (∃ (n : ℕ) (V : Fin n → Subrepresentation (permRepC G Y)),
      DirectSum.IsInternal (fun i => (V i).toSubmodule) ∧
      ∀ i, (V i).toRepresentation.IsIrreducible) ∧
    ∀ {ι : Type w} [DecidableEq ι] {V : ι → Subrepresentation (permRepC G Y)},
      DirectSum.IsInternal (fun i => (V i).toSubmodule) →
      (∀ i, (V i).toRepresentation.IsIrreducible) →
      2 * irrLength G Y = 2 * {i | IsRealType (V i).toRepresentation}.ncard
        + {i | IsComplexType (V i).toRepresentation}.ncard
        + {i | IsQuaternionicType (V i).toRepresentation}.ncard ∧
      (∀ χ : G → ℂ, {i | (V i).toRepresentation.character = fun g => conj (χ g)}.ncard
        = R.readout () ⟨G, gG, Y, aY, ι, V⟩ χ) ∧
      ∀ i₀, IsQuaternionicType (V i₀).toRepresentation →
        Even {i | (V i).toRepresentation.character = (V i₀).toRepresentation.character}.ncard

private theorem rejected_fails : ¬ arena.{u, v, w}.Law rejected := by
  intro law
  have h := ((law (G := PUnit.{u + 1}) (Y := PUnit.{v + 1})).2 (ι := PUnit.{w + 1})
    (V := fun _ => ⊤) top_internal fun _ => top_irreducible _ finrank_point).2.1 fun _ => 1
  rw [character_point, map_one] at h
  have h2 : {i : PUnit.{w + 1} | (fun _ => 1 : PUnit.{u + 1} → ℂ) = fun _ => 1}.ncard = 0 := h
  simp at h2

private theorem dependence : ObservationalDependence signature.{u, v, w} actual := by
  intro _
  refine ⟨⟨PUnit.{u + 1}, inferInstance, PUnit.{v + 1}, inferInstance, PUnit.{w + 1},
    fun _ => ⊤⟩, (fun _ => 1 : PUnit.{u + 1} → ℂ), (fun _ => 0 : PUnit.{u + 1} → ℂ), ?_⟩
  change {i : PUnit.{w + 1} | (⊤ : Subrepresentation
      (permRepC PUnit.{u + 1} PUnit.{v + 1})).toRepresentation.character = fun _ => 1}.ncard ≠
    {i : PUnit.{w + 1} | (⊤ : Subrepresentation
      (permRepC PUnit.{u + 1} PUnit.{v + 1})).toRepresentation.character = fun _ => 0}.ncard
  rw [character_point]
  simp [funext_iff]

noncomputable def source :
    Registration arena.{u, v, w} (type_of% @irrLength_eq_types.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@irrLength_eq_types.{u, v, w}, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@irrLength_eq_types.{u, v, w})
    (Realization signature.{u, v, w}) Unit Unit where
  unitName := .str ``irrLength_eq_types "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v, w}⟩
  objectArena := .source ⟨arena.{u, v, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v, w} ⟨source.{u, v, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p χ =>
      letI := p.2.1; letI := p.2.2.2.1
      {i | (p.2.2.2.2.2 i).toRepresentation.character = χ}.ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ConstituentTypes
    definition := none
    coordinates := #[0, 2, 5, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "body", "body", "body",
        "body", "arg", "fn", "arg", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IrrLengthEqTypes

end Reg.D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ConstituentTypes
