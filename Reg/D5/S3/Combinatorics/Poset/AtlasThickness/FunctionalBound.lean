import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Poset.AtlasThickness.FunctionalBound
import Reg.Support.SingleDependentReadout

/-! Source-bound audits for the dimension-three atlas bounds. -/

namespace Reg.D5.S3.Combinatorics.Poset.AtlasThickness.FunctionalBound

open _root_.D5.S3.Combinatorics.Poset.AtlasThickness
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

set_option autoImplicit false
set_option relaxedAutoImplicit false

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ m => Fintype.card (Word m)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 1, 2, ?_⟩
  change Fintype.card (Word 1) ≠ Fintype.card (Word 2)
  rw [(word_dimension_three_atlas_card_bound 1 (by decide)).1,
    (word_dimension_three_atlas_card_bound 2 (by decide)).1]
  decide

/-- Observe word cardinality in the bound for each positive word length. -/
abbrev dimensionArena : Arena where
  signature := signature
  Law R := ∀ (m : ℕ), 0 < m →
    R.readout () () m = 6 ^ m ∧
      HasRealizer m 3 ∧
      (∀ d < 3, ¬ HasRealizer m d) ∧
      ∀ (k : ℕ) (charts : Fin k → Word m → ℝ × ℝ),
        IsAtlas charts → 3 ^ m ≤ k * 2 ^ m

private theorem dimension_rejected_law : ¬ dimensionArena.Law rejected := by
  intro h
  have hbad := (h 1 (by decide)).1
  change (0 : ℕ) = 6 at hbad
  omega

def dimension_source_registration :
    Registration dimensionArena (type_of% (@word_dimension_three_atlas_card_bound)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨word_dimension_three_atlas_card_bound, rejected, dimension_rejected_law⟩
  sensitivity := sensitivity dimensionArena.Law actual rejected dimension_rejected_law
  dependence := dependence

def dimension_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@word_dimension_three_atlas_card_bound) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Poset.AtlasThickness.FunctionalBound.dimension_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Poset.AtlasThickness.FunctionalBound.dimension_source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨dimensionArena⟩
  objectArena := .source ⟨dimensionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source dimensionArena ⟨dimension_source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => Fintype.card (Word m)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.AtlasThickness.FunctionalBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-- Observe word cardinality inside the witness for each chart limit. -/
abbrev unboundedArena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ),
    ∃ m : ℕ, 0 < m ∧ R.readout () () m = 6 ^ m ∧
      HasRealizer m 3 ∧
      (∀ d < 3, ¬ HasRealizer m d) ∧
      ∀ k ≤ N, ∀ charts : Fin k → Word m → ℝ × ℝ, ¬ IsAtlas charts

private theorem unbounded_rejected_law : ¬ unboundedArena.Law rejected := by
  intro h
  obtain ⟨m, _, hcard, _⟩ := h 0
  change (0 : ℕ) = 6 ^ m at hcard
  exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 6))) hcard.symm

def unbounded_source_registration :
    Registration unboundedArena (type_of% (@dimension_three_unbounded_atlas_thickness)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨dimension_three_unbounded_atlas_thickness, rejected, unbounded_rejected_law⟩
  sensitivity := sensitivity unboundedArena.Law actual rejected unbounded_rejected_law
  dependence := dependence

def unbounded_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@dimension_three_unbounded_atlas_thickness) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Poset.AtlasThickness.FunctionalBound.unbounded_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Poset.AtlasThickness.FunctionalBound.unbounded_source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨unboundedArena⟩
  objectArena := .source ⟨unboundedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source unboundedArena ⟨unbounded_source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => Fintype.card (Word m)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.AtlasThickness.FunctionalBound
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Poset.AtlasThickness.FunctionalBound
