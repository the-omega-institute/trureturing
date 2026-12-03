import D5.S3.Arith.CompleteSets.AgamaStrictExtensions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The added cardinality depends on the candidate extension at a fixed input set. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.CompleteSets.AgamaStrictExtensions

open _root_.D5.S3.Arith.CompleteSets.AgamaStrictExtensions
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Finset ℕ) (fun _ => Finset ℕ)
    (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ T U => (U \ T).card) (fun e => nomatch e)

private def zeroCardinality : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {T : Finset ℕ} (hT : ∀ x ∈ T, 0 < x) {n : ℕ},
    (∃ U : Finset ℕ, (T ⊂ U ∧ (∀ x ∈ U, 0 < x) ∧
      (∑ x ∈ U, x) ∣ (∏ x ∈ U, x)) ∧ R.readout () T U = n) ↔
    2 ≤ n ∨ (n = 1 ∧ T ≠ {1} ∧ T ≠ {2})

private theorem zeroCardinality_fails : ¬ arena.Law zeroCardinality := by
  intro law
  have emptyPositive : ∀ x ∈ (∅ : Finset ℕ), 0 < x := by simp
  obtain ⟨U, _, hcard⟩ := (law (T := ∅) emptyPositive (n := 1)).mpr
    (Or.inr ⟨rfl, by decide, by decide⟩)
  change (0 : ℕ) = 1 at hcard
  exact Nat.zero_ne_one hcard

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(∅ : Finset ℕ), ({1} : Finset ℕ), ({1, 2, 3} : Finset ℕ), by decide⟩

def family : Registration arena (type_of% @exists_strict_complete_extension_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_strict_complete_extension_iff, zeroCardinality, zeroCardinality_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroCardinality zeroCardinality_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_strict_complete_extension_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.CompleteSets.AgamaStrictExtensions.exists_strict_complete_extension_iff.audit
  realizationName := `Reg.D5.S3.Arith.CompleteSets.AgamaStrictExtensions.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ T U => (U \ T).card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.CompleteSets.AgamaStrictExtensions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.CompleteSets.AgamaStrictExtensions
