import D5.S1.Words.UniversalInsertionSpectrum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S1.Words.UniversalInsertionSpectrum

open _root_.D5.S1.Words.UniversalInsertionSpectrum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ S => degrees (source S) host) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := Language.IsRegular host ∧
    ∀ S : Set ℕ, 1 ∈ S → (∀ n ∈ S, 0 < n) → R.readout () () S = S

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he : (∅ : Set ℕ) = {1} := h.2 {1} (by simp) (by simp)
  simp at he

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  refine ⟨(), {1}, {1, 2}, ?_⟩
  change degrees (source {1}) host ≠ degrees (source {1, 2}) host
  rw [universal.2 {1} (by simp) (by simp),
    universal.2 {1, 2} (by simp) (by simp)]
  intro he
  have h : 2 ∈ ({1} : Set ℕ) := he.symm ▸ (by simp : 2 ∈ ({1, 2} : Set ℕ))
  simp at h

def sourceRegistration : Registration arena (type_of% @universal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@universal, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@universal) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S1.Words.UniversalInsertionSpectrum.unit
  realizationName := `Reg.D5.S1.Words.UniversalInsertionSpectrum.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => degrees (source S) host) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Words.UniversalInsertionSpectrum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Words.UniversalInsertionSpectrum
