import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.SixPhaseCrossBlindness
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.SixPhaseCrossBlindness
open _root_.D5.S3.Observer.Conditioning.SixPhaseCrossBlindness
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev phaseSignature := SingleDependentReadout.signature Unit (fun _ => Fin 6 → ℝ) (fun _ => ℝ)
def measured : Realization phaseSignature :=
  realize phaseSignature (fun _ _ b => parity b) (fun e => nomatch e)
def erased : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def triangle : Fin 6 → ℝ := ![1,0,1,0,1,0]

private theorem depends : ObservationalDependence phaseSignature measured := by
  intro _
  refine ⟨(), fun _ => 0, triangle, ?_⟩
  change parity (fun _ => 0) ≠ parity triangle
  norm_num [parity, triangle]

abbrev phaseArena : Arena where
  signature := phaseSignature
  Law observer := ∀ a b : Fin 6 → ℝ, (∀ j, discrepancy a b j = 0) ↔
    parity a * observer.readout () () b = 0 ∧ (firstSilent a ∨ firstSilent b)

private theorem erased_fails : ¬ phaseArena.Law erased := by
  intro law
  have zero := (law triangle triangle).2 (by
    change parity triangle * 0 = 0 ∧ (firstSilent triangle ∨ firstSilent triangle)
    exact ⟨mul_zero _, Or.inl (by norm_num [firstSilent, cosine, sine, triangle])⟩)
  have impossible := zero 0
  norm_num [discrepancy, triangle, Fin.sum_univ_succ, Fin.reduceFinMk] at impossible

def registrationEvidence : Registration phaseArena (type_of% (@cross_blind_iff)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@cross_blind_iff, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity phaseArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cross_blind_iff) (Realization phaseSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SixPhaseCrossBlindness.cross_blind_iff.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.SixPhaseCrossBlindness.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ _ b => parity b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the signed parity of the second phase law.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SixPhaseCrossBlindness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","arg","fn","arg","fn","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.SixPhaseCrossBlindness
