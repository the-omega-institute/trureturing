import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Measurement.ConditionalPreparation.NormalizedSquareTwoCopy
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Measurement.ConditionalPreparation.NormalizedSquareTwoCopy

open _root_.D5.S3.Quantum.Measurement.ConditionalPreparation.NormalizedSquareTwoCopy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ c => c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : ℝ),
    (∃ (m : ℕ) (K : Fin m → Matrix Bit Pair ℂ),
      ((1 : Matrix Pair Pair ℂ) - ∑ k, (K k)ᴴ * K k).PosSemidef ∧
        ∀ p z, (rebit p z).PosSemidef → Conditioned K (R.readout () () c) p z) ↔ c = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := (physical_two_copy_iff 0).mpr rfl
  have hbad := (h 1).mp hzero
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), 0, 1, by norm_num [actual, realize]⟩

def source : Registration arena (type_of% @physical_two_copy_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨physical_two_copy_iff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_two_copy_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Measurement.ConditionalPreparation.NormalizedSquareTwoCopy.physical_two_copy_iff.audit
  realizationName := `Reg.D5.S3.Quantum.Measurement.ConditionalPreparation.NormalizedSquareTwoCopy.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.ConditionalPreparation.NormalizedSquareTwoCopy
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg", "body", "arg", "body", "arg",
        "body", "body", "body", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Measurement.ConditionalPreparation.NormalizedSquareTwoCopy
