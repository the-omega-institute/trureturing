import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceUpper
import Reg.Support.SingleDependentReadout

/-! The scalar two-level region depends on the upper-endpoint readout. -/

namespace Reg.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel
open LeanInformationAudit Matrix
open scoped CStarAlgebra Matrix

set_option autoImplicit false
noncomputable section

private abbrev endpointSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization endpointSignature :=
  realize endpointSignature (fun _ _ e => Real.sqrt e) (fun x => nomatch x)

private def rejected : Realization endpointSignature :=
  realize endpointSignature (fun _ _ _ => -1) (fun x => nomatch x)

private abbrev endpointArena : Arena where
  signature := endpointSignature
  Law R := ∀ (ha : star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ ![1, 0] = 1) (e d : ℝ),
    (∃ X : DensityState (Unit × Fin 2), leakage ![1, 0] X = e ∧
      distance ![1, 0] ha X = d) ↔
    0 ≤ e ∧ e ≤ 1 ∧ e ≤ d ∧ d ≤ R.readout () () e

private theorem rejected_law : ¬ endpointArena.Law rejected := by
  intro h
  have ha : star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ ![1, 0] = 1 := by
    norm_num [dotProduct, Fin.sum_univ_two]
  have hzero := (scalar_two_level_region ha 0 0).mpr (by simp)
  have hbad := ((h ha 0 0).mp hzero).2.2.2
  change (0 : ℝ) ≤ -1 at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence endpointSignature actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, ?_⟩
  change Real.sqrt 0 ≠ Real.sqrt 1
  norm_num

def scalarRegionFamily : Registration endpointArena (type_of% @scalar_two_level_region) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalar_two_level_region, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    endpointArena.Law actual rejected rejected_law
  dependence := dependence

def scalarRegionRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@scalar_two_level_region) (Realization endpointSignature) Unit Unit where
  unitName := .str ``scalarRegionFamily "unit"
  realizationName := ``scalarRegionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨scalarRegionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize endpointSignature (fun _ _ e => Real.sqrt e) (fun x => nomatch x))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Decoherence.FixedMarginalTraceDistanceUpper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Decoherence.FixedMarginalTraceDistance
