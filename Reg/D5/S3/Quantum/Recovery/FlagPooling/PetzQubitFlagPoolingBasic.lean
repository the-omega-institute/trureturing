import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Recovery.FlagPooling.PetzQubitFlagPoolingBasic
import Reg.Support.SingleDependentReadout

/-! Source-bound readout of the trace norm in traceless Bloch coordinates. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)
open _root_.D5.S3.Quantum.Information.ActualPureQubitCostInfimum (blochMatrix)
open _root_.D5.S3.Quantum.Recovery.PetzQubitFlagPooling (Vec traceless_traceNorm)

namespace Reg.D5.S3.Quantum.Recovery.FlagPooling.PetzQubitFlagPoolingBasic

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Vec) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => traceNorm (blochMatrix 0 (WithLp.toLp 2 x)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ x : Vec, R.readout () () x = ‖WithLp.toLp 2 x‖

private theorem unit_vector_ne_zero : (fun _ : Fin 3 => (1 : ℝ)) ≠ 0 := by
  intro h
  have hentry := congrFun h 0
  norm_num at hentry

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ))‖ = 0 := (h _).symm
  exact unit_vector_ne_zero ((WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hnorm))

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), 0, fun _ => 1, ?_⟩
  intro h
  change traceNorm (blochMatrix 0 (WithLp.toLp 2 (0 : Vec))) =
    traceNorm (blochMatrix 0 (WithLp.toLp 2 (fun _ : Fin 3 => (1 : ℝ)))) at h
  rw [traceless_traceNorm, traceless_traceNorm, WithLp.toLp_zero, norm_zero] at h
  exact unit_vector_ne_zero ((WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp h.symm))

def sourceRegistration : Registration arena (type_of% @traceless_traceNorm) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨traceless_traceNorm, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@traceless_traceNorm) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.PetzQubitFlagPooling.traceless_traceNorm.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.Recovery.FlagPooling.PetzQubitFlagPoolingBasic.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => traceNorm (blochMatrix 0 (WithLp.toLp 2 x)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.FlagPooling.PetzQubitFlagPoolingBasic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.Recovery.FlagPooling.PetzQubitFlagPoolingBasic
