import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Estimation.ErrorExponents.AttainedEnvelopeCrossing
import D5.S3.Quantum.Divergence.Yang.YangCalibratedBell
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Estimation.ErrorExponents.AttainedEnvelopeCrossing

open YangCalibratedScalar
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

set_option autoImplicit false
noncomputable section

/-- Observe H as the threshold varies, retaining its function and offset parameters. -/
abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _C : ℝ → ℝ, ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p r => H p.1 p.2 r) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law obs := ∀ {C Q : ℝ → ℝ} {D a0 a1 : ℝ},
    TraceRegularity C Q D → a0 < a1 →
    ∃! r : ℝ, r ∈ Ioo (D + a0) (D + a1) ∧
      obs.readout () ⟨C, a1⟩ r = G Q a0 r

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨r, hr, _⟩ := h actual_trace_regularity (show (0 : ℝ) < 1 by norm_num)
  have hp := G_pos actual_trace_regularity hr.1.1
  have he := hr.2
  change (0 : ℝ) = G actualQ 0 r at he
  linarith

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨actualC, 0⟩, bellD - 1, bellD, ?_⟩
  change H actualC 0 (bellD - 1) ≠ H actualC 0 bellD
  have hp := H_pos actual_trace_regularity
    (a1 := 0) (r := bellD - 1) (by linarith)
  have hz := H_endpoint actual_trace_regularity 0
  simp only [add_zero] at hz
  rw [hz]
  exact ne_of_gt hp

def source_registration : Registration arena (type_of% @unique_crossing) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unique_crossing, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unique_crossing) (Realization signature) Unit Unit := {
  unitName := `YangCalibratedScalar.unique_crossing.__information_unit
  realizationName := `Reg.D5.S3.Estimation.ErrorExponents.AttainedEnvelopeCrossing.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p r => H p.1 p.2 r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Estimation.ErrorExponents.AttainedEnvelopeCrossing
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Estimation.ErrorExponents.AttainedEnvelopeCrossing
