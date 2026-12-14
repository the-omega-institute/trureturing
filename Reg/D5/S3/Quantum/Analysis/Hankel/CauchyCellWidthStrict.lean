import D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthStrict
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthStrict

open LeanInformationAudit MeasureTheory
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel.CauchyCell

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ θ : PhaseCircle,
    ‖∫ t, modulatedPhaseSample a (t, θ) ∂exponentialMeasure (R.readout () () b)‖ <
      ∫ t, ‖equalCellCircleField a (θ - (t : PhaseCircle))‖ ∂exponentialMeasure (R.readout () () b)

private def actual : Realization signature :=
  realize signature (fun _ _ b => b) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hzero : exponentialMeasure 0 = 0 := by
    have hz : density 0 = 0 := by
      funext x
      simp [density]
    simp [exponentialMeasure,hz]
  have bad := h (a := 1) (b := 1) one_pos one_pos ((0 : ℝ) : PhaseCircle)
  dsimp only [arena,erased,realize] at bad
  rw [hzero] at bad
  simpa using bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 1, 2, by change (1 : ℝ) ≠ 2; norm_num⟩

def source : Registration arena (type_of% (@incoming_exponential_strict)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨incoming_exponential_strict, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@incoming_exponential_strict) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.incoming_exponential_strict.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthStrict.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthStrict
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthStrict
