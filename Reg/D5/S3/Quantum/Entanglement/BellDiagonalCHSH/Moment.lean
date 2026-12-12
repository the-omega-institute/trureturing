import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Moment

/-! Source-equivalent registration of the normalized squared score moment. -/

namespace Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Moment

open _root_.D5.S3.Quantum.Entanglement.BellDiagonalCHSH
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit MeasureTheory

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def moment (c : ℝ) : ℝ :=
  (∫ p in slice c, (score c p)^2 ∂volume) / volume.real (slice c)

def actual : Realization signature :=
  realize signature (fun _ _ c => moment c) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {c : ℝ}, 0 < c → c < 1 →
    R.readout () () c = (19*c^2 + 22*c + 13)/27

private theorem zero_fails : ¬ arena.Law zeroReadout := by
  intro h
  have hzero := h (c := 1/2) (by norm_num) (by norm_num)
  change (0 : ℝ) = (19*(1/2 : ℝ)^2 + 22*(1/2) + 13)/27 at hzero
  norm_num at hzero

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 1/4, 1/2, ?_⟩
  change moment (1/4) ≠ moment (1/2)
  unfold moment
  rw [score_second_moment (by norm_num : (0 : ℝ) < 1/4) (by norm_num),
    score_second_moment (by norm_num : (0 : ℝ) < 1/2) (by norm_num)]
  norm_num

def sourceRegistration : Registration arena (type_of% @score_second_moment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨score_second_moment, zeroReadout, zero_fails⟩
  sensitivity := sensitivity arena.Law actual zeroReadout zero_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@score_second_moment) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Moment.unit
  realizationName := `Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Moment.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => moment c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Moment
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Entanglement.BellDiagonalCHSH.Moment
