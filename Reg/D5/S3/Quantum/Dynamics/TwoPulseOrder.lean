import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.TwoPulseOrder
import Reg.Support.SingleDependentReadout

/-! # Norm readouts for quaternion axes and the relative pulse lift -/

namespace Reg.D5.S3.Quantum.Dynamics.TwoPulseOrder

open _root_.D5.S3.Quantum.Dynamics.TwoPulseOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Quaternion ℝ) (fun _ => ℝ)

private def imaginaryNorm : Realization signature :=
  realize signature (fun _ _ q => Quaternion.normSq q.im) (fun e => nomatch e)

private def zeroNorm : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def axis : Quaternion ℝ := ⟨0, 1, 0, 0⟩

private theorem axis_unit : IsUnitPure axis :=
  ⟨rfl, by norm_num [axis, Quaternion.normSq_def']⟩

abbrev arena : Arena where
  signature := signature
  Law m := ∀ {q : Quaternion ℝ}, IsUnitPure q → m.readout () () q = 1

private theorem rejected_law : ¬ arena.Law zeroNorm := by
  intro h
  have hzero : (0 : ℝ) = 1 := h axis_unit
  norm_num at hzero

private theorem norm_depends : ObservationalDependence signature imaginaryNorm := by
  intro i
  cases i
  refine ⟨(), axis, 0, ?_⟩
  change Quaternion.normSq axis.im ≠ Quaternion.normSq (0 : Quaternion ℝ).im
  rw [axis_unit.normSq_im, Quaternion.im_zero]
  simp

def family : Registration arena (type_of% (@IsUnitPure.normSq_im)) where
  actual := imaginaryNorm
  bridge := Iff.rfl
  variation := ⟨IsUnitPure.normSq_im, zeroNorm, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law imaginaryNorm
    zeroNorm rejected_law
  dependence := norm_depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@IsUnitPure.normSq_im) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.TwoPulseOrder.IsUnitPure.normSq_im.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.TwoPulseOrder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ _ q => Quaternion.normSq q.im) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.TwoPulseOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace RelativeUnit

private def liftNorm : Realization signature :=
  realize signature (fun _ _ => Quaternion.normSq) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law m := ∀ {u v : Quaternion ℝ}, Quaternion.normSq u.im = 1 →
    Quaternion.normSq v.im = 1 → ∀ α β : ℝ, m.readout () () (relative u v α β) = 1

private theorem rejected_law : ¬ arena.Law zeroNorm := by
  intro h
  have hzero : (0 : ℝ) = 1 := h axis_unit.normSq_im axis_unit.normSq_im 0 0
  norm_num at hzero

private theorem norm_depends : ObservationalDependence signature liftNorm := by
  intro i
  cases i
  refine ⟨(), 1, 0, ?_⟩
  change Quaternion.normSq (1 : Quaternion ℝ) ≠ Quaternion.normSq (0 : Quaternion ℝ)
  simp

def family : Registration arena (type_of% (@relative_unit)) where
  actual := liftNorm
  bridge := Iff.rfl
  variation := ⟨relative_unit, zeroNorm, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law liftNorm
    zeroNorm rejected_law
  dependence := norm_depends

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@relative_unit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.TwoPulseOrder.relative_unit.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.TwoPulseOrder.RelativeUnit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => Quaternion.normSq) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.TwoPulseOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RelativeUnit

end

end Reg.D5.S3.Quantum.Dynamics.TwoPulseOrder
