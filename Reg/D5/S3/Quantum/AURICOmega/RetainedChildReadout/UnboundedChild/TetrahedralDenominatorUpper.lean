import D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper

open _root_.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ t => t) (fun e => nomatch e)

private def zero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
  intro h
  change (0 : ℝ) = 1 at h
  norm_num at h

private theorem sq_root : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private theorem innerTwo_slope_zero (v : Fin 2 → ℂ) : innerTwo (plusSpinor 0 1) v = 0 := by
  have h0 : plusSpinor 0 1 0 = 0 := by apply Complex.ext <;> simp [plusSpinor]
  have h1 : plusSpinor 0 1 1 = 0 := by apply Complex.ext <;> simp [plusSpinor]
  simp [innerTwo, h0, h1]

private abbrev unitArena : Arena where
  signature := signature
  Law R := ∀ (t : ℝ), t ^ 2 = 3 → ∀ i : Fin 4,
    innerTwo (plusSpinor (R.readout () () t) i) (plusSpinor t i) = 1

private theorem unit_rejected : ¬ unitArena.Law zero := by
  intro h
  have h0 := h (√3) sq_root 1
  change innerTwo (plusSpinor 0 1) (plusSpinor (√3) 1) = 1 at h0
  rw [innerTwo_slope_zero] at h0
  exact zero_ne_one h0

def unitFamily : Registration unitArena (type_of% @spinors_unit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spinors_unit, zero, unit_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ unit_rejected
  dependence := depends

def unitRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spinors_unit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper.spinors_unit.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper.unitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨unitArena⟩
  objectArena := .source ⟨unitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source unitArena ⟨unitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev crossArena : Arena where
  signature := signature
  Law R := ∀ (t : ℝ), t ^ 2 = 3 → ∀ i j : Fin 4, i ≠ j →
    Complex.normSq (innerTwo (plusSpinor (R.readout () () t) i) (plusSpinor t j)) = 1 / 3

private theorem cross_rejected : ¬ crossArena.Law zero := by
  intro h
  have h0 := h (√3) sq_root 1 0 (by decide)
  change Complex.normSq (innerTwo (plusSpinor 0 1) (plusSpinor (√3) 0)) = 1 / 3 at h0
  rw [innerTwo_slope_zero, map_zero] at h0
  norm_num at h0

def crossFamily : Registration crossArena (type_of% @spinors_cross) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spinors_cross, zero, cross_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ cross_rejected
  dependence := depends

def crossRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@spinors_cross) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper.spinors_cross.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper.crossFamily
  realizationSource := none
  generated := false
  arena := .source ⟨crossArena⟩
  objectArena := .source ⟨crossArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source crossArena ⟨crossFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralDenominatorUpper
