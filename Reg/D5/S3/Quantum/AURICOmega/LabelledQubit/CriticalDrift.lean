import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalDrift

namespace Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalDrift

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.AURICOmega.LabelledQubit
open Finset
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

abbrev logSignature := signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : DependentFamily.Realization logSignature :=
  DependentFamily.realize logSignature (fun _ _ x => Real.log x) (fun a => nomatch a)

@[reducible] def arena : DependentFamily.Arena where
  signature := logSignature
  Law X := ∀ (i p : Row) (a y : ℝ) (_ha : 0 < a) (_hy : 4*a ≤ y)
      (u : Row → ℝ) (_hu : ∀ j, 0 ≤ u j ∧ u j ≤ a^2/(48*y)),
    (∑ j, rowWeight p j * X.readout () () (y + a * correctedNoise i p j + u j)) ≤
      Real.log y - a^2/(24*y^2)

def flat : DependentFamily.Realization logSignature :=
  DependentFamily.realize logSignature (fun _ _ _ => 4) (fun a => nomatch a)

theorem flat_fails : ¬ arena.Law flat := by
  intro h
  have hc := h 0 0 1 4 (by norm_num) (by norm_num) (fun _ => 0) (by norm_num)
  have hb := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  norm_num [flat, DependentFamily.realize, Fin.sum_univ_three, rowWeight] at hc
  linarith

abbrev sourceScope := type_of% (@corrected_log_drift)

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨corrected_log_drift, flat, flat_fails⟩
  sensitivity := sensitivity arena.Law actual flat flat_fails
  dependence := by
    intro i
    refine ⟨(), 1, 2, ?_⟩
    change Real.log 1 ≠ Real.log 2
    rw [Real.log_one]
    exact (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne

def registration :
    LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@corrected_log_drift) (DependentFamily.Realization logSignature) Unit True where
  unitName :=
    `D5.S3.Quantum.AURICOmega.LabelledQubit.corrected_log_drift.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalDrift.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨True.intro⟩ True.intro
  readout := some (DependentFamily.realize logSignature (fun _ _ x => Real.log x)
    (fun a => nomatch a))
  variation := .evidence ⟨True.intro⟩ True.intro
  sensitivity := .evidence ⟨True.intro⟩ True.intro
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalDrift
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end
end Reg.D5.S3.Quantum.AURICOmega.LabelledQubit.CriticalDrift
