import D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound observations for the axial limit and partial-damping order. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval

open _root_.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev axialSignature := signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def axialActual : Realization axialSignature :=
  realize axialSignature (fun _ c d => axialLimit d c) (fun e => nomatch e)

private def axialRejected : Realization axialSignature :=
  realize axialSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev axialArena : Arena where
  signature := axialSignature
  Law O := ∀ {d c : ℝ}, 0 ≤ c → 0 ≤ d → d ^ 2 + c ^ 2 ≤ 1 →
    0 ≤ axialLimit d c ∧ O.readout () c d ≤ d

private theorem axial_rejected : ¬ axialArena.Law axialRejected := by
  intro H
  have h := (H (d := 0) (c := 0) (by norm_num) (by norm_num) (by norm_num)).2
  norm_num [axialRejected, realize] at h

def axialSource : Registration axialArena (type_of% @axialLimit_bounds) where
  actual := axialActual
  bridge := Iff.rfl
  variation := ⟨@axialLimit_bounds, axialRejected, axial_rejected⟩
  sensitivity := sensitivity axialArena.Law axialActual axialRejected axial_rejected
  dependence := by
    intro i
    exact ⟨0, 0, 1, by norm_num [axialActual, realize, axialLimit]⟩

def axialRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@axialLimit_bounds) (Realization axialSignature) Unit Unit where
  unitName := `D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval.axialLimit_bounds.__information_unit
  realizationName := `Reg.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval.axialSource
  realizationSource := none
  generated := false
  arena := .source ⟨axialArena⟩
  objectArena := .source ⟨axialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source axialArena ⟨axialSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize axialSignature (fun _ c d => axialLimit d c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev outputSignature := signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def outputActual : Realization outputSignature :=
  realize outputSignature (fun _ p x => chordOutput p.1 p.2 x) (fun e => nomatch e)

private def outputRejected : Realization outputSignature :=
  realize outputSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev outputArena : Arena where
  signature := outputSignature
  Law O := ∀ {a d x y : ℝ}, 0 < a → a < 1 → 0 ≤ x → x ≤ d → 0 ≤ y → y ≤ d →
    (O.readout () ⟨a, d⟩ x ≤ chordOutput a d y ↔ y ≤ x)

private theorem output_rejected : ¬ outputArena.Law outputRejected := by
  intro H
  have h := (H (a := 1/2) (d := 1) (x := 0) (y := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    (Real.sqrt_nonneg _)
  norm_num at h

def outputSource : Registration outputArena (type_of% @output_le_iff) where
  actual := outputActual
  bridge := Iff.rfl
  variation := ⟨@output_le_iff, outputRejected, output_rejected⟩
  sensitivity := sensitivity outputArena.Law outputActual outputRejected output_rejected
  dependence := by
    intro i
    refine ⟨⟨1/2, 1⟩, 0, 1, ?_⟩
    intro h
    have h' : (1 : ℝ) ≤ 0 := (output_le_iff (by norm_num : (0 : ℝ) < 1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h.le
    norm_num at h'

def outputRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@output_le_iff) (Realization outputSignature) Unit Unit where
  unitName := `D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval.output_le_iff.__information_unit
  realizationName := `Reg.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval.outputSource
  realizationSource := none
  generated := false
  arena := .source ⟨outputArena⟩
  objectArena := .source ⟨outputArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source outputArena ⟨outputSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize outputSignature (fun _ p x => chordOutput p.1 p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval
