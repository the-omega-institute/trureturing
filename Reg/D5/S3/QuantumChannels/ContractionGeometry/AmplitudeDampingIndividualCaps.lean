import D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound observations of the joint graph and its output endpoints. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps

open _root_.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps
open _root_.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingDistanceInterval
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)
open _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature := signature (Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

private def outputActual : Realization readoutSignature :=
  realize readoutSignature (fun _ p t => chordOutput p.1 p.2 t) (fun e => nomatch e)

private def outputRejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 1) (fun e => nomatch e)

private def tiltActual : Realization readoutSignature :=
  realize readoutSignature (fun _ p d => upperTilt p.1 p.2 d) (fun e => nomatch e)

private def tiltRejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev jointArena : Arena where
  signature := readoutSignature
  Law O := ∀ (a d c₁ c₂ t D : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (_hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂),
      (∃ r s : DensityState (Fin 2), traceDistance r s = d ∧ Prepared c₁ c₂ r s ∧
        axialHalfChord r s = t ∧
        traceDistance (dampedState a ha₀ ha₁ r) (dampedState a ha₀ ha₁ s) = D) ↔
      0 ≤ d ∧ d ≤ 1 ∧ 0 ≤ t ∧ t ≤ d ∧
        max (max c₁ c₂ - t) (min c₁ c₂ + t) ≤ 1 - t ∧
        (t ≤ d ^ 2 → d ^ 2 * max (max c₁ c₂ - t) (min c₁ c₂ + t) ^ 2 ≤
          (1 - d ^ 2) * (d ^ 2 - t ^ 2)) ∧ D = O.readout () ⟨a, d⟩ t

private theorem joint_rejected : ¬ jointArena.Law outputRejected := by
  intro H
  have hx := (amplitude_damping_individual_joint_iff 0 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num [chordOutput])
  have h := ((H 0 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 hx).2.2.2.2.2.2
  norm_num [outputRejected, realize] at h

def jointSource : Registration jointArena (type_of% @amplitude_damping_individual_joint_iff) where
  actual := outputActual
  bridge := Iff.rfl
  variation := ⟨@amplitude_damping_individual_joint_iff, outputRejected, joint_rejected⟩
  sensitivity := sensitivity jointArena.Law outputActual outputRejected joint_rejected
  dependence := by
    intro i
    refine ⟨⟨1/2, 1⟩, 0, 1, ?_⟩
    change chordOutput (1/2) 1 0 ≠ chordOutput (1/2) 1 1
    unfold chordOutput
    intro he
    have hs := (Real.sqrt_inj (by norm_num) (by norm_num)).mp he
    norm_num at hs

def jointRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@amplitude_damping_individual_joint_iff) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps.amplitude_damping_individual_joint_iff.__information_unit
  realizationName := `Reg.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps.jointSource
  realizationSource := none
  generated := false
  arena := .source ⟨jointArena⟩
  objectArena := .source ⟨jointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source jointArena ⟨jointSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p t => chordOutput p.1 p.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev graphArena : Arena where
  signature := readoutSignature
  Law O := ∀ (a d c₁ c₂ t D : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (_hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂)
    (_hc₁' : c₁ ≤ 1) (_hc₂' : c₂ ≤ 1),
      (∃ r s : DensityState (Fin 2), traceDistance r s = d ∧ Prepared c₁ c₂ r s ∧
        axialHalfChord r s = t ∧
        traceDistance (dampedState a ha₀ ha₁ r) (dampedState a ha₀ ha₁ s) = D) ↔
      Feasible c₁ c₂ d ∧ lowerTilt c₁ c₂ d ≤ t ∧ t ≤ upperTilt c₁ c₂ d ∧
        D = O.readout () ⟨a, d⟩ t

private theorem graph_rejected : ¬ graphArena.Law outputRejected := by
  intro H
  have hx := (amplitude_damping_individual_chord_iff 0 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num [Feasible, lowerTilt, upperTilt, radius, chordOutput])
  have h := ((H 0 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 hx).2.2.2
  norm_num [outputRejected, realize] at h

def graphSource : Registration graphArena (type_of% @amplitude_damping_individual_chord_iff) where
  actual := outputActual
  bridge := Iff.rfl
  variation := ⟨@amplitude_damping_individual_chord_iff, outputRejected, graph_rejected⟩
  sensitivity := sensitivity graphArena.Law outputActual outputRejected graph_rejected
  dependence := by
    intro i
    refine ⟨⟨1/2, 1⟩, 0, 1, ?_⟩
    change chordOutput (1/2) 1 0 ≠ chordOutput (1/2) 1 1
    unfold chordOutput
    intro he
    have hs := (Real.sqrt_inj (by norm_num) (by norm_num)).mp he
    norm_num at hs

def graphRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@amplitude_damping_individual_chord_iff) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps.amplitude_damping_individual_chord_iff.__information_unit
  realizationName := `Reg.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps.graphSource
  realizationSource := none
  generated := false
  arena := .source ⟨graphArena⟩
  objectArena := .source ⟨graphArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source graphArena ⟨graphSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p t => chordOutput p.1 p.2 t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev intervalArena : Arena where
  signature := readoutSignature
  Law O := ∀ (a d c₁ c₂ D : ℝ)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (_hc₁ : 0 ≤ c₁) (_hc₂ : 0 ≤ c₂)
    (_hc₁' : c₁ ≤ 1) (_hc₂' : c₂ ≤ 1),
      ((∃ r s : DensityState (Fin 2), traceDistance r s = d ∧ Prepared c₁ c₂ r s ∧
        traceDistance (dampedState a ha₀ ha₁ r) (dampedState a ha₀ ha₁ s) = D) ↔
        Feasible c₁ c₂ d ∧ chordOutput a d (O.readout () ⟨c₁, c₂⟩ d) ≤ D ∧
          D ≤ chordOutput a d (lowerTilt c₁ c₂ d)) ∧
      (∀ r s : DensityState (Fin 2), traceDistance r s = d → Prepared c₁ c₂ r s →
        let out := traceDistance (dampedState a ha₀ ha₁ r) (dampedState a ha₀ ha₁ s)
        (0 < a → a < 1 →
          ((out = chordOutput a d (upperTilt c₁ c₂ d) ↔ axialHalfChord r s = upperTilt c₁ c₂ d) ∧
           (out = chordOutput a d (lowerTilt c₁ c₂ d) ↔ axialHalfChord r s = lowerTilt c₁ c₂ d))) ∧
        (a = 0 → out = 0) ∧ (a = 1 → out = d))

private theorem interval_rejected : ¬ intervalArena.Law tiltRejected := by
  intro H

  have ha : (0 : ℝ) ≤ 1/2 := by norm_num
  have ha' : (1/2 : ℝ) ≤ 1 := by norm_num
  have hs : chordOutput (1/2) (1/2) (1/2) = 1/4 := by
    norm_num [chordOutput, Real.sqrt_div]
  have h := (amplitude_damping_individual_distance_interval (1/2) (1/2) 0 0 (1/4)
    ha ha' (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.2
  have he : upperTilt 0 0 (1/2) = 1/2 := by norm_num [upperTilt]
  have hlow : lowerTilt 0 0 (1/2) = 0 := by
    unfold lowerTilt
    apply max_eq_left
    simp only [max_self, mul_zero, zero_sub]
    exact neg_nonpos.mpr (by unfold radius; positivity)
  have hh : ¬ chordOutput (1/2) (1/2) 0 ≤ 1/4 := by
    unfold chordOutput
    intro H
    have h := ((Real.sqrt_le_iff).1 H).2
    norm_num at h
  have actual := h ⟨by norm_num [Feasible, radius], by rw [he, hs],
    by rw [hlow]; exact (lt_of_not_ge hh).le⟩
  exact hh ((H (1/2) (1/2) 0 0 (1/4) ha ha' (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1.1 actual).2.1

def intervalSource : Registration intervalArena (type_of% @amplitude_damping_individual_distance_interval) where
  actual := tiltActual
  bridge := Iff.rfl
  variation := ⟨@amplitude_damping_individual_distance_interval, tiltRejected, interval_rejected⟩
  sensitivity := sensitivity intervalArena.Law tiltActual tiltRejected interval_rejected
  dependence := by
    intro i
    refine ⟨⟨0, 0⟩, 0, 1/2, ?_⟩
    norm_num [tiltActual, realize, upperTilt]

def intervalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@amplitude_damping_individual_distance_interval) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps.amplitude_damping_individual_distance_interval.__information_unit
  realizationName := `Reg.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps.intervalSource
  realizationSource := none
  generated := false
  arena := .source ⟨intervalArena⟩
  objectArena := .source ⟨intervalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source intervalArena ⟨intervalSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p d => upperTilt p.1 p.2 d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuantumChannels.ContractionGeometry.AmplitudeDampingIndividualCaps
