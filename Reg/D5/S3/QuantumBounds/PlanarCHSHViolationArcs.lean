import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuantumBounds.PlanarCHSHViolationArcs
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs

open _root_.D5.S3.QuantumBounds.PlanarCHSHViolationArcs
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (sensitivity)
open Real Set MeasureTheory

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

private abbrev scoreSignature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

private def scoreActual : Realization scoreSignature :=
  realize scoreSignature (fun _ p θ => maxScore p.1 p.2.1 p.2.2 θ) (fun e => nomatch e)

private theorem score_dependence : ObservationalDependence scoreSignature scoreActual := by
  intro i
  refine ⟨⟨0, 0, 1⟩, 0, π / 2, ?_⟩
  change maxScore 0 0 1 0 ≠ maxScore 0 0 1 (π / 2)
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  rw [maxScore_eq_envelope h0 h0 zero_le_one, maxScore_eq_envelope h0 h0 zero_le_one]
  norm_num [D5.S3.QuantumBounds.PlanarCHSHViolationArcs.center, cos_pi_div_two]

private abbrev setSignature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ)
    (fun _ => ℝ) (fun _ => Set ℝ)

private def setActual : Realization setSignature :=
  realize setSignature (fun _ p η => violationSet p.1 p.2 η) (fun e => nomatch e)

private theorem orthogonal_mem : π / 2 ∈ Icc 0 π :=
  ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

private theorem orthogonal_threshold : 1 < (1 : ℝ) * radius (π / 2) (π / 2) := by
  simp only [radius, sin_pi_div_two, mul_one, one_mul]
  rw [lt_sqrt (by norm_num)]
  norm_num

private theorem positive_arc_nonempty :
    (violationSet (π / 2) (π / 2) 1).Nonempty := by
  obtain ⟨hset, _⟩ :=
    violationSet_eq_arcs orthogonal_mem orthogonal_mem le_rfl orthogonal_threshold
  have hδ : 0 < halfWidth (π / 2) (π / 2) 1 :=
    arccos_pos.mpr ((div_lt_one (by linarith [orthogonal_threshold])).mpr orthogonal_threshold)
  rw [hset]
  exact ⟨_, Or.inl ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩⟩

private theorem set_dependence : ObservationalDependence setSignature setActual := by
  intro i
  refine ⟨⟨π / 2, π / 2⟩, 1, 0, ?_⟩
  change violationSet (π / 2) (π / 2) 1 ≠ violationSet (π / 2) (π / 2) 0
  rw [violationSet_eq_empty orthogonal_mem orthogonal_mem le_rfl (by simp)]
  exact positive_arc_nonempty.ne_empty


private abbrev envelopeArena : Arena where
  signature := scoreSignature
  Law r := ∀ {α β η : ℝ}, α ∈ Icc 0 π → β ∈ Icc 0 π → 0 ≤ η → ∀ θ : ℝ,
    r.readout () ⟨α, β, η⟩ θ =
      2 * η * (cos (center α β) * |cos (θ - center α β)| +
        sin ((α + β) / 2) * |sin (θ - center α β)|)

private def envelopeRejected : Realization scoreSignature :=
  realize scoreSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem envelope_rejected : ¬ envelopeArena.Law envelopeRejected := by
  intro bad
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have h := bad (η := 1) h0 h0 zero_le_one 0
  norm_num [envelopeRejected, realize, D5.S3.QuantumBounds.PlanarCHSHViolationArcs.center] at h

def envelopeEvidence : Registration envelopeArena (type_of% @maxScore_eq_envelope) where
  actual := scoreActual
  bridge := Iff.rfl
  variation := ⟨@maxScore_eq_envelope, envelopeRejected, envelope_rejected⟩
  sensitivity := sensitivity envelopeArena.Law scoreActual envelopeRejected envelope_rejected
  dependence := score_dependence

def envelopeRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@maxScore_eq_envelope) (Realization scoreSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.envelopeUnit
  realizationName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.envelopeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨envelopeArena⟩
  objectArena := .source ⟨envelopeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source envelopeArena ⟨envelopeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature
    (fun _ p θ => maxScore p.1 p.2.1 p.2.2 θ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.PlanarCHSHViolationArcs
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev periodicArena : Arena where
  signature := scoreSignature
  Law r := ∀ α β η : ℝ, Function.Periodic (r.readout () ⟨α, β, η⟩) π

private def periodicRejected : Realization scoreSignature :=
  realize scoreSignature (fun _ _ θ => θ) (fun e => nomatch e)

private theorem periodic_rejected : ¬ periodicArena.Law periodicRejected := by
  intro bad
  have h := bad 0 0 0 0
  change 0 + π = 0 at h
  linarith [pi_pos]

def periodicEvidence : Registration periodicArena (type_of% @maxScore_periodic) where
  actual := scoreActual
  bridge := Iff.rfl
  variation := ⟨@maxScore_periodic, periodicRejected, periodic_rejected⟩
  sensitivity := sensitivity periodicArena.Law scoreActual periodicRejected periodic_rejected
  dependence := score_dependence

def periodicRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@maxScore_periodic) (Realization scoreSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.periodicUnit
  realizationName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.periodicEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨periodicArena⟩
  objectArena := .source ⟨periodicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source periodicArena ⟨periodicEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature
    (fun _ p θ => maxScore p.1 p.2.1 p.2.2 θ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.PlanarCHSHViolationArcs
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev peakArena : Arena where
  signature := scoreSignature
  Law r := ∀ {α β η : ℝ}, α ∈ Icc 0 π → β ∈ Icc 0 π → 0 ≤ η →
    (∀ θ, r.readout () ⟨α, β, η⟩ θ ≤ 2 * η * radius α β) ∧
    maxScore α β η (peakPhase α β + center α β) = 2 * η * radius α β

private def peakRejected : Realization scoreSignature :=
  realize scoreSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem peak_rejected : ¬ peakArena.Law peakRejected := by
  intro bad
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have h := (bad (η := 0) h0 h0 le_rfl).1 0
  norm_num [peakRejected, realize] at h

def peakEvidence : Registration peakArena (type_of% @maxScore_peak) where
  actual := scoreActual
  bridge := Iff.rfl
  variation := ⟨@maxScore_peak, peakRejected, peak_rejected⟩
  sensitivity := sensitivity peakArena.Law scoreActual peakRejected peak_rejected
  dependence := score_dependence

def peakRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@maxScore_peak) (Realization scoreSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.peakUnit
  realizationName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.peakEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨peakArena⟩
  objectArena := .source ⟨peakArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source peakArena ⟨peakEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scoreSignature
    (fun _ p θ => maxScore p.1 p.2.1 p.2.2 θ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.PlanarCHSHViolationArcs
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn",
        "arg", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev emptyArena : Arena where
  signature := setSignature
  Law r := ∀ {α β η : ℝ}, α ∈ Icc 0 π → β ∈ Icc 0 π → 0 ≤ η →
    η * radius α β ≤ 1 → r.readout () ⟨α, β⟩ η = ∅

private def emptyRejected : Realization setSignature :=
  realize setSignature (fun _ _ _ => univ) (fun e => nomatch e)

private theorem empty_rejected : ¬ emptyArena.Law emptyRejected := by
  intro bad
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have h : (univ : Set ℝ) = ∅ := bad (η := 0) h0 h0 le_rfl (by simp)
  exact univ_nonempty.ne_empty h

def emptyEvidence : Registration emptyArena (type_of% @violationSet_eq_empty) where
  actual := setActual
  bridge := Iff.rfl
  variation := ⟨@violationSet_eq_empty, emptyRejected, empty_rejected⟩
  sensitivity := sensitivity emptyArena.Law setActual emptyRejected empty_rejected
  dependence := set_dependence

def emptyRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@violationSet_eq_empty) (Realization setSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.emptyUnit
  realizationName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.emptyEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨emptyArena⟩
  objectArena := .source ⟨emptyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source emptyArena ⟨emptyEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature
    (fun _ p η => violationSet p.1 p.2 η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.PlanarCHSHViolationArcs
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev arcsArena : Arena where
  signature := setSignature
  Law r := ∀ {α β η : ℝ}, α ∈ Icc 0 π → β ∈ Icc 0 π → η ≤ 1 → 1 < η * radius α β →
    let ψ := peakPhase α β
    let δ := halfWidth α β η
    r.readout () ⟨α, β⟩ η = Ioo (ψ - δ) (ψ + δ) ∪ Ioo (-ψ - δ) (-ψ + δ) ∧
      Disjoint (Ioo (ψ - δ) (ψ + δ)) (Ioo (-ψ - δ) (-ψ + δ))

private def arcsRejected : Realization setSignature :=
  realize setSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem arcs_rejected : ¬ arcsArena.Law arcsRejected := by
  intro bad
  obtain ⟨hbad, _⟩ := bad orthogonal_mem orthogonal_mem le_rfl orthogonal_threshold
  obtain ⟨hactual, _⟩ :=
    violationSet_eq_arcs orthogonal_mem orthogonal_mem le_rfl orthogonal_threshold
  exact positive_arc_nonempty.ne_empty (hactual.trans hbad.symm)

def arcsEvidence : Registration arcsArena (type_of% @violationSet_eq_arcs) where
  actual := setActual
  bridge := Iff.rfl
  variation := ⟨@violationSet_eq_arcs, arcsRejected, arcs_rejected⟩
  sensitivity := sensitivity arcsArena.Law setActual arcsRejected arcs_rejected
  dependence := set_dependence

def arcsRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@violationSet_eq_arcs) (Realization setSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.arcsUnit
  realizationName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.arcsEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arcsArena⟩
  objectArena := .source ⟨arcsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arcsArena ⟨arcsEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature
    (fun _ p η => violationSet p.1 p.2 η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.PlanarCHSHViolationArcs
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev volumeArena : Arena where
  signature := setSignature
  Law r := ∀ {α β η : ℝ}, α ∈ Icc 0 π → β ∈ Icc 0 π → η ∈ Icc 0 1 →
    (volume (r.readout () ⟨α, β⟩ η)).toReal / π =
      if 1 < η * radius α β then 4 * halfWidth α β η / π else 0

private def volumeRejected : Realization setSignature :=
  realize setSignature (fun _ _ _ => Ioo 0 π) (fun e => nomatch e)

private theorem volume_rejected : ¬ volumeArena.Law volumeRejected := by
  intro bad
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have h := bad (η := 0) h0 h0 ⟨le_rfl, zero_le_one⟩
  change (volume (Ioo (0 : ℝ) π)).toReal / π = _ at h
  rw [volume_Ioo, sub_zero, ENNReal.toReal_ofReal pi_pos.le, div_self pi_ne_zero] at h
  norm_num at h

def volumeEvidence : Registration volumeArena (type_of% @violationSet_normalized_volume) where
  actual := setActual
  bridge := Iff.rfl
  variation := ⟨@violationSet_normalized_volume, volumeRejected, volume_rejected⟩
  sensitivity := sensitivity volumeArena.Law setActual volumeRejected volume_rejected
  dependence := set_dependence

def volumeRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@violationSet_normalized_volume) (Realization setSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.volumeUnit
  realizationName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.volumeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨volumeArena⟩
  objectArena := .source ⟨volumeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source volumeArena ⟨volumeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature
    (fun _ p η => violationSet p.1 p.2 η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.PlanarCHSHViolationArcs
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn",
        "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev intervalVolumeArena : Arena where
  signature := setSignature
  Law r := ∀ α β η start : ℝ,
    (volume {θ ∈ Ico start (start + π) | 2 < maxScore α β η θ}).toReal / π =
      (volume (r.readout () ⟨α, β⟩ η)).toReal / π

private theorem interval_volume_rejected : ¬ intervalVolumeArena.Law volumeRejected := by
  intro bad
  have h := bad 0 0 0 0
  have hempty : {θ ∈ Ico (0 : ℝ) (0 + π) | 2 < maxScore 0 0 0 θ} = ∅ := by
    norm_num [maxScore, singleMinus, correlator]
  change (volume {θ ∈ Ico (0 : ℝ) (0 + π) | 2 < maxScore 0 0 0 θ}).toReal / π =
    (volume (Ioo (0 : ℝ) π)).toReal / π at h
  rw [hempty, measure_empty, ENNReal.toReal_zero, zero_div, volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal pi_pos.le, div_self pi_ne_zero] at h
  exact zero_ne_one h

def intervalVolumeEvidence :
    Registration intervalVolumeArena (type_of% @violationInterval_normalized_volume) where
  actual := setActual
  bridge := Iff.rfl
  variation := ⟨@violationInterval_normalized_volume, volumeRejected, interval_volume_rejected⟩
  sensitivity := sensitivity intervalVolumeArena.Law setActual volumeRejected interval_volume_rejected
  dependence := set_dependence

def intervalVolumeRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@violationInterval_normalized_volume) (Realization setSignature) Unit Unit := {
  unitName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.intervalVolumeUnit
  realizationName := `Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs.intervalVolumeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨intervalVolumeArena⟩
  objectArena := .source ⟨intervalVolumeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source intervalVolumeArena ⟨intervalVolumeEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize setSignature
    (fun _ p η => violationSet p.1 p.2 η) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.PlanarCHSHViolationArcs
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.QuantumBounds.PlanarCHSHViolationArcs
