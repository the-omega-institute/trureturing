import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicPositiveQutritPositivity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source registrations for the positive qutrit Choi floor and amplification cutoff. -/

set_option autoImplicit false
open scoped ComplexOrder

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicPositiveQutritPositivity

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private abbrev cutoff : ℝ := (7 - Real.sqrt 33) / 8

namespace Floor

private abbrev Input := Matrix Site Site ℂ

private abbrev readoutSignature : Signature :=
  signature Input (fun _ => ℝ) (fun _ => ℂ)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ A t => pairing (normalizedChoi true t) A) (fun a => nomatch a)

private def frozen : Realization readoutSignature :=
  realize readoutSignature (fun _ A _ => pairing (normalizedChoi true cutoff) A) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ (t : ℝ) (_ht : 0 ≤ t) (A : Input) (_hr : A.rank ≤ 3),
    ((frobSq A * ((1 - 4 * t * ((7 + Real.sqrt 33) / 8)) / 16) : ℝ) : ℂ) ≤
      R.readout () A t

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro role
  obtain ⟨A, _, hn, hcutoff⟩ := positiveQutritEndpoint_at_cutoff
  obtain ⟨_, _, hnorm, hzero⟩ := normalized_rank_test true 0 A
  refine ⟨A, 0, cutoff, ?_⟩
  change pairing (normalizedChoi true 0) A ≠ pairing (normalizedChoi true cutoff) A
  rw [hcutoff, hzero, ← hnorm, hn]
  norm_num

private theorem frozenFails : ¬ arena.Law frozen := by
  intro h
  obtain ⟨A, hr, hn, hcutoff⟩ := positiveQutritEndpoint_at_cutoff
  have htest := h 0 le_rfl A hr.le
  change ((frobSq A * ((1 - 4 * 0 * ((7 + Real.sqrt 33) / 8)) / 16) : ℝ) : ℂ) ≤
    pairing (normalizedChoi true cutoff) A at htest
  rw [hcutoff, hn, ← Complex.ofReal_zero, Complex.real_le_real] at htest
  norm_num at htest

def floorSourceRegistration : Registration arena (type_of% (@positive_normalizedChoi_rank_three_floor)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨positive_normalizedChoi_rank_three_floor, frozen, frozenFails⟩
  sensitivity := sensitivity arena.Law actual frozen frozenFails
  dependence := dependence

def positiveNormalizedChoiRankThreeFloorAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@positive_normalizedChoi_rank_three_floor) (Realization readoutSignature) Unit Unit where
  unitName := .str ``floorSourceRegistration "unit"
  realizationName := ``floorSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨floorSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ A t => pairing (normalizedChoi true t) A)
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicPositiveQutritPositivity
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Select t inside normalizedChoi on the right of the inequality.
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Floor

namespace Amplification

private abbrev Input := Matrix (Fin 3 × Site) (Fin 3 × Site) ℂ

private abbrev readoutSignature : Signature :=
  signature Input (fun _ => ℝ) (fun _ => Input)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ M t => amplify 3 true t M) (fun a => nomatch a)

private def frozen : Realization readoutSignature :=
  realize readoutSignature (fun _ M _ => amplify 3 true cutoff M) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ (t : ℝ) (_ht : 0 ≤ t),
    (∀ M : Input, M.PosSemidef → (R.readout () M t).PosSemidef) ↔ t ≤ cutoff

private theorem cutoffPreservesPsd :
    ∀ M : Input, M.PosSemidef → (amplify 3 true cutoff M).PosSemidef := by
  have hs : Real.sqrt 33 < 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hc : 0 ≤ cutoff := by unfold cutoff; linarith
  exact (positive_qutrit_amplification_iff cutoff hc).mpr le_rfl

private theorem cutoff_lt_quarter : cutoff < 1 / 4 := by
  have hs : 5 < Real.sqrt 33 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold cutoff
  linarith

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro role
  have hfailure : ¬ ∀ M : Input, M.PosSemidef → (amplify 3 true (1 / 4) M).PosSemidef := by
    rw [amplify_psd_iff_rank_test]
    intro h
    obtain ⟨A, hr, _, hpair⟩ := positiveQutritEndpoint_unit (1 / 4)
    have htest := h A hr.le
    rw [hpair, Complex.zero_le_real] at htest
    have hs : 5 < Real.sqrt 33 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  obtain ⟨M, hM⟩ := not_forall.mp hfailure
  rw [not_imp] at hM
  refine ⟨M, cutoff, 1 / 4, ?_⟩
  change amplify 3 true cutoff M ≠ amplify 3 true (1 / 4) M
  intro heq
  exact hM.2 (heq ▸ cutoffPreservesPsd M hM.1)

private theorem frozenFails : ¬ arena.Law frozen := by
  intro h
  exact cutoff_lt_quarter.not_ge ((h (1 / 4) (by norm_num)).mp cutoffPreservesPsd)

def amplificationSourceRegistration : Registration arena (type_of% (@positive_qutrit_amplification_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨positive_qutrit_amplification_iff, frozen, frozenFails⟩
  sensitivity := sensitivity arena.Law actual frozen frozenFails
  dependence := dependence

def positiveQutritAmplificationAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@positive_qutrit_amplification_iff) (Realization readoutSignature) Unit Unit where
  unitName := .str ``amplificationSourceRegistration "unit"
  realizationName := ``amplificationSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨amplificationSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ M t => amplify 3 true t M) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicPositiveQutritPositivity
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Select t in amplify and retain the input matrix as the parameter.
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Amplification

namespace Attainment

private abbrev Input := Matrix Site Site ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Input) (fun _ => ℝ) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ A t => pairing (normalizedChoi true t) A) (fun a => nomatch a)

private def frozenZero : Realization signature :=
  realize signature (fun _ A _ => pairing (normalizedChoi true 0) A)
    (fun a => nomatch a)

private theorem pairing_at_zero (A : Input) :
    pairing (normalizedChoi true 0) A = ((frobSq A / 16 : ℝ) : ℂ) := by
  obtain ⟨B, _, hn, hp⟩ := normalized_rank_test true 0 A
  simpa only [← hn, zero_mul, zero_div, sub_zero] using hp

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨A, _, hn, hcutoff⟩ := positiveQutritEndpoint_at_cutoff
  refine ⟨A, 0, cutoff, ?_⟩
  change pairing (normalizedChoi true 0) A ≠
    pairing (normalizedChoi true cutoff) A
  rw [pairing_at_zero, hn, hcutoff]
  norm_num

private theorem unitValue_at_cutoff :
    (1 - 4 * cutoff * ((7 + Real.sqrt 33) / 8)) / 16 = 0 := by
  unfold cutoff
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]

private abbrev unitArena : Arena where
  signature := signature
  Law R := ∀ t : ℝ,
    ∃ A : Input, A.rank = 3 ∧ frobSq A = 1 ∧
      R.readout () A t = (((1 - 4 * t * ((7 + Real.sqrt 33) / 8)) / 16 : ℝ) : ℂ)

private theorem frozenZeroFailsUnit : ¬ unitArena.Law frozenZero := by
  intro h
  obtain ⟨A, _, hn, hp⟩ := h cutoff
  change pairing (normalizedChoi true 0) A = _ at hp
  rw [pairing_at_zero, hn, unitValue_at_cutoff] at hp
  norm_num at hp

def unitSourceRegistration :
    Registration unitArena (type_of% (@positiveQutritEndpoint_unit)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨positiveQutritEndpoint_unit, frozenZero, frozenZeroFailsUnit⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    unitArena.Law actual frozenZero frozenZeroFailsUnit
  dependence := dependence


def positiveQutritEndpointUnitAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@positiveQutritEndpoint_unit) (Realization signature) Unit Unit where
  unitName := .str ``unitSourceRegistration "unit"
  realizationName := ``unitSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨unitArena⟩
  objectArena := .source ⟨unitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source unitArena ⟨unitSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ A t => pairing (normalizedChoi true t) A) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicPositiveQutritPositivity
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cutoffArena : Arena where
  signature := signature
  Law R := ∃ A : Input, A.rank = 3 ∧ frobSq A = 1 ∧
    R.readout () A cutoff = 0

private theorem frozenZeroFailsCutoff : ¬ cutoffArena.Law frozenZero := by
  intro h
  obtain ⟨A, _, hn, hp⟩ := h
  change pairing (normalizedChoi true 0) A = 0 at hp
  rw [pairing_at_zero, hn] at hp
  norm_num at hp

def cutoffWitnessSourceRegistration :
    Registration cutoffArena (type_of% (@positiveQutritEndpoint_at_cutoff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨positiveQutritEndpoint_at_cutoff, frozenZero, frozenZeroFailsCutoff⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    cutoffArena.Law actual frozenZero frozenZeroFailsCutoff
  dependence := dependence


def positiveQutritEndpointAtCutoffAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@positiveQutritEndpoint_at_cutoff) (Realization signature) Unit Unit where
  unitName := .str ``cutoffWitnessSourceRegistration "unit"
  realizationName := ``cutoffWitnessSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨cutoffArena⟩
  objectArena := .source ⟨cutoffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cutoffArena ⟨cutoffWitnessSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ A t => pairing (normalizedChoi true t) A) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicPositiveQutritPositivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attainment

end

end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicPositiveQutritPositivity
