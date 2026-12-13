import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQutritPositivity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Registrations for the negative qutrit floor and cutoff. -/

set_option autoImplicit false
open scoped ComplexOrder

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQutritPositivity

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private theorem cutoff_pos : 0 < negativeQutritCutoff := by
  have h : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold negativeQutritCutoff
  linarith

private theorem cutoff_lt_quarter : negativeQutritCutoff < 1 / 4 := by
  have h : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold negativeQutritCutoff
  linarith

private abbrev floorValue (u : ℝ) : ℝ := (1 - 4 * u * negativeQutritSlope) / 16

private theorem cutoff_floor : floorValue negativeQutritCutoff = 0 := by
  unfold floorValue negativeQutritCutoff negativeQutritSlope
  nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem quarter_floor_neg : floorValue (1 / 4) < 0 := by
  unfold floorValue negativeQutritSlope
  have h : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  linarith only [h]

namespace Floor

private abbrev Params := Σ _ : Bool, Matrix Site Site ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ p u => pairing (normalizedChoi p.1 (-u)) p.2) (fun a => nomatch a)

private def frozenQuarter : Realization signature :=
  realize signature (fun _ p _ => pairing (normalizedChoi p.1 (-(1 / 4 : ℝ))) p.2)
    (fun a => nomatch a)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨A, hr, hn, hp⟩ := negative_qutrit_choi_witness_unit true (1 / 4)
  have hcut := negative_normalizedChoi_rank_three_floor true negativeQutritCutoff
    cutoff_pos.le A hr.le
  change ((frobSq A * floorValue negativeQutritCutoff : ℝ) : ℂ) ≤
    pairing (normalizedChoi true (-negativeQutritCutoff)) A at hcut
  rw [hn, one_mul, cutoff_floor, Complex.ofReal_zero] at hcut
  refine ⟨⟨true, A⟩, negativeQutritCutoff, 1 / 4, ?_⟩
  change pairing (normalizedChoi true (-negativeQutritCutoff)) A ≠
    pairing (normalizedChoi true (-(1 / 4 : ℝ))) A
  intro heq
  rw [heq, hp] at hcut
  exact quarter_floor_neg.not_ge (Complex.zero_le_real.mp hcut)

private abbrev floorArena : Arena where
  signature := signature
  Law R := ∀ (c : Bool) (u : ℝ) (_hu : 0 ≤ u) (A : Matrix Site Site ℂ) (_hr : A.rank ≤ 3),
    ((frobSq A * floorValue u : ℝ) : ℂ) ≤ R.readout () ⟨c, A⟩ u

private theorem frozenQuarter_fails_floor : ¬ floorArena.Law frozenQuarter := by
  intro h
  obtain ⟨A, hr, hn, hp⟩ := negative_qutrit_choi_witness_unit true (1 / 4)
  have htest := h true negativeQutritCutoff cutoff_pos.le A hr.le
  change ((frobSq A * floorValue negativeQutritCutoff : ℝ) : ℂ) ≤
    pairing (normalizedChoi true (-(1 / 4 : ℝ))) A at htest
  rw [hn, one_mul, cutoff_floor, Complex.ofReal_zero, hp] at htest
  exact quarter_floor_neg.not_ge (Complex.zero_le_real.mp htest)

def floorSourceRegistration :
    Registration floorArena (type_of% (@negative_normalizedChoi_rank_three_floor)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨negative_normalizedChoi_rank_three_floor, frozenQuarter, frozenQuarter_fails_floor⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    floorArena.Law actual frozenQuarter frozenQuarter_fails_floor
  dependence := dependence

def negativeNormalizedChoiRankThreeFloorAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@negative_normalizedChoi_rank_three_floor) (Realization signature) Unit Unit where
  unitName := .str ``floorSourceRegistration "unit"
  realizationName := ``floorSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨floorArena⟩
  objectArena := .source ⟨floorArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source floorArena ⟨floorSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p u => pairing (normalizedChoi p.1 (-u)) p.2)
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQutritPositivity
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev minArena : Arena where
  signature := signature
  Law R := ∀ (c : Bool) (u : ℝ) (_hu : 0 ≤ u),
    IsLeast {z : ℂ | ∃ A : Matrix Site Site ℂ, A.rank ≤ 3 ∧ frobSq A = 1 ∧
      R.readout () ⟨c, A⟩ u = z} ((floorValue u : ℝ) : ℂ)

private theorem frozenQuarter_fails_min : ¬ minArena.Law frozenQuarter := by
  intro h
  obtain ⟨A, hr, hn, hp⟩ := negative_qutrit_choi_witness_unit true (1 / 4)
  have htest : ((floorValue negativeQutritCutoff : ℝ) : ℂ) ≤ ((floorValue (1 / 4) : ℝ) : ℂ) :=
    (h true negativeQutritCutoff cutoff_pos.le).2 ⟨A, hr.le, hn, hp⟩
  rw [cutoff_floor, Complex.ofReal_zero] at htest
  exact quarter_floor_neg.not_ge (Complex.zero_le_real.mp htest)

def minSourceRegistration :
    Registration minArena (type_of% (@negative_normalizedChoi_rank_three_min)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨negative_normalizedChoi_rank_three_min, frozenQuarter, frozenQuarter_fails_min⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    minArena.Law actual frozenQuarter frozenQuarter_fails_min
  dependence := dependence

def negativeNormalizedChoiRankThreeMinAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@negative_normalizedChoi_rank_three_min) (Realization signature) Unit Unit where
  unitName := .str ``minSourceRegistration "unit"
  realizationName := ``minSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨minArena⟩
  objectArena := .source ⟨minArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minArena ⟨minSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p u => pairing (normalizedChoi p.1 (-u)) p.2)
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQutritPositivity
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Floor

namespace Cutoff

private abbrev Input := Matrix (Fin 3 × Site) (Fin 3 × Site) ℂ
private abbrev Params := Σ _ : Bool, Input

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => Input)

private def actual : Realization signature :=
  realize signature (fun _ p u => amplify 3 p.1 (-u) p.2) (fun a => nomatch a)

private def frozenCutoff : Realization signature :=
  realize signature (fun _ p _ => amplify 3 p.1 (-negativeQutritCutoff) p.2)
    (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : Bool) (u : ℝ) (_hu : 0 ≤ u),
    (∀ M : Input, M.PosSemidef → (R.readout () ⟨c, M⟩ u).PosSemidef) ↔
      u ≤ negativeQutritCutoff

private theorem cutoff_preserves_psd (c : Bool) :
    ∀ M : Input, M.PosSemidef → (amplify 3 c (-negativeQutritCutoff) M).PosSemidef :=
  (negative_qutrit_amplification_iff c negativeQutritCutoff cutoff_pos.le).mpr le_rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  have hfailure : ¬ ∀ M : Input, M.PosSemidef → (amplify 3 true (-(1 / 4 : ℝ)) M).PosSemidef := by
    intro h
    exact cutoff_lt_quarter.not_ge
      ((negative_qutrit_amplification_iff true (1 / 4) (by norm_num)).mp h)
  obtain ⟨M, hM⟩ := not_forall.mp hfailure
  rw [not_imp] at hM
  refine ⟨⟨true, M⟩, negativeQutritCutoff, 1 / 4, ?_⟩
  change amplify 3 true (-negativeQutritCutoff) M ≠ amplify 3 true (-(1 / 4 : ℝ)) M
  intro heq
  exact hM.2 (heq ▸ cutoff_preserves_psd true M hM.1)

private theorem frozenCutoff_fails : ¬ arena.Law frozenCutoff := by
  intro h
  exact cutoff_lt_quarter.not_ge ((h true (1 / 4) (by norm_num)).mp (cutoff_preserves_psd true))

def cutoffSourceRegistration :
    Registration arena (type_of% (@negative_qutrit_amplification_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨negative_qutrit_amplification_iff, frozenCutoff, frozenCutoff_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual frozenCutoff frozenCutoff_fails
  dependence := dependence

def negativeQutritAmplificationAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@negative_qutrit_amplification_iff) (Realization signature) Unit Unit where
  unitName := .str ``cutoffSourceRegistration "unit"
  realizationName := ``cutoffSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨cutoffSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p u => amplify 3 p.1 (-u) p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQutritPositivity
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cutoff

namespace Attainment

private abbrev Input := Matrix Site Site ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : Bool, Input) (fun _ => ℝ) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ p u => pairing (normalizedChoi p.1 (-u)) p.2) (fun a => nomatch a)

private def frozenZero : Realization signature :=
  realize signature (fun _ p _ => pairing (normalizedChoi p.1 0) p.2)
    (fun a => nomatch a)

private theorem pairing_at_zero (c : Bool) (A : Input) :
    pairing (normalizedChoi c 0) A = ((frobSq A / 16 : ℝ) : ℂ) := by
  obtain ⟨B, _, hn, hp⟩ := normalized_rank_test c 0 A
  simpa only [← hn, zero_mul, zero_div, sub_zero] using hp

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨A, _, hn, hcutoff⟩ := negative_qutrit_choi_witness_at_cutoff true
  refine ⟨⟨true, A⟩, 0, negativeQutritCutoff, ?_⟩
  change pairing (normalizedChoi true (-(0 : ℝ))) A ≠
    pairing (normalizedChoi true (-negativeQutritCutoff)) A
  rw [neg_zero, pairing_at_zero, hn, hcutoff]
  norm_num

private abbrev unitArena : Arena where
  signature := signature
  Law R := ∀ (c : Bool) (u : ℝ),
    ∃ A : Input, A.rank = 3 ∧ frobSq A = 1 ∧
      R.readout () ⟨c, A⟩ u = ((floorValue u : ℝ) : ℂ)

private theorem frozenZeroFailsUnit : ¬ unitArena.Law frozenZero := by
  intro h
  obtain ⟨A, _, hn, hp⟩ := h true negativeQutritCutoff
  change pairing (normalizedChoi true 0) A = _ at hp
  rw [pairing_at_zero, hn, cutoff_floor] at hp
  norm_num at hp

def unitSourceRegistration :
    Registration unitArena (type_of% (@negative_qutrit_choi_witness_unit)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨negative_qutrit_choi_witness_unit, frozenZero, frozenZeroFailsUnit⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    unitArena.Law actual frozenZero frozenZeroFailsUnit
  dependence := dependence


def negativeQutritChoiWitnessUnitAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@negative_qutrit_choi_witness_unit) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ p u => pairing (normalizedChoi p.1 (-u)) p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQutritPositivity
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cutoffArena : Arena where
  signature := signature
  Law R := ∀ c : Bool, ∃ A : Input, A.rank = 3 ∧ frobSq A = 1 ∧
    R.readout () ⟨c, A⟩ negativeQutritCutoff = 0

private theorem frozenZeroFailsCutoff : ¬ cutoffArena.Law frozenZero := by
  intro h
  obtain ⟨A, _, hn, hp⟩ := h true
  change pairing (normalizedChoi true 0) A = 0 at hp
  rw [pairing_at_zero, hn] at hp
  norm_num at hp

def cutoffWitnessSourceRegistration :
    Registration cutoffArena (type_of% (@negative_qutrit_choi_witness_at_cutoff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨negative_qutrit_choi_witness_at_cutoff, frozenZero, frozenZeroFailsCutoff⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    cutoffArena.Law actual frozenZero frozenZeroFailsCutoff
  dependence := dependence


def negativeQutritChoiWitnessAtCutoffAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@negative_qutrit_choi_witness_at_cutoff) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ p u => pairing (normalizedChoi p.1 (-u)) p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQutritPositivity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Attainment

end

end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQutritPositivity
