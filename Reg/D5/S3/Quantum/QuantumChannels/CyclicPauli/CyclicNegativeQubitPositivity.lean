import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQubitPositivity
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! Source registrations for the sharp negative ray and the signed qubit interval. -/

set_option autoImplicit false
open scoped ComplexOrder

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQubitPositivity

namespace Floor

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev FloorParams := Σ _ : Bool, Matrix Site Site ℂ

private abbrev floorSignature : Signature where
  Params := FloorParams
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def floorActual : Realization floorSignature :=
  realize floorSignature (fun _ p u => pairing (normalizedChoi p.1 (-u)) p.2)
    (fun a => nomatch a)

private def floorRejected : Realization floorSignature :=
  realize floorSignature (fun _ p _ => pairing (normalizedChoi p.1 (-(1 / 4))) p.2)
    (fun a => nomatch a)

private abbrev floorArena : Arena where
  signature := floorSignature
  Law R := ∀ (c : Bool) (u : ℝ) (_hu : 0 ≤ u) (A : Matrix Site Site ℂ) (_hr : A.rank ≤ 2),
    ((frobSq A * ((1 - 4 * u * negativeSlope) / 16) : ℝ) : ℂ) ≤ R.readout () ⟨c, A⟩ u

private theorem pairingAtZero (c : Bool) (A : Matrix Site Site ℂ) :
    pairing (normalizedChoi c 0) A = ((frobSq A / 16 : ℝ) : ℂ) := by
  obtain ⟨B, _, hnorm, hpair⟩ := normalized_rank_test c 0 A
  simpa [hnorm] using hpair

private theorem quarterFixture (c : Bool) :
    ∃ A : Matrix Site Site ℂ, A.rank = 2 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi c 0) A = ((1 / 16 : ℝ) : ℂ) ∧
      pairing (normalizedChoi c (-(1 / 4))) A = (((1 - Real.sqrt 13) / 64 : ℝ) : ℂ) := by
  obtain ⟨A, hr, hn, hquarter⟩ := negative_choi_witness_unit c (1 / 4)
  refine ⟨A, hr, hn, ?_, ?_⟩
  · rw [pairingAtZero, hn]
  · rw [hquarter, negativeSlope]
    apply congrArg Complex.ofReal
    ring

private theorem quarterDrop : (1 - Real.sqrt 13) / 64 < (1 / 16 : ℝ) := by
  linarith [Real.sqrt_nonneg (13 : ℝ)]

private theorem floorDependence : ObservationalDependence floorSignature floorActual := by
  intro role
  obtain ⟨A, _, _, hzero, hquarter⟩ := quarterFixture true
  refine ⟨⟨true, A⟩, 0, 1 / 4, ?_⟩
  change pairing (normalizedChoi true (-0)) A ≠ pairing (normalizedChoi true (-(1 / 4))) A
  rw [neg_zero, hzero, hquarter]
  exact fun h => quarterDrop.ne (Complex.ofReal_injective h.symm)

private theorem floorRejectedFails : ¬ floorArena.Law floorRejected := by
  intro h
  obtain ⟨A, hr, hn, _, hquarter⟩ := quarterFixture true
  have test := h true 0 le_rfl A hr.le
  change ((frobSq A * ((1 - 4 * 0 * negativeSlope) / 16) : ℝ) : ℂ) ≤
    pairing (normalizedChoi true (-(1 / 4))) A at test
  rw [hn, hquarter, Complex.real_le_real] at test
  exact quarterDrop.not_ge (by simpa using test)

def floorSourceRegistration :
    Registration floorArena (type_of% (@negative_normalizedChoi_rank_two_floor)) where
  actual := floorActual
  bridge := Iff.rfl
  variation := ⟨negative_normalizedChoi_rank_two_floor, floorRejected, floorRejectedFails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨floorRejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, floorRejectedFails⟩
    · intro a
      exact nomatch a
  dependence := floorDependence

def negativeNormalizedChoiRankTwoFloorAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@negative_normalizedChoi_rank_two_floor) (Realization floorSignature) Unit Unit where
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
  readout := some (realize floorSignature (fun _ p u => pairing (normalizedChoi p.1 (-u)) p.2)
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQubitPositivity
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Abstract u inside the negation on the inequality's right.
      stateOperand := some #["fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms negative_normalizedChoi_rank_two_floor
#print axioms quarterFixture
#print axioms floorSourceRegistration
#print axioms negativeNormalizedChoiRankTwoFloorAudit

end

end Floor

namespace SignedInterval

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Input := Matrix (Fin 2 × Site) (Fin 2 × Site) ℂ

private abbrev signature : Signature where
  Params := Input
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Input
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ M t => amplify 2 true t M) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ M _ => amplify 2 true sharpCutoff M) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ t : ℝ,
    (∀ M : Input, M.PosSemidef → (R.readout () M t).PosSemidef) ↔
      (3 - Real.sqrt 13) / 4 ≤ t ∧ t ≤ (5 - Real.sqrt 17) / 4

private theorem cutoffPreservesPsd (M : Input) (hM : M.PosSemidef) :
    (amplify 2 true sharpCutoff M).PosSemidef := by
  apply (cyclic_qubit_amplification_signed_iff sharpCutoff).mpr _ M hM
  constructor
  · have hl : 3 < Real.sqrt 13 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hr : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    unfold sharpCutoff
    linarith
  · exact le_rfl

private theorem quarter_above_cutoff : sharpCutoff < 1 / 4 := by
  have hs : 4 < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold sharpCutoff
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  have hfailure : ¬ ∀ M : Input, M.PosSemidef → (amplify 2 true (1 / 4) M).PosSemidef :=
    fun h => quarter_above_cutoff.not_ge ((cyclic_qubit_amplification_signed_iff _).mp h).2
  obtain ⟨M, hM⟩ := not_forall.mp hfailure
  rw [not_imp] at hM
  refine ⟨M, sharpCutoff, 1 / 4, ?_⟩
  change amplify 2 true sharpCutoff M ≠ amplify 2 true (1 / 4) M
  intro heq
  exact hM.2 (heq ▸ cutoffPreservesPsd M hM.1)

private theorem rejectedFails : ¬ arena.Law rejected := by
  intro h
  exact quarter_above_cutoff.not_ge ((h (1 / 4)).mp cutoffPreservesPsd).2

def signedSourceRegistration :
    Registration arena (type_of% (@cyclic_qubit_amplification_signed_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cyclic_qubit_amplification_signed_iff, rejected, rejectedFails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejectedFails⟩
      · intro j hj
        exact (hj (Subsingleton.elim j i)).elim
      · funext a
        exact nomatch a
    · intro a
      exact nomatch a
  dependence := dependence

def signedIntervalAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cyclic_qubit_amplification_signed_iff) (Realization signature) Unit Unit where
  unitName := .str ``signedSourceRegistration "unit"
  realizationName := ``signedSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨signedSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ M t => amplify 2 true t M) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQubitPositivity
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Select t in the amplification term and retain the matrix binder as its parameter.
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end SignedInterval

namespace Attainment

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Input := Matrix Site Site ℂ

private abbrev signature : Signature where
  Params := Σ _ : Bool, Input
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p u => pairing (normalizedChoi p.1 (-u)) p.2)
    (fun a => nomatch a)

private def frozen : Realization signature :=
  realize signature (fun _ p _ => pairing (normalizedChoi p.1 0) p.2)
    (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : Bool) (u : ℝ),
    ∃ A : Input, A.rank = 2 ∧ frobSq A = 1 ∧
      R.readout () ⟨c, A⟩ u = (((1 - 4 * u * negativeSlope) / 16 : ℝ) : ℂ)

private theorem pairing_at_zero (c : Bool) (A : Input) :
    pairing (normalizedChoi c 0) A = ((frobSq A / 16 : ℝ) : ℂ) := by
  obtain ⟨B, _, hn, hp⟩ := normalized_rank_test c 0 A
  simpa only [← hn, zero_mul, zero_div, sub_zero] using hp

private theorem quarterValue_ne_zeroScaleValue :
    (((1 - 4 * (1 / 4 : ℝ) * negativeSlope) / 16 : ℝ) : ℂ) ≠ ((1 / 16 : ℝ) : ℂ) := by
  intro h
  have hs : 0 < negativeSlope := by unfold negativeSlope; positivity
  linarith [Complex.ofReal_injective h]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨A, _, hnorm, hvalue⟩ := negative_choi_witness_unit true (1 / 4)
  refine ⟨⟨true, A⟩, 0, 1 / 4, ?_⟩
  change pairing (normalizedChoi true (-(0 : ℝ))) A ≠
    pairing (normalizedChoi true (-(1 / 4 : ℝ))) A
  rw [neg_zero, pairing_at_zero, hnorm, hvalue]
  exact quarterValue_ne_zeroScaleValue.symm

private theorem frozenFails : ¬ arena.Law frozen := by
  intro h
  obtain ⟨A, _, hnorm, hvalue⟩ := h true (1 / 4)
  change pairing (normalizedChoi true 0) A =
    (((1 - 4 * (1 / 4 : ℝ) * negativeSlope) / 16 : ℝ) : ℂ) at hvalue
  rw [pairing_at_zero, hnorm] at hvalue
  exact quarterValue_ne_zeroScaleValue hvalue.symm

def witnessSourceRegistration : Registration arena (type_of% (@negative_choi_witness_unit)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨negative_choi_witness_unit, frozen, frozenFails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨frozen, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, frozenFails⟩
    · intro a
      exact nomatch a
  dependence := dependence

def negativeChoiWitnessUnitAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@negative_choi_witness_unit) (Realization signature) Unit Unit where
  unitName := .str ``witnessSourceRegistration "unit"
  realizationName := ``witnessSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨witnessSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p u => pairing (normalizedChoi p.1 (-u)) p.2)
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQubitPositivity
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Select u inside the negated scale on the final equality's left.
      stateOperand := some #["fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Attainment

namespace NegativeRay

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Input := Matrix (Fin 2 × Site) (Fin 2 × Site) ℂ
private abbrev Params := Σ _ : Bool, Input

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℝ) (fun _ => Input)

private def actual : Realization signature :=
  realize signature (fun _ p u => amplify 2 p.1 (-u) p.2) (fun a => nomatch a)

private def frozenZero : Realization signature :=
  realize signature (fun _ p _ => amplify 2 p.1 (-(0 : ℝ)) p.2) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : Bool) (u : ℝ) (_hu : 0 ≤ u),
    (∀ M : Input, M.PosSemidef → (R.readout () ⟨c, M⟩ u).PosSemidef) ↔
      u ≤ (Real.sqrt 13 - 3) / 4

private theorem zero_le_cutoff : 0 ≤ (Real.sqrt 13 - 3) / 4 := by
  have hs : 3 < Real.sqrt 13 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

private theorem cutoff_lt_quarter : (Real.sqrt 13 - 3) / 4 < 1 / 4 := by
  have hs : Real.sqrt 13 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private theorem zero_preserves_psd (c : Bool) :
    ∀ M : Input, M.PosSemidef → (amplify 2 c (-(0 : ℝ)) M).PosSemidef :=
  (negative_qubit_amplification_iff c 0 le_rfl).mpr zero_le_cutoff

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  have hfailure : ¬ ∀ M : Input, M.PosSemidef → (amplify 2 true (-(1 / 4 : ℝ)) M).PosSemidef := by
    intro h
    exact cutoff_lt_quarter.not_ge
      ((negative_qubit_amplification_iff true (1 / 4) (by norm_num)).mp h)
  obtain ⟨M, hM⟩ := not_forall.mp hfailure
  rw [not_imp] at hM
  refine ⟨⟨true, M⟩, 0, 1 / 4, ?_⟩
  change amplify 2 true (-(0 : ℝ)) M ≠ amplify 2 true (-(1 / 4 : ℝ)) M
  intro heq
  exact hM.2 (heq ▸ zero_preserves_psd true M hM.1)

private theorem frozenZeroFails : ¬ arena.Law frozenZero := by
  intro h
  exact cutoff_lt_quarter.not_ge ((h true (1 / 4) (by norm_num)).mp (zero_preserves_psd true))

def sourceRegistration : Registration arena (type_of% (@negative_qubit_amplification_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨negative_qubit_amplification_iff, frozenZero, frozenZeroFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual frozenZero frozenZeroFails
  dependence := dependence

def negativeQubitAmplificationAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@negative_qubit_amplification_iff) (Realization signature) Unit Unit where
  unitName := .str ``sourceRegistration "unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p u => amplify 2 p.1 (-u) p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQubitPositivity
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Abstract u within the signed scale so the readout retains the negative ray.
      stateOperand := some #["fn", "arg", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end NegativeRay

end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQubitPositivity
