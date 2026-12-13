import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritPositivity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-equivalence registration for the signed qutrit PSD interval. -/

set_option autoImplicit false
open scoped ComplexOrder

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritPositivity

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Input := Matrix (Fin 3 × Site) (Fin 3 × Site) ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Input (fun _ => ℝ) (fun _ => Input)

private def actual : Realization signature :=
  realize signature (fun _ M t => amplify 3 true t M) (fun a => nomatch a)

private def frozenZero : Realization signature :=
  realize signature (fun _ M _ => amplify 3 true 0 M) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ t : ℝ,
    (∀ M : Input, M.PosSemidef → (R.readout () M t).PosSemidef) ↔
      (Real.sqrt 2 - 2) / 4 ≤ t ∧ t ≤ (7 - Real.sqrt 33) / 8

private theorem zeroPreservesPsd : ∀ M : Input, M.PosSemidef → (amplify 3 true 0 M).PosSemidef := by
  apply (cyclic_qutrit_amplification_signed_iff 0).mpr
  constructor
  · have hs : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  · have hs : Real.sqrt 33 < 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith

private theorem quarterAboveCutoff : (7 - Real.sqrt 33) / 8 < 1 / 4 := by
  have hs : 5 < Real.sqrt 33 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  have hfailure : ¬ ∀ M : Input, M.PosSemidef → (amplify 3 true (1 / 4) M).PosSemidef :=
    fun h => quarterAboveCutoff.not_ge ((cyclic_qutrit_amplification_signed_iff _).mp h).2
  obtain ⟨M, hM⟩ := not_forall.mp hfailure
  rw [not_imp] at hM
  refine ⟨M, 0, 1 / 4, ?_⟩
  change amplify 3 true 0 M ≠ amplify 3 true (1 / 4) M
  intro heq
  exact hM.2 (heq ▸ zeroPreservesPsd M hM.1)

private theorem frozenZeroFails : ¬ arena.Law frozenZero := by
  intro h
  exact quarterAboveCutoff.not_ge ((h (1 / 4)).mp zeroPreservesPsd).2

def signedSourceRegistration :
    Registration arena (type_of% (@cyclic_qutrit_amplification_signed_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cyclic_qutrit_amplification_signed_iff, frozenZero, frozenZeroFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ frozenZeroFails
  dependence := dependence

def signedIntervalAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cyclic_qutrit_amplification_signed_iff) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ M t => amplify 3 true t M) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritPositivity
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Keep the PSD input matrix as a parameter and select t in the amplification.
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace EndpointWitnesses

private abbrev leftCutoff : ℝ := (Real.sqrt 2 - 2) / 4
private abbrev rightCutoff : ℝ := (7 - Real.sqrt 33) / 8

private abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Fin 2
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Matrix ChoiIndex ChoiIndex ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ t => normalizedChoi true t) (fun a => nomatch a)

private def freezeAtZero (i : Fin 2) : Realization signature :=
  realize signature (fun j _ t => normalizedChoi true (if j = i then 0 else t))
    (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∃ A : Matrix Site Site ℂ, A.rank = 3 ∧ frobSq A = 1 ∧
      pairing (R.readout 0 () leftCutoff) A = 0) ∧
    (∃ A : Matrix Site Site ℂ, A.rank = 3 ∧ frobSq A = 1 ∧
      pairing (R.readout 1 () rightCutoff) A = 0)

private theorem pairing_at_zero (A : Matrix Site Site ℂ) :
    pairing (normalizedChoi true 0) A = ((frobSq A / 16 : ℝ) : ℂ) := by
  obtain ⟨B, _, hn, hp⟩ := normalized_rank_test true 0 A
  simpa only [← hn, zero_mul, zero_div, sub_zero] using hp

private theorem choi_at_zero_ne (t : ℝ) (A : Matrix Site Site ℂ) (hn : frobSq A = 1)
    (hp : pairing (normalizedChoi true t) A = 0) :
    normalizedChoi true 0 ≠ normalizedChoi true t := by
  intro he
  have hpair := congrArg (fun J => pairing J A) he
  rw [pairing_at_zero, hn, hp] at hpair
  norm_num at hpair

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  fin_cases role
  · obtain ⟨A, _, hn, hp⟩ := cyclic_qutrit_endpoint_witnesses.1
    exact ⟨(), 0, leftCutoff, choi_at_zero_ne leftCutoff A hn hp⟩
  · obtain ⟨A, _, hn, hp⟩ := cyclic_qutrit_endpoint_witnesses.2
    exact ⟨(), 0, rightCutoff, choi_at_zero_ne rightCutoff A hn hp⟩

private theorem noUnitZeroTest :
    ¬ ∃ A : Matrix Site Site ℂ, A.rank = 3 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi true 0) A = 0 := by
  rintro ⟨A, _, hn, hp⟩
  rw [pairing_at_zero, hn] at hp
  norm_num at hp

private theorem frozenZeroFails (i : Fin 2) : ¬ arena.Law (freezeAtZero i) := by
  intro h
  fin_cases i
  · exact noUnitZeroTest (by simpa [arena, freezeAtZero, realize] using h.1)
  · exact noUnitZeroTest (by simpa [arena, freezeAtZero, realize] using h.2)

def endpointWitnessesSourceRegistration :
    Registration arena (type_of% (@cyclic_qutrit_endpoint_witnesses)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cyclic_qutrit_endpoint_witnesses, freezeAtZero 0, frozenZeroFails 0⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨freezeAtZero i, ?_, rfl, frozenZeroFails i⟩
      intro j hj
      funext p t
      simp [actual, freezeAtZero, realize, hj]
    · intro a
      exact nomatch a
  dependence := dependence

def cyclicQutritEndpointWitnessesAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cyclic_qutrit_endpoint_witnesses) (Realization signature) Unit Unit where
  unitName := .str ``endpointWitnessesSourceRegistration "unit"
  realizationName := ``endpointWitnessesSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨endpointWitnessesSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ t => normalizedChoi true t) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritPositivity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }, {
      path := #["arg", "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EndpointWitnesses

end

end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritPositivity
