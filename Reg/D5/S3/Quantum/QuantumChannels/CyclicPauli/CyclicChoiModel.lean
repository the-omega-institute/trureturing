import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQubitPositivity
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

open scoped ComplexOrder

open D5.S3.Quantum.QuantumChannels.CyclicPauli in
private theorem amplificationPositiveAtCutoff (c : Bool) (h : 0 ≤ sharpCutoff) :
    ∀ M, M.PosSemidef → (amplify 2 c sharpCutoff M).PosSemidef := by
  apply (amplify_psd_iff_rank_test 2 c sharpCutoff).mpr
  intro A hr
  have hn : 0 ≤ frobSq A := by
    unfold frobSq
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  exact (Complex.zero_le_real.mpr (mul_nonneg hn
    ((sharpChoiValue_nonneg_iff_cutoff sharpCutoff).mpr le_rfl))).trans
    (sharp_normalizedChoi_floor c sharpCutoff h A hr)

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.Attainment

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev TestMatrix := Matrix Site Site ℂ

private abbrev signature : Signature where
  Params := Sigma (fun _ : Bool => TestMatrix)
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℂ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p t => pairing (normalizedChoi p.1 t) p.2) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => pairing (normalizedChoi p.1 0) p.2) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : Bool) (t : ℝ), ∃ A : TestMatrix, A.rank = 2 ∧ frobSq A = 1 ∧
    R.readout () ⟨c, A⟩ t = (((1 - 4 * t * sharpSlope) / 16 : ℝ) : ℂ)

private theorem pairing_zero (c : Bool) (A : TestMatrix) :
    pairing (normalizedChoi c 0) A = ((frobSq A / 16 : ℝ) : ℂ) := by
  obtain ⟨B, _, hnorm, hpair⟩ := normalized_rank_test c 0 A
  simpa [← hnorm] using hpair

private theorem pairing_affine (c : Bool) (t : ℝ) (A : TestMatrix) :
    pairing (normalizedChoi c t) A =
      (1 - (t : ℂ)) * pairing (normalizedChoi c 0) A +
        (t : ℂ) * pairing (normalizedChoi c 1) A := by
  have h : normalizedChoi c t =
      (1 - (t : ℂ)) • normalizedChoi c 0 + (t : ℂ) • normalizedChoi c 1 := by
    ext p q
    simp [normalizedChoi, lambda, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.of_apply, smul_eq_mul]
    ring
  rw [h]
  simp only [pairing, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

/-- The amplitude-one attainer gives the exact affine value at every amplitude. -/
private theorem fixedWitness (c : Bool) :
    ∃ A : TestMatrix, A.rank = 2 ∧ frobSq A = 1 ∧
      ∀ t : ℝ, pairing (normalizedChoi c t) A =
        (((1 - 4 * t * sharpSlope) / 16 : ℝ) : ℂ) := by
  obtain ⟨A, hrank, hnorm, hone⟩ := sharpWitness_unit c 1
  refine ⟨A, hrank, hnorm, fun t => ?_⟩
  rw [pairing_affine, pairing_zero, hnorm, hone]
  push_cast
  ring

private theorem endpointValues_ne :
    ((1 / 16 : ℝ) : ℂ) ≠ (((1 - 4 * 1 * sharpSlope) / 16 : ℝ) : ℂ) := by
  intro heq
  have h := Complex.ofReal_injective heq
  unfold sharpSlope at h
  linarith [Real.sqrt_nonneg (17 : ℝ)]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨A, _, _, hpair⟩ := fixedWitness true
  refine ⟨⟨true, A⟩, 0, 1, ?_⟩
  change pairing (normalizedChoi true 0) A ≠ pairing (normalizedChoi true 1) A
  rw [hpair 0, hpair 1]
  simpa only [mul_zero, zero_mul, sub_zero] using endpointValues_ne

private theorem rejectedFails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, _, hnorm, hpair⟩ := h true 1
  change pairing (normalizedChoi true 0) A =
    (((1 - 4 * 1 * sharpSlope) / 16 : ℝ) : ℂ) at hpair
  rw [pairing_zero, hnorm] at hpair
  exact endpointValues_ne hpair

def sourceRegistration : Registration arena (type_of% (@sharpWitness_unit)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fun c t => by
    obtain ⟨A, hrank, hnorm, hpair⟩ := fixedWitness c
    exact ⟨A, hrank, hnorm, hpair t⟩, rejected, rejectedFails⟩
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

def sharpWitnessAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharpWitness_unit) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ p t => pairing (normalizedChoi p.1 t) p.2)
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.Attainment

/-! The weighted Frobenius readout in the cyclic Choi sector square completion. -/

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.Sector

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

noncomputable section

private abbrev Input := Matrix Site Site ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Input (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ A x => weightedFrobSq x A) (fun a => nomatch a)

private def frozenSlope : Realization signature :=
  realize signature (fun _ A _ => weightedFrobSq 2 A) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (x : ℝ) (A : Input),
    x * frobSq A - (pairing sector2 A).re / 2 =
      R.readout () A x - Complex.normSq (signedTrace A) / 2 +
        mixedSkewSq A / 2 + tripletSkewSq A / 2

-- Each of the singlet, mixed, and triplet sectors contributes to this energy.
private def fixture : Input :=
  fun i j => if (i.val = 0 ∧ (j.val = 0 ∨ j.val = 1)) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0

private theorem fixture_energy (x : ℝ) : weightedFrobSq x fixture = 3 * x + 1 := by
  simp only [weightedFrobSq, mixedSq, tripletSq, Fin.sum_univ_three, fixture, Fin.val_succ]
  norm_num [Fin.val_natCast]
  ring

private theorem fixture_separates :
    weightedFrobSq 2 fixture ≠ weightedFrobSq 3 fixture := by
  rw [fixture_energy, fixture_energy]
  norm_num

private theorem frozenSlopeFails : ¬ arena.Law frozenSlope := by
  intro h
  have hfrozen := h 3 fixture
  change _ = weightedFrobSq 2 fixture - Complex.normSq (signedTrace fixture) / 2 +
    mixedSkewSq fixture / 2 + tripletSkewSq fixture / 2 at hfrozen
  have hactual := sector_square_completion 3 fixture
  apply fixture_separates
  linarith only [hfrozen, hactual]

def sourceRegistration : Registration arena (type_of% (@sector_square_completion)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sector_square_completion, frozenSlope, frozenSlopeFails⟩
  sensitivity := sensitivity arena.Law actual frozenSlope frozenSlopeFails
  dependence := fun _ => ⟨fixture, 2, 3, fixture_separates⟩

def sectorSquareAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sector_square_completion) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ A x => weightedFrobSq x A) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
    definition := none
    coordinates := #[1]
    readouts := #[{
      -- Select the weighted energy on the right and abstract its slope operand.
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.Sector

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.Transport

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
  realize signature (fun _ p t => pairing (normalizedChoi p.1 t) p.2) (fun a => nomatch a)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : Bool) (t : ℝ) (A : Input),
    ∃ B : Input, B.rank ≤ A.rank ∧ frobSq A = frobSq B ∧
      R.readout () ⟨c, A⟩ t =
        ((frobSq B / 16 - t * (pairing sector2 B).re / 8 : ℝ) : ℂ)

private theorem unitTest_at_zero (c : Bool) (A : Input) (hA : frobSq A = 1) :
    pairing (normalizedChoi c 0) A = ((1 / 16 : ℝ) : ℂ) := by
  obtain ⟨B, _, hn, hp⟩ := normalized_rank_test c 0 A
  simpa only [← hn, hA, zero_mul, zero_div, sub_zero] using hp

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨A, _, hnorm, hcutoff⟩ := sharpWitness_unit true sharpCutoff
  have hproduct : 4 * sharpCutoff * sharpSlope = 1 := by
    calc
      4 * sharpCutoff * sharpSlope = 4 * sharpSlope * sharpCutoff := by ring
      _ = 1 := by
        unfold sharpSlope sharpCutoff
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]
  refine ⟨⟨true, A⟩, 0, sharpCutoff, ?_⟩
  change pairing (normalizedChoi true 0) A ≠ pairing (normalizedChoi true sharpCutoff) A
  rw [unitTest_at_zero true A hnorm, hcutoff, hproduct]
  norm_num

private theorem zeroReadoutFails : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨A, _, hnorm, _⟩ := sharpWitness_unit true 0
  obtain ⟨B, _, hn, hp⟩ := h true 0 A
  change (0 : ℂ) = ((frobSq B / 16 - 0 * (pairing sector2 B).re / 8 : ℝ) : ℂ) at hp
  rw [← hn, hnorm] at hp
  norm_num at hp

def sourceRegistration : Registration arena (type_of% (@normalized_rank_test)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨normalized_rank_test, zeroReadout, zeroReadoutFails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨zeroReadout, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, zeroReadoutFails⟩
    · intro a
      exact nomatch a
  dependence := dependence

def normalizedRankAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalized_rank_test) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ p t => pairing (normalizedChoi p.1 t) p.2)
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Abstract the actual t operand of normalizedChoi on the final equality's left.
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.Transport

set_option autoImplicit false
open scoped ComplexOrder

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.RankCriteria

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Input (k : ℕ) := Matrix (Fin k × Site) (Fin k × Site) ℂ

private abbrev signature : Signature where
  Params := Σ k : ℕ, Σ _ : Bool, Input k
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Input p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ p t => amplify p.1 p.2.1 t p.2.2) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => amplify p.1 p.2.1 sharpCutoff p.2.2) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ) (c : Bool) (t : ℝ),
    (∀ M : Input k, M.PosSemidef → (R.readout () ⟨k, c, M⟩ t).PosSemidef) ↔
      (∀ A : Matrix Site Site ℂ, A.rank ≤ k → 0 ≤ pairing (normalizedChoi c t) A)

private theorem cutoff_nonneg : 0 ≤ sharpCutoff := by
  have hs : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold sharpCutoff
  linarith

private theorem cutoff_lt_quarter : sharpCutoff < 1 / 4 := by
  have hs : 4 < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold sharpCutoff
  linarith

private theorem cutoff_positive (c : Bool) :
    ∀ M : Input 2, M.PosSemidef → (amplify 2 c sharpCutoff M).PosSemidef :=
  amplificationPositiveAtCutoff c cutoff_nonneg

private theorem quarter_not_positive (c : Bool) :
    ¬ ∀ M : Input 2, M.PosSemidef → (amplify 2 c (1 / 4) M).PosSemidef := by
  intro h
  exact cutoff_lt_quarter.not_ge (amplify_two_requires_cutoff c (1 / 4) h)

private theorem operator_changes_with_coupling (c : Bool) :
    ∃ M : Input 2, M.PosSemidef ∧ amplify 2 c sharpCutoff M ≠ amplify 2 c (1 / 4) M := by
  obtain ⟨M, hM⟩ := not_forall.mp (quarter_not_positive c)
  rw [not_imp] at hM
  refine ⟨M, hM.1, ?_⟩
  intro heq
  exact hM.2 (heq ▸ cutoff_positive c M hM.1)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨M, _, hM⟩ := operator_changes_with_coupling true
  exact ⟨⟨2, true, M⟩, sharpCutoff, 1 / 4, hM⟩

private theorem rejectedAtQuarter (c : Bool) :
    ¬ ((∀ M : Input 2, M.PosSemidef → (rejected.readout () ⟨2, c, M⟩ (1 / 4)).PosSemidef) ↔
      (∀ A : Matrix Site Site ℂ, A.rank ≤ 2 → 0 ≤ pairing (normalizedChoi c (1 / 4)) A)) := by
  intro h
  apply quarter_not_positive c
  exact (amplify_psd_iff_rank_test 2 c (1 / 4)).mpr (h.mp (cutoff_positive c))

private theorem rejectedFails : ¬ arena.Law rejected := by
  intro h
  exact rejectedAtQuarter true (h 2 true (1 / 4))

def sourceRegistration : Registration arena (type_of% (@amplify_psd_iff_rank_test)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨amplify_psd_iff_rank_test, rejected, rejectedFails⟩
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

def amplificationAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@amplify_psd_iff_rank_test) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ p t => amplify p.1 p.2.1 t p.2.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Abstract the coupling operand while keeping k, the frame, and the input matrix fixed.
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.RankCriteria

set_option autoImplicit false

open scoped ComplexOrder

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.Necessity

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Input := Matrix (Fin 2 × Site) (Fin 2 × Site) ℂ

private abbrev signature : Signature where
  Params := Σ _ : Bool, Input
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Input
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev amplifiedReadout : Unit → (Σ _ : Bool, Input) → ℝ → Input :=
  fun _ p t => amplify 2 p.1 t p.2

private def actual : Realization signature :=
  realize signature amplifiedReadout (fun a => nomatch a)

/-- Freeze the observation at the boundary in each orientation and input. -/
private def rejected : Realization signature :=
  realize signature (fun _ p _ => amplify 2 p.1 sharpCutoff p.2) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : Bool) (t : ℝ)
    (_h : ∀ M : Input, M.PosSemidef → (R.readout () ⟨c, M⟩ t).PosSemidef),
      t ≤ sharpCutoff

private theorem cutoff_nonneg : 0 ≤ sharpCutoff := by
  have hs : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold sharpCutoff
  linarith

private theorem cutoff_lt_quarter : sharpCutoff < 1 / 4 := by
  have hs : 4 < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold sharpCutoff
  linarith

private theorem boundary_positive (c : Bool) :
    ∀ M : Input, M.PosSemidef → (amplify 2 c sharpCutoff M).PosSemidef :=
  amplificationPositiveAtCutoff c cutoff_nonneg

/-- A single positive semidefinite input distinguishes the two state values. -/
private theorem positiveInput_crosses_cutoff :
    ∃ M : Input, M.PosSemidef ∧ (amplify 2 true sharpCutoff M).PosSemidef ∧
      ¬ (amplify 2 true (1 / 4) M).PosSemidef := by
  have hfailure : ¬ ∀ M : Input, M.PosSemidef → (amplify 2 true (1 / 4) M).PosSemidef := by
    intro h
    exact cutoff_lt_quarter.not_ge (amplify_two_requires_cutoff true (1 / 4) h)
  obtain ⟨M, hM⟩ := not_forall.mp hfailure
  rw [not_imp] at hM
  exact ⟨M, hM.1, boundary_positive true M hM.1, hM.2⟩

private theorem rejectedFails : ¬ arena.Law rejected := by
  intro h
  exact cutoff_lt_quarter.not_ge (h true (1 / 4) (boundary_positive true))

def sourceRegistration : Registration arena (type_of% (@amplify_two_requires_cutoff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨amplify_two_requires_cutoff, rejected, rejectedFails⟩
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
  dependence := by
    intro _
    obtain ⟨M, _, hgood, hbad⟩ := positiveInput_crosses_cutoff
    refine ⟨⟨true, M⟩, sharpCutoff, 1 / 4, ?_⟩
    change amplify 2 true sharpCutoff M ≠ amplify 2 true (1 / 4) M
    intro heq
    exact hbad (heq ▸ hgood)

def cutoffNecessityAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@amplify_two_requires_cutoff) (Realization signature) Unit Unit where
  unitName := .str ``sourceRegistration "unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature amplifiedReadout (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
    definition := none
    -- The Boolean and the matrix parameter surround the state in the lexical scope.
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "domain", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.Necessity

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.Sign

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ _ t => (1 - 4 * t * sharpSlope) / 16) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ t : ℝ, 0 ≤ R.readout () () t ↔ t ≤ sharpCutoff

private theorem cutoff_lt_quarter : sharpCutoff < 1 / 4 := by
  have hs : 4 < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold sharpCutoff
  linarith

private theorem rejectedFails : ¬ arena.Law rejected := by
  intro h
  exact cutoff_lt_quarter.not_ge ((h (1 / 4)).mp (by change (0 : ℝ) ≤ 0; rfl))

def sourceRegistration : Registration arena (type_of% (@sharpChoiValue_nonneg_iff_cutoff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharpChoiValue_nonneg_iff_cutoff, rejected, rejectedFails⟩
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
  dependence := by
    intro i
    cases i
    refine ⟨(), 0, 1 / 4, ?_⟩
    intro heq
    have hgood : 0 ≤ actual.readout () () 0 := by
      change 0 ≤ (1 - 4 * (0 : ℝ) * sharpSlope) / 16
      norm_num
    have hbad : 0 ≤ actual.readout () () (1 / 4) :=
      le_trans hgood heq.le
    exact cutoff_lt_quarter.not_ge ((sharpChoiValue_nonneg_iff_cutoff (1 / 4)).mp hbad)

def sharpChoiValueAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharpChoiValue_nonneg_iff_cutoff) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ _ t => (1 - 4 * t * sharpSlope) / 16) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms sharpChoiValue_nonneg_iff_cutoff
#print axioms sourceRegistration
#print axioms sharpChoiValueAudit

end
end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.Sign


namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.FrameTransport

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open Matrix

noncomputable section

private abbrev Input := Matrix Site Site ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : Bool, Input)
    (fun _ => ℝ) (fun _ => ℂ)

private abbrev transportReadout : Unit → (Σ _ : Bool, Input) → ℝ → ℂ :=
  fun _ p t => pairing (normalizedChoi p.1 t) (unitFrame p.1 * p.2 * (unitFrame p.1)ᴴ)

private def actual : Realization signature :=
  realize signature transportReadout (fun a => nomatch a)

private def frozenAtZero : Realization signature :=
  realize signature (fun role p _ => transportReadout role p 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : Bool) (t : ℝ) (B : Input),
    let A := unitFrame c * B * (unitFrame c)ᴴ
    A.rank = B.rank ∧ frobSq A = frobSq B ∧
      R.readout () ⟨c, B⟩ t =
        ((frobSq B / 16 - t * (pairing sector2 B).re / 8 : ℝ) : ℂ)

private def fixture : Input := Matrix.single 0 0 1

private theorem fixture_sector_pairing : (pairing sector2 fixture).re = -3 := by
  have h := sector_square_completion 0 fixture
  norm_num [fixture, weightedFrobSq, mixedSq, signedTrace, mixedSkewSq, tripletSkewSq,
    Matrix.single_apply] at h
  unfold fixture
  linarith only [h]

private theorem fixture_separates :
    transportReadout () ⟨false, fixture⟩ 0 ≠ transportReadout () ⟨false, fixture⟩ 1 := by
  change pairing (normalizedChoi false 0) (unitFrame false * fixture * (unitFrame false)ᴴ) ≠
    pairing (normalizedChoi false 1) (unitFrame false * fixture * (unitFrame false)ᴴ)
  rw [(normalized_rank_test_transport false 0 fixture).2.2,
    (normalized_rank_test_transport false 1 fixture).2.2, fixture_sector_pairing]
  intro heq
  linarith only [Complex.ofReal_injective heq]

private theorem frozenAtZeroFails : ¬ arena.Law frozenAtZero := by
  intro h
  apply fixture_separates
  exact (h false 1 fixture).2.2.trans
    (normalized_rank_test_transport false 1 fixture).2.2.symm

def sourceRegistration : Registration arena (type_of% (@normalized_rank_test_transport)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨normalized_rank_test_transport, frozenAtZero, frozenAtZeroFails⟩
  sensitivity := sensitivity arena.Law actual frozenAtZero frozenAtZeroFails
  dependence := fun _ => ⟨⟨false, fixture⟩, 0, 1, fixture_separates⟩

def normalizedRankTransportAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalized_rank_test_transport) (Realization signature) Unit Unit where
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
  readout := some (realize signature transportReadout (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      -- Enter the let body and select the pairing on the left of the final equality.
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.FrameTransport


namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.UnitRankTest

open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev ChoiMatrix := Matrix ChoiIndex ChoiIndex ℂ
private abbrev TestMatrix := Matrix Site Site ℂ

private abbrev signature := Reg.Support.SingleDependentReadout.signature ChoiMatrix
  (fun _ => TestMatrix) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ J B => pairing J B) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (J : ChoiMatrix) (A : TestMatrix) (v : ℝ) (_hnpos : 0 < frobSq A)
    (_hp : pairing J A = ((frobSq A * v : ℝ) : ℂ)),
    ∃ B : TestMatrix, B.rank = A.rank ∧ frobSq B = 1 ∧ R.readout () J B = (v : ℂ)

private theorem identity_norm : frobSq (1 : TestMatrix) = 4 := by
  norm_num [frobSq, Fin.sum_univ_four, Matrix.one_apply, Complex.normSq_apply]

private theorem rejectedFails : ¬ arena.Law rejected := by
  intro h
  have hpos : 0 < frobSq (1 : TestMatrix) := by rw [identity_norm]; norm_num
  have hp : pairing (normalizedChoi true 0) (1 : TestMatrix) =
      ((frobSq (1 : TestMatrix) * (1 / 16) : ℝ) : ℂ) := by
    rw [Attainment.pairing_zero, div_eq_mul_inv, one_div]
  obtain ⟨_, _, _, heq⟩ := h (normalizedChoi true 0) 1 (1 / 16) hpos hp
  have hzero : (0 : ℂ) = ((1 / 16 : ℝ) : ℂ) := heq
  exact (by norm_num : (0 : ℝ) ≠ 1 / 16) (Complex.ofReal_injective hzero)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨normalizedChoi true 0, (0 : TestMatrix), (1 : TestMatrix), ?_⟩
  change pairing (normalizedChoi true 0) 0 ≠ pairing (normalizedChoi true 0) 1
  rw [Attainment.pairing_zero, Attainment.pairing_zero, identity_norm]
  have hzero : frobSq (0 : TestMatrix) = 0 := by simp [frobSq]
  rw [hzero]
  intro h
  have h' := Complex.ofReal_injective h
  norm_num at h'

def sourceRegistration : Registration arena (type_of% (@exists_unit_rank_test_of_pos)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exists_unit_rank_test_of_pos, rejected, rejectedFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejectedFails
  dependence := dependence

def unitRankTestAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_unit_rank_test_of_pos) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ J B => pairing J B) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms exists_unit_rank_test_of_pos
#print axioms sourceRegistration
#print axioms unitRankTestAudit

end
end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel.UnitRankTest
