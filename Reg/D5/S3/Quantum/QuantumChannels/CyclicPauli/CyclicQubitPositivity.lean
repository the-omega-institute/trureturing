import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQubitPositivity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.Linarith
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
open scoped ComplexOrder

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQubitPositivity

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
  Law R := ∀ (t : ℝ) (_ht : 0 ≤ t),
    (∀ M : Input, M.PosSemidef → (R.readout () M t).PosSemidef) ↔
      t ≤ (5 - Real.sqrt 17) / 4

private theorem cutoff_nonneg : 0 ≤ sharpCutoff := by
  have hs : Real.sqrt 17 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold sharpCutoff
  linarith

private theorem cutoff_lt_quarter : sharpCutoff < 1 / 4 := by
  have hs : 4 < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold sharpCutoff
  linarith

private theorem positiveInput_crosses_cutoff :
    ∃ M : Input, M.PosSemidef ∧ (amplify 2 true sharpCutoff M).PosSemidef ∧
      ¬ (amplify 2 true (1 / 4) M).PosSemidef := by
  have hfailure : ¬ ∀ M : Input, M.PosSemidef → (amplify 2 true (1 / 4) M).PosSemidef := by
    intro h
    exact cutoff_lt_quarter.not_ge ((cyclic_qubit_amplification_iff (1 / 4) (by norm_num)).mp h)
  obtain ⟨M, hM⟩ := not_forall.mp hfailure
  rw [not_imp] at hM
  exact ⟨M, hM.1, (cyclic_qubit_amplification_iff sharpCutoff cutoff_nonneg).mpr le_rfl M hM.1, hM.2⟩

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨M, _, hgood, hbad⟩ := positiveInput_crosses_cutoff
  refine ⟨M, sharpCutoff, 1 / 4, ?_⟩
  change amplify 2 true sharpCutoff M ≠ amplify 2 true (1 / 4) M
  intro heq
  exact hbad (heq ▸ hgood)

private theorem rejectedFails : ¬ arena.Law rejected := by
  intro h
  have hboundary := (cyclic_qubit_amplification_iff sharpCutoff cutoff_nonneg).mpr le_rfl
  apply cutoff_lt_quarter.not_ge
  exact (h (1 / 4) (by norm_num)).mp hboundary

def sourceRegistration : Registration arena (type_of% (@cyclic_qubit_amplification_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cyclic_qubit_amplification_iff, rejected, rejectedFails⟩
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

def cyclicAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cyclic_qubit_amplification_iff) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ M t => amplify 2 true t M) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQubitPositivity
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Abstract the actual t operand while keeping the later matrix binder as a parameter.
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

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
  realize floorSignature (fun _ p t => pairing (normalizedChoi p.1 t) p.2)
    (fun a => nomatch a)

private def floorRejected : Realization floorSignature :=
  realize floorSignature (fun _ p _ => pairing (normalizedChoi p.1 (1 / 4)) p.2)
    (fun a => nomatch a)

private abbrev floorArena : Arena where
  signature := floorSignature
  Law R := ∀ (c : Bool) (t : ℝ) (_ht : 0 ≤ t) (A : Matrix Site Site ℂ) (_hr : A.rank ≤ 2),
    ((frobSq A * ((1 - 4 * t * sharpSlope) / 16) : ℝ) : ℂ) ≤ R.readout () ⟨c, A⟩ t

open Matrix
open private unitFrame_gram lift_gram pairing_transport pairing_one normalizedChoi_sector pairing_sub
  pairing_smul sharpWitness_rank sharpWitness_frobSq sharpWitness_sector frobSq_smul_real
  pairing_smul_test_real from D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicChoiModel

private def sectorScale : ℝ := (Real.sqrt (frobSq sharpWitness))⁻¹

/-- The same Frobenius-unit rank-two sector matrix is used at every t and on both rays. -/
private def sectorUnit : Matrix Site Site ℂ := (sectorScale : ℂ) • sharpWitness

private def physicalUnit (c : Bool) : Matrix Site Site ℂ :=
  unitFrame c * sectorUnit * (unitFrame c)ᴴ

private theorem sectorScale_pos : 0 < sectorScale := by
  unfold sectorScale
  rw [sharpWitness_frobSq]
  positivity

private theorem sectorScale_normalizes : sectorScale ^ 2 * frobSq sharpWitness = 1 := by
  have h : 0 < frobSq sharpWitness := by
    rw [sharpWitness_frobSq]
    positivity
  rw [sectorScale, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

private theorem physicalUnit_exact (c : Bool) :
    (physicalUnit c).rank = 2 ∧ frobSq (physicalUnit c) = 1 ∧
      ∀ t : ℝ, pairing (normalizedChoi c t) (physicalUnit c) =
        (((1 - 4 * t * sharpSlope) / 16 : ℝ) : ℂ) := by
  have hr : sectorUnit.rank = 2 := by
    rw [sectorUnit, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero
        (Complex.ofReal_ne_zero.mpr sectorScale_pos.ne')), sharpWitness_rank]
  have hn : frobSq sectorUnit = 1 :=
    (frobSq_smul_real sectorScale sharpWitness).trans sectorScale_normalizes
  have hp : pairing sector2 sectorUnit = ((2 * sharpSlope : ℝ) : ℂ) := by
    rw [sectorUnit, pairing_smul_test_real, sharpWitness_sector, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    calc
      sectorScale ^ 2 * (2 * sharpSlope * frobSq sharpWitness) =
          2 * sharpSlope * (sectorScale ^ 2 * frobSq sharpWitness) := by ring
      _ = 2 * sharpSlope := by rw [sectorScale_normalizes, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hr]
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · have h : (unitFrame c)ᴴ * physicalUnit c * unitFrame c = sectorUnit := by
        simp only [physicalUnit, ← Matrix.mul_assoc, unitFrame_gram, Matrix.one_mul]
        rw [Matrix.mul_assoc, unitFrame_gram, Matrix.mul_one]
      rw [← h]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · apply Complex.ofReal_injective
    rw [← pairing_one, physicalUnit, pairing_transport, Matrix.mul_one]
    rw [show (lift (unitFrame c))ᴴ * lift (unitFrame c) = 1 from
      lift_gram _ (unitFrame_gram c), pairing_one, hn]
  · intro t
    rw [physicalUnit, pairing_transport, normalizedChoi_sector, pairing_sub, pairing_smul,
      pairing_smul, pairing_one, hn, hp]
    push_cast
    ring

private theorem physicalUnit_fixture (c : Bool) :
    (physicalUnit c).rank = 2 ∧ frobSq (physicalUnit c) = 1 ∧
      pairing (normalizedChoi c 0) (physicalUnit c) = ((1 / 16 : ℝ) : ℂ) ∧
      pairing (normalizedChoi c (1 / 4)) (physicalUnit c) =
        (((3 - Real.sqrt 17) / 128 : ℝ) : ℂ) := by
  obtain ⟨hr, hn, hp⟩ := physicalUnit_exact c
  refine ⟨hr, hn, ?_, ?_⟩
  · simpa using hp 0
  · rw [hp, sharpSlope]
    apply congrArg Complex.ofReal
    ring

private theorem fixture_drop :
    (3 - Real.sqrt 17) / 128 < (1 / 16 : ℝ) := by
  have hs := Real.sqrt_nonneg (17 : ℝ)
  linarith

private theorem floorDependence : ObservationalDependence floorSignature floorActual := by
  intro role
  obtain ⟨_, _, hzero, hquarter⟩ := physicalUnit_fixture true
  refine ⟨⟨true, physicalUnit true⟩, 0, 1 / 4, ?_⟩
  change pairing (normalizedChoi true 0) (physicalUnit true) ≠
    pairing (normalizedChoi true (1 / 4)) (physicalUnit true)
  rw [hzero, hquarter]
  exact fun h => fixture_drop.ne (Complex.ofReal_injective h.symm)

private theorem floorRejectedFails : ¬ floorArena.Law floorRejected := by
  intro h
  obtain ⟨hr, hn, _, hquarter⟩ := physicalUnit_fixture true
  have test := h true 0 le_rfl (physicalUnit true) hr.le
  change ((frobSq (physicalUnit true) * ((1 - 4 * 0 * sharpSlope) / 16) : ℝ) : ℂ) ≤
    pairing (normalizedChoi true (1 / 4)) (physicalUnit true) at test
  rw [hn, hquarter, Complex.real_le_real] at test
  exact fixture_drop.not_ge (by simpa using test)

def floorSourceRegistration : Registration floorArena (type_of% (@sharp_normalizedChoi_floor)) where
  actual := floorActual
  bridge := Iff.rfl
  variation := ⟨sharp_normalizedChoi_floor, floorRejected, floorRejectedFails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨floorRejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, floorRejectedFails⟩
    · intro a
      exact nomatch a
  dependence := floorDependence

def sharpNormalizedChoiFloorAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_normalizedChoi_floor) (Realization floorSignature) Unit Unit where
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
  readout := some (realize floorSignature (fun _ p t => pairing (normalizedChoi p.1 t) p.2)
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQubitPositivity
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Abstract the t operand within normalizedChoi c t on the inequality's right.
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms sharp_normalizedChoi_floor
#print axioms physicalUnit_exact
#print axioms physicalUnit_fixture
#print axioms floorSourceRegistration
#print axioms sharpNormalizedChoiFloorAudit

#print axioms cyclic_qubit_amplification_iff
#print axioms positiveInput_crosses_cutoff
#print axioms sourceRegistration
#print axioms cyclicAudit

namespace QutritSupport

private abbrev TestMatrix := Matrix Site Site ℂ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => TestMatrix) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ A => (pairing sector2 A).re / 2) (fun a => nomatch a)

private def frozen : Realization signature :=
  realize signature (fun _ _ _ => (pairing sector2 sharpWitness).re / 2)
    (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (A : TestMatrix) (_hr : A.rank ≤ 3),
    R.readout () () A ≤ ((7 + Real.sqrt 33) / 8) * frobSq A

private theorem sharpWitness_readout_pos : 0 < (pairing sector2 sharpWitness).re / 2 := by
  rw [sharpWitness_sector, Complex.ofReal_re, sharpWitness_frobSq, sharpSlope]
  positivity

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, sharpWitness, ?_⟩
  change (pairing sector2 (0 : TestMatrix)).re / 2 ≠ (pairing sector2 sharpWitness).re / 2
  have hzero : pairing sector2 (0 : TestMatrix) = 0 := by simp [pairing]
  rw [hzero, Complex.zero_re, zero_div]
  exact sharpWitness_readout_pos.ne

private theorem frozenFails : ¬ arena.Law frozen := by
  intro h
  have hzero := h 0 (by norm_num [Matrix.rank_zero])
  change (pairing sector2 sharpWitness).re / 2 ≤ ((7 + Real.sqrt 33) / 8) * frobSq 0 at hzero
  exact sharpWitness_readout_pos.not_ge (by simpa [frobSq] using hzero)

def sourceRegistration : Registration arena
    (type_of% (@Internal.positive_qutrit_sector_bound)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨Internal.positive_qutrit_sector_bound, frozen, frozenFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual frozen frozenFails
  dependence := dependence

def positiveQutritSectorBoundAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Internal.positive_qutrit_sector_bound) (Realization signature) Unit Unit where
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
  readout := some (realize signature (fun _ _ A => (pairing sector2 A).re / 2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQubitPositivity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms sourceRegistration
#print axioms positiveQutritSectorBoundAudit

end QutritSupport

end
end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQubitPositivity
