import D5.S3.QuantumBounds.CountableRayTailProducts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Source-bound observations for countable ray tails and their scalar criteria. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuantumBounds.CountableRayTailProducts

open _root_.D5.S3.QuantumBounds.CountableRayTailProducts
open _root_.D5.S3.QuantumBounds.FubiniStudyRecordTime (fsAngle)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Omega.Analysis.TailProducts
open LeanInformationAudit

universe u

noncomputable section

private abbrev signature : Signature where
  Params := Σ E : Type u, Σ g : NormedAddCommGroup E,
    Σ _ : @InnerProductSpace ℂ E _ (@NormedAddCommGroup.toSeminormedAddCommGroup E g),
      Σ _ : ℕ → E, ℕ → E
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def amplitudeReadout : ∀ i p, signature.{u}.State p → signature.{u}.Output i p :=
  fun _ p s =>
    letI := p.2.1
    letI := p.2.2.1
    tailProduct (fun k => ‖inner ℂ (p.2.2.2.1 k) (p.2.2.2.2 k)‖) s

private def fidelityReadout : ∀ i p, signature.{u}.State p → signature.{u}.Output i p :=
  fun _ p s =>
    letI := p.2.1
    letI := p.2.2.1
    tailProduct (fun k => ‖inner ℂ (p.2.2.2.1 k) (p.2.2.2.2 k)‖ ^ 2) s

private def amplitude : Realization signature.{u} :=
  realize signature amplitudeReadout (fun e => nomatch e)

private def fidelity : Realization signature.{u} :=
  realize signature fidelityReadout (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {E : Type u} [g : NormedAddCommGroup E] [h : InnerProductSpace ℂ E]
      (a b : ℕ → E) (_ha : ∀ k, ‖a k‖ = 1) (_hb : ∀ k, ‖b k‖ = 1),
    (∃ s, 0 < R.readout () ⟨E, g, h, a, b⟩ s) ↔ Summable (fun k => fsAngle (a k) (b k) ^ 2)

private abbrev BasisIndex := ULift.{u} (Fin 2)
private abbrev WitnessSpace := EuclideanSpace ℂ BasisIndex.{u}

private def axis (i : Fin 2) : WitnessSpace.{u} := EuclideanSpace.single ⟨i⟩ 1

private theorem axis_norm (i : Fin 2) : ‖axis.{u} i‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one (⟨i⟩ : BasisIndex.{u})

private theorem equal_overlap : ‖inner ℂ (axis.{u} 0) (axis.{u} 0)‖ = 1 := by
  simp [inner_self_eq_norm_sq_to_K, axis_norm]

private theorem orthogonal_overlap : ‖inner ℂ (axis.{u} 0) (axis.{u} 1)‖ = 0 := by
  have h := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := BasisIndex.{u})).inner_eq_zero
    (show (⟨0⟩ : BasisIndex.{u}) ≠ ⟨1⟩ from fun h => (by decide : (0 : Fin 2) ≠ 1)
      (congrArg ULift.down h))
  rw [show inner ℂ (axis.{u} 0) (axis.{u} 1) = 0 from h, norm_zero]

private def leftSequence (_ : ℕ) : WitnessSpace.{u} := axis 0
private def orthogonalSequence (_ : ℕ) : WitnessSpace.{u} := axis 1
private def isolatedZeroSequence (k : ℕ) : WitnessSpace.{u} :=
  if k = 0 then axis 1 else axis 0

private def params (b : ℕ → WitnessSpace.{u}) : signature.{u}.Params :=
  ⟨WitnessSpace, inferInstance, inferInstance, leftSequence, b⟩

private theorem product_one {r : ℕ → ℝ} (s : ℕ) (hr : ∀ k, r (s + k) = 1) :
    tailProduct r s = 1 := by
  simp [tailProduct, tailPrefix, hr]

private theorem product_head_zero {r : ℕ → ℝ} (s : ℕ)
    (hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1) (h : r s = 0) : tailProduct r s = 0 := by
  have hprefix : tailPrefix r s 1 = 0 := by simp [tailPrefix, h]
  have hle : tailProduct r s ≤ tailPrefix r s 1 :=
    ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact tailPrefix_nonneg r hr s n⟩ 1
  exact le_antisymm (hprefix ▸ hle) (tailProduct_nonneg r hr s)

private theorem amplitude_equal (s : ℕ) :
    amplitude.{u}.readout () (params leftSequence) s = 1 :=
  product_one s (fun _ => equal_overlap)

private theorem amplitude_orthogonal (s : ℕ) :
    amplitude.{u}.readout () (params orthogonalSequence) s = 0 :=
  product_head_zero s (fun _ => by
    change ‖inner ℂ (axis.{u} 0) (axis.{u} 1)‖ ∈ Set.Icc (0 : ℝ) 1
    simp [orthogonal_overlap])
    orthogonal_overlap

private theorem amplitude_isolated_zero :
    amplitude.{u}.readout () (params isolatedZeroSequence) 0 = 0 ∧
    amplitude.{u}.readout () (params isolatedZeroSequence) 1 = 1 := by
  constructor
  · refine product_head_zero 0 (fun k => ?_) ?_
    · change ‖inner ℂ (axis.{u} 0) (isolatedZeroSequence k)‖ ∈ Set.Icc (0 : ℝ) 1
      by_cases hk : k = 0 <;>
        simp [isolatedZeroSequence, hk, orthogonal_overlap, axis_norm]
    · exact orthogonal_overlap
  · refine product_one 1 fun k => ?_
    change ‖inner ℂ (axis.{u} 0) (isolatedZeroSequence (1 + k))‖ = 1
    simp [isolatedZeroSequence, Nat.one_add, axis_norm]

private theorem fidelity_eq_square (b : ℕ → WitnessSpace.{u}) (hb : ∀ k, ‖b k‖ = 1) (s : ℕ) :
    fidelity.{u}.readout () (params b) s = (amplitude.{u}.readout () (params b) s) ^ 2 := by
  apply tailProduct_sq
  intro k
  change ‖inner ℂ (leftSequence.{u} k) (b k)‖ ∈ Set.Icc (0 : ℝ) 1
  exact ⟨norm_nonneg _, by
    simpa only [leftSequence, axis_norm, hb k, mul_one] using
      norm_inner_le_norm (𝕜 := ℂ) (leftSequence.{u} k) (b k)⟩

private theorem fidelity_equal (s : ℕ) :
    fidelity.{u}.readout () (params leftSequence) s = 1 := by
  rw [fidelity_eq_square leftSequence (fun _ => axis_norm 0), amplitude_equal, one_pow]

private theorem fidelity_orthogonal (s : ℕ) :
    fidelity.{u}.readout () (params orthogonalSequence) s = 0 := by
  rw [fidelity_eq_square orthogonalSequence (fun _ => axis_norm 1), amplitude_orthogonal]
  norm_num

private theorem fidelity_isolated_zero :
    fidelity.{u}.readout () (params isolatedZeroSequence) 0 = 0 ∧
    fidelity.{u}.readout () (params isolatedZeroSequence) 1 = 1 := by
  have h (k : ℕ) : ‖isolatedZeroSequence.{u} k‖ = 1 := by
    by_cases hk : k = 0 <;> simp [isolatedZeroSequence, hk, axis_norm]
  rw [fidelity_eq_square _ h, fidelity_eq_square _ h,
    amplitude_isolated_zero.1, amplitude_isolated_zero.2]
  norm_num

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have h := (law leftSequence.{u} leftSequence
    (fun _ => axis_norm 0) (fun _ => axis_norm 0)).mpr
  have hs : Summable (fun k => fsAngle (leftSequence.{u} k) (leftSequence k) ^ 2) := by
    simp [leftSequence, fsAngle, axis_norm]
  obtain ⟨s, hs⟩ := h hs
  exact (lt_irrefl (0 : ℝ)) hs

private theorem sensitivity (R : Realization signature.{u}) : Sensitivity arena R := by
  constructor
  · intro i
    exact ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
      funext (fun e => nomatch e), rejected_law⟩
  · intro e
    exact nomatch e

/-- At every fixed cutoff, equal and pointwise orthogonal unit sequences have different tails. -/
theorem equal_orthogonal_readouts (s : ℕ) :
    amplitude.{u}.readout () (params leftSequence) s ≠
      amplitude.{u}.readout () (params orthogonalSequence) s ∧
    fidelity.{u}.readout () (params leftSequence) s ≠
      fidelity.{u}.readout () (params orthogonalSequence) s := by
  rw [amplitude_equal, amplitude_orthogonal, fidelity_equal, fidelity_orthogonal]
  exact ⟨one_ne_zero, one_ne_zero⟩

def amplitudeFamily :
    Registration arena.{u} (type_of% @exists_ray_tailProduct_pos_iff_summable_fsAngle_sq.{u}) where
  actual := amplitude
  bridge := Iff.rfl
  variation := ⟨@exists_ray_tailProduct_pos_iff_summable_fsAngle_sq.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity amplitude
  dependence := by
    intro i
    cases i
    refine ⟨params isolatedZeroSequence, 0, 1, ?_⟩
    rw [amplitude_isolated_zero.1, amplitude_isolated_zero.2]
    exact zero_ne_one

def fidelityFamily :
    Registration arena.{u} (type_of% @exists_ray_fidelityTail_pos_iff_summable_fsAngle_sq.{u}) where
  actual := fidelity
  bridge := Iff.rfl
  variation := ⟨@exists_ray_fidelityTail_pos_iff_summable_fsAngle_sq.{u}, rejected, rejected_law⟩
  sensitivity := sensitivity fidelity
  dependence := by
    intro i
    cases i
    refine ⟨params isolatedZeroSequence, 0, 1, ?_⟩
    rw [fidelity_isolated_zero.1, fidelity_isolated_zero.2]
    exact zero_ne_one

def amplitudeRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_ray_tailProduct_pos_iff_summable_fsAngle_sq.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.QuantumBounds.CountableRayTailProducts.exists_ray_tailProduct_pos_iff_summable_fsAngle_sq.__information_unit
  realizationName := ``amplitudeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨amplitudeFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} amplitudeReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CountableRayTailProducts
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def fidelityRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_ray_fidelityTail_pos_iff_summable_fsAngle_sq.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.QuantumBounds.CountableRayTailProducts.exists_ray_fidelityTail_pos_iff_summable_fsAngle_sq.__information_unit
  realizationName := ``fidelityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨fidelityFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} fidelityReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CountableRayTailProducts
    definition := none
    coordinates := #[0, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev scalarSignature : Signature where
  Params := ℕ → ℝ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def scalarReadout : ∀ i p, scalarSignature.State p → scalarSignature.Output i p :=
  fun _ r s => tailProduct r s

private def deficitReadout : ∀ i p, scalarSignature.State p → scalarSignature.Output i p :=
  fun _ r k => 1 - r k

private def scalarTail : Realization scalarSignature :=
  realize scalarSignature scalarReadout (fun e => nomatch e)

private def scalarDeficit : Realization scalarSignature :=
  realize scalarSignature deficitReadout (fun e => nomatch e)

private def scalarZero : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def scalarOne : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev scalarExistsArena : Arena where
  signature := scalarSignature
  Law R := ∀ (r : ℕ → ℝ) (_hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1),
    (∃ s, 0 < R.readout () r s) ↔ Summable (fun k => Real.arccos (r k) ^ 2)

private abbrev scalarFixedArena : Arena where
  signature := scalarSignature
  Law R := ∀ (r : ℕ → ℝ) (_hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1) (s : ℕ),
    (0 < R.readout () r s) ↔
      (∀ k, r (s + k) ≠ 0) ∧ Summable (fun k => Real.arccos (r k) ^ 2)

private abbrev scalarSquareArena : Arena where
  signature := scalarSignature
  Law R := ∀ (r : ℕ → ℝ) (_hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1) (s : ℕ),
    tailProduct (fun k => r k ^ 2) s = R.readout () r s ^ 2

private abbrev deficitArena : Arena where
  signature := scalarSignature
  Law R := ∀ (r : ℕ → ℝ) (_hr : ∀ k, r k ∈ Set.Icc (0 : ℝ) 1),
    Summable (fun k => R.readout () r k) ↔ Summable (fun k => Real.arccos (r k) ^ 2)

private theorem scalarOne_in_range (k : ℕ) : (fun _ : ℕ => (1 : ℝ)) k ∈ Set.Icc 0 1 := by
  simp

private theorem scalarOne_angles : Summable (fun _ : ℕ => Real.arccos (1 : ℝ) ^ 2) := by
  simp

private def scalarIsolatedZero (k : ℕ) : ℝ := if k = 0 then 0 else 1

private theorem scalar_tail_dependence : ObservationalDependence scalarSignature scalarTail := by
  intro i
  cases i
  refine ⟨scalarIsolatedZero, 0, 1, ?_⟩
  change tailProduct scalarIsolatedZero 0 ≠ tailProduct scalarIsolatedZero 1
  have hzero : tailProduct scalarIsolatedZero 0 = 0 :=
    product_head_zero 0 (fun k => by by_cases hk : k = 0 <;> simp [scalarIsolatedZero, hk]) rfl
  have hone : tailProduct scalarIsolatedZero 1 = 1 :=
    product_one 1 (fun k => by simp [scalarIsolatedZero, Nat.one_add])
  rw [hzero, hone]
  exact zero_ne_one

private theorem scalar_exists_rejected : ¬ scalarExistsArena.Law scalarZero := by
  intro h
  obtain ⟨s, hs⟩ := (h (fun _ => 1) scalarOne_in_range).mpr scalarOne_angles
  exact (lt_irrefl (0 : ℝ)) hs

private theorem scalar_fixed_rejected : ¬ scalarFixedArena.Law scalarZero := by
  intro h
  exact (lt_irrefl (0 : ℝ))
    ((h (fun _ => 1) scalarOne_in_range 0).mpr ⟨fun _ => one_ne_zero, scalarOne_angles⟩)

private theorem scalar_square_rejected : ¬ scalarSquareArena.Law scalarZero := by
  intro h
  have heq := h (fun _ => 1) scalarOne_in_range 0
  change tailProduct (fun _ => (1 : ℝ) ^ 2) 0 = (0 : ℝ) ^ 2 at heq
  rw [product_one 0 (fun _ => one_pow 2)] at heq
  norm_num at heq

private theorem deficit_rejected : ¬ deficitArena.Law scalarOne := by
  intro h
  have hsum : Summable (fun _ : ℕ => (1 : ℝ)) :=
    (h (fun _ => 1) scalarOne_in_range).mpr scalarOne_angles
  have hzero := hsum.tendsto_atTop_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)

private theorem oneRoleSensitivity {A : Arena} (R bad : Realization A.signature)
    [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor] (hbad : ¬ A.Law bad) :
    Sensitivity A R := by
  constructor
  · intro i
    exact ⟨bad, fun j h => (h (Subsingleton.elim j i)).elim,
      funext (fun e => isEmptyElim e), hbad⟩
  · intro e
    exact isEmptyElim e

def scalarExistsFamily :
    Registration scalarExistsArena (type_of% @exists_tailProduct_pos_iff_summable_arccos_sq) where
  actual := scalarTail
  bridge := Iff.rfl
  variation := ⟨exists_tailProduct_pos_iff_summable_arccos_sq, scalarZero, scalar_exists_rejected⟩
  sensitivity := oneRoleSensitivity (A := scalarExistsArena) scalarTail scalarZero scalar_exists_rejected
  dependence := scalar_tail_dependence

def scalarFixedFamily : Registration scalarFixedArena (type_of% @tailProduct_pos_iff) where
  actual := scalarTail
  bridge := Iff.rfl
  variation := ⟨tailProduct_pos_iff, scalarZero, scalar_fixed_rejected⟩
  sensitivity := oneRoleSensitivity (A := scalarFixedArena) scalarTail scalarZero scalar_fixed_rejected
  dependence := scalar_tail_dependence

def scalarSquareFamily : Registration scalarSquareArena (type_of% @tailProduct_sq) where
  actual := scalarTail
  bridge := Iff.rfl
  variation := ⟨tailProduct_sq, scalarZero, scalar_square_rejected⟩
  sensitivity := oneRoleSensitivity (A := scalarSquareArena) scalarTail scalarZero scalar_square_rejected
  dependence := scalar_tail_dependence

def deficitFamily :
    Registration deficitArena (type_of% @summable_deficit_iff_summable_arccos_sq) where
  actual := scalarDeficit
  bridge := Iff.rfl
  variation := ⟨summable_deficit_iff_summable_arccos_sq, scalarOne, deficit_rejected⟩
  sensitivity := oneRoleSensitivity (A := deficitArena) scalarDeficit scalarOne deficit_rejected
  dependence := by
    intro i
    cases i
    refine ⟨scalarIsolatedZero, 0, 1, ?_⟩
    change 1 - scalarIsolatedZero 0 ≠ 1 - scalarIsolatedZero 1
    norm_num [scalarIsolatedZero]

private abbrev phaseSignature : Signature where
  Params := Σ E : Type u, Σ g : NormedAddCommGroup E,
    Σ _ : @InnerProductSpace ℂ E _ (@NormedAddCommGroup.toSeminormedAddCommGroup E g),
      Σ _ : E, Σ _ : ℂ, ℂ
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def phaseReadout : ∀ i p, phaseSignature.{u}.State p → phaseSignature.{u}.Output i p :=
  fun _ p a =>
    letI := p.2.1
    letI := p.2.2.1
    ‖inner ℂ (p.2.2.2.2.1 • a) (p.2.2.2.2.2 • p.2.2.2.1)‖

private def phaseActual : Realization phaseSignature.{u} :=
  realize phaseSignature phaseReadout (fun e => nomatch e)

private def phaseZero : Realization phaseSignature.{u} :=
  realize phaseSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev phaseArena : Arena where
  signature := phaseSignature.{u}
  Law R := ∀ {E : Type u} [g : NormedAddCommGroup E] [h : InnerProductSpace ℂ E]
      (a b : E) (u v : ℂ) (_hu : ‖u‖ = 1) (_hv : ‖v‖ = 1),
    R.readout () ⟨E, g, h, b, u, v⟩ a = ‖inner ℂ a b‖

private theorem phase_rejected : ¬ phaseArena.{u}.Law phaseZero := by
  intro h
  have heq := h (axis.{u} 0) (axis.{u} 0) 1 1 (by simp) (by simp)
  change (0 : ℝ) = ‖inner ℂ (axis.{u} 0) (axis.{u} 0)‖ at heq
  exact zero_ne_one (heq.trans equal_overlap)

def phaseFamily : Registration phaseArena.{u} (type_of% @inner_norm_smul_phases.{u}) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@inner_norm_smul_phases.{u}, phaseZero, phase_rejected⟩
  sensitivity := oneRoleSensitivity (A := phaseArena) phaseActual phaseZero phase_rejected
  dependence := by
    intro i
    cases i
    refine ⟨⟨WitnessSpace.{u}, inferInstance, inferInstance, axis 1, 1, 1⟩, axis 0, axis 1, ?_⟩
    change ‖inner ℂ ((1 : ℂ) • axis.{u} 0) ((1 : ℂ) • axis.{u} 1)‖ ≠
      ‖inner ℂ ((1 : ℂ) • axis.{u} 1) ((1 : ℂ) • axis.{u} 1)‖
    simp only [one_smul, orthogonal_overlap, inner_self_eq_norm_sq_to_K, axis_norm]
    norm_num

def scalarExistsRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_tailProduct_pos_iff_summable_arccos_sq) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.QuantumBounds.CountableRayTailProducts.exists_tailProduct_pos_iff_summable_arccos_sq.__information_unit
  realizationName := ``scalarExistsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scalarExistsArena⟩
  objectArena := .source ⟨scalarExistsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scalarExistsArena ⟨scalarExistsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature scalarReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CountableRayTailProducts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def scalarFixedRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tailProduct_pos_iff) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.QuantumBounds.CountableRayTailProducts.tailProduct_pos_iff.__information_unit
  realizationName := ``scalarFixedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scalarFixedArena⟩
  objectArena := .source ⟨scalarFixedArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scalarFixedArena ⟨scalarFixedFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature scalarReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CountableRayTailProducts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def scalarSquareRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@tailProduct_sq) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.QuantumBounds.CountableRayTailProducts.tailProduct_sq.__information_unit
  realizationName := ``scalarSquareFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scalarSquareArena⟩
  objectArena := .source ⟨scalarSquareArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scalarSquareArena ⟨scalarSquareFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature scalarReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CountableRayTailProducts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def deficitRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@summable_deficit_iff_summable_arccos_sq) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.QuantumBounds.CountableRayTailProducts.summable_deficit_iff_summable_arccos_sq.__information_unit
  realizationName := ``deficitFamily
  realizationSource := none
  generated := false
  arena := .source ⟨deficitArena⟩
  objectArena := .source ⟨deficitArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source deficitArena ⟨deficitFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature deficitReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CountableRayTailProducts
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def phaseRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@inner_norm_smul_phases.{u}) (Realization phaseSignature.{u}) Unit Unit where
  unitName := `D5.S3.QuantumBounds.CountableRayTailProducts.inner_norm_smul_phases.__information_unit
  realizationName := ``phaseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena.{u}⟩
  objectArena := .source ⟨phaseArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena.{u} ⟨phaseFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature.{u} phaseReadout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.CountableRayTailProducts
    definition := none
    coordinates := #[0, 4, 5, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuantumBounds.CountableRayTailProducts
