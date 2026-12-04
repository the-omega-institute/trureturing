import D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The observed limit scale in the root convergence theorem. -/

set_option autoImplicit false

open Filter Set LeanInformationAudit
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance

open _root_.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanTruncatedBalanceDisplacement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev scaleSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actualScale : Realization scaleSignature :=
  realize scaleSignature (fun _ _ k => limitScale k) (fun e => nomatch e)

private def shiftedScale : Realization scaleSignature :=
  realize scaleSignature (fun _ _ k => limitScale k + 1) (fun e => nomatch e)

private def rootArena : Arena where
  signature := scaleSignature
  Law R := ∀ (correction : ℝ → ℝ → ℝ → ℝ), HasUniformGapCorrectionBound correction →
    ∀ (k : ℕ) (p q w : ℝ → ℝ),
      Tendsto q (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), w t ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) ∧
        correctedGapBalance correction k (p t) (q t) (gapScale k (p t) (q t)) (w t) = 0) →
      Tendsto w (𝓝[>] 0) (𝓝 (R.readout () () k))

private theorem rootShiftRejected : ¬ rootArena.Law shiftedScale := by
  intro h
  let U : ℝ → ℝ → ℝ → ℝ := fun _ _ _ => 0
  have hU : HasUniformGapCorrectionBound U := by
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intros
    simp [U]
  let p (t : ℝ) := t / 2
  have hq : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hpq : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < id t := by
    filter_upwards [hpos] with t ht
    simp only [p, id_eq]
    constructor <;> linarith
  let P (t y : ℝ) := y ∈ Icc (limitScale 0 / 2) (3 * limitScale 0 / 2) ∧
    correctedGapBalance U 0 (p t) (id t) (gapScale 0 (p t) (id t)) y = 0
  have hex : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y, P t y :=
    (eventually_unique_corrected_gap_root U hU 0 p id hq hpq).mono
      fun _ ⟨y, hy, hzero, _⟩ => ⟨y, ⟨hy.1.le, hy.2.le⟩, hzero⟩
  classical
  let w t := if ht : ∃ y, P t y then ht.choose else 0
  have hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t (w t) :=
    hex.mono fun _ ht => by simpa only [w, dite_eq_left ht] using ht.choose_spec
  have h₀ := corrected_gap_root_tendsto U hU 0 p id w hq hpq hw
  have h₁ := h U hU 0 p id w hq hpq hw
  have hEq := tendsto_nhds_unique h₀ h₁
  change limitScale 0 = limitScale 0 + 1 at hEq
  linarith

private theorem scaleDependence : ObservationalDependence scaleSignature actualScale := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), 0, 1, ?_⟩
  change limitScale 0 ≠ limitScale 1
  intro h
  have h₀ := limitScale_pow 0
  have h₁ := limitScale_pow 1
  have hp := limitScale_pos 0
  rw [← h] at h₁
  norm_num at h₀ h₁
  nlinarith only [h₀, h₁, hp, congrArg (fun x : ℝ => x * limitScale 0) h₀]

def rootScaleFamily : Registration rootArena (type_of% @corrected_gap_root_tendsto) where
  actual := actualScale
  bridge := Iff.rfl
  variation := ⟨@corrected_gap_root_tendsto, shiftedScale, rootShiftRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity rootArena.Law
    actualScale shiftedScale rootShiftRejected
  dependence := scaleDependence

def rootScaleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@corrected_gap_root_tendsto) (Realization scaleSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance.rootScaleAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance.rootScaleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rootArena⟩
  objectArena := .source ⟨rootArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rootArena ⟨rootScaleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scaleSignature actualScale.readout actualScale.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def halfGap (t : ℝ) : ℝ := t / 2

private theorem linearGap_tendsto : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem halfGap_ordered : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < halfGap t ∧ halfGap t < id t := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht] with t ht
  simp only [halfGap, id_eq]
  constructor <;> linarith

private abbrev balanceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℝ → ℝ → ℝ)
    (fun _ => ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)

private def actualBalance : Realization balanceSignature :=
  realize balanceSignature (fun _ _ U => correctedGapBalance U) (fun e => nomatch e)

private def constantBalance : Realization balanceSignature :=
  realize balanceSignature (fun _ _ _ _ _ _ _ _ => 1) (fun e => nomatch e)

private def balanceArena : Arena where
  signature := balanceSignature
  Law R := ∀ (U : ℝ → ℝ → ℝ → ℝ), HasUniformGapCorrectionBound U →
    ∀ (k : ℕ) (p q : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) →
    let c := limitScale k
    let f t := R.readout () () U k (p t) (q t) (gapScale k (p t) (q t))
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ Ioo (c / 2) (3 * c / 2), f t y = 0 ∧
      ∀ z ∈ Icc (c / 2) (3 * c / 2), f t z = 0 → z = y

private theorem constantBalanceRejected : ¬ balanceArena.Law constantBalance := by
  intro h
  let U : ℝ → ℝ → ℝ → ℝ := fun _ _ _ => 0
  have hU : HasUniformGapCorrectionBound U := by
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intros
    simp [U]
  obtain ⟨t, y, _, hy, _⟩ := (h U hU 0 halfGap id linearGap_tendsto halfGap_ordered).exists
  norm_num [constantBalance, realize] at hy

private theorem balanceDependence : ObservationalDependence balanceSignature actualBalance := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), (fun _ _ _ => 0), (fun _ _ _ => 1), ?_⟩
  intro he
  have hh := congrFun (congrFun (congrFun (congrFun (congrFun he 0) 1) 1) 0) 1
  have h : truncatedBalance 0 1 1 0 1 = truncatedBalance 0 1 1 0 1 + 2 := by
    simpa only [actualBalance, realize, correctedGapBalance, rescaledGapCorrection,
      gapNormalizer, zero_mul, mul_zero, one_mul, mul_one, one_pow, add_zero,
      one_add_one_eq_two] using hh
  linarith

def balanceFamily : Registration balanceArena (type_of% @eventually_unique_corrected_gap_root) where
  actual := actualBalance
  bridge := Iff.rfl
  variation := ⟨@eventually_unique_corrected_gap_root, constantBalance, constantBalanceRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity balanceArena.Law
    actualBalance constantBalance constantBalanceRejected
  dependence := balanceDependence

def balanceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventually_unique_corrected_gap_root) (Realization balanceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance.balanceAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance.balanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨balanceArena⟩
  objectArena := .source ⟨balanceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source balanceArena ⟨balanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize balanceSignature actualBalance.readout actualBalance.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "value", "body", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
