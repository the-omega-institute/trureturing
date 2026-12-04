import D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Readouts for the corrected balance and its root convergence. -/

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

private def bandArena : Arena where
  signature := balanceSignature
  Law R := ∀ (U : ℝ → ℝ → ℝ → ℝ), HasUniformGapCorrectionBound U →
    ∀ (k : ℕ) (p q : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) →
    let l := fun t => gapScale k (p t) (q t)
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    let f t := R.readout () () U k (p t) (q t) (l t)
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn (f t) band ∧ StrictMonoOn (f t) band) ∧
    (∀ v ∈ band, Tendsto (fun t => f t v) (𝓝[>] 0)
      (𝓝 (2 * v ^ (k + 2) - 4 * ((k : ℝ) + 1))))

private theorem constantBandRejected : ¬ bandArena.Law constantBalance := by
  intro h
  let U : ℝ → ℝ → ℝ → ℝ := fun _ _ _ => 0
  have hU : HasUniformGapCorrectionBound U := by
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intros
    simp [U]
  obtain ⟨t, _, hmono⟩ := (h U hU 0 halfGap id linearGap_tendsto halfGap_ordered).1.exists
  have hc := limitScale_pos 0
  have hlt : limitScale 0 / 2 < 3 * limitScale 0 / 2 := by linarith
  have hstrict := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  exact (lt_irrefl (1 : ℝ)) hstrict

def bandFamily : Registration bandArena (type_of% @corrected_gap_balance_on_band) where
  actual := actualBalance
  bridge := Iff.rfl
  variation := ⟨@corrected_gap_balance_on_band, constantBalance, constantBandRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity bandArena.Law
    actualBalance constantBalance constantBandRejected
  dependence := balanceDependence

def bandAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@corrected_gap_balance_on_band) (Realization balanceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance.bandAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance.bandFamily
  realizationSource := none
  generated := false
  arena := .source ⟨bandArena⟩
  objectArena := .source ⟨bandArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source bandArena ⟨bandFamily⟩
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
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value", "body", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def reciprocalGap : Realization balanceSignature :=
  realize balanceSignature (fun _ _ _ _ _ q _ _ => q⁻¹) (fun e => nomatch e)

private def actualRescaled : Realization balanceSignature :=
  realize balanceSignature (fun _ _ U => rescaledGapCorrection U) (fun e => nomatch e)

private def boundedRescaledArena : Arena where
  signature := balanceSignature
  Law R := ∀ (U : ℝ → ℝ → ℝ → ℝ), HasUniformGapCorrectionBound U → ∀ k : ℕ,
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ {p q l : ℝ}, |p| ≤ 1 → |q| ≤ 1 → 0 ≤ l → l ≤ 1 → l * (3 * c / 2) ≤ 1 / 2 →
      ∀ {x y : ℝ}, x ∈ band → y ∈ band →
        |R.readout () () U k p q l x| ≤ A ∧
        |rescaledGapCorrection U k p q l x - rescaledGapCorrection U k p q l y| ≤
          B * |x - y|

private def uniformRescaledArena : Arena where
  signature := balanceSignature
  Law R := ∀ (U : ℝ → ℝ → ℝ → ℝ), HasUniformGapCorrectionBound U →
    ∀ (k : ℕ) (p q : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t ∧ p t < q t) →
    let l := fun t => gapScale k (p t) (q t)
    let c := limitScale k
    let band := Icc (c / 2) (3 * c / 2)
    let g t := R.readout () () U k (p t) (q t) (l t)
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ t in 𝓝[>] 0, ∀ x ∈ band, ∀ y ∈ band,
      |g t x| ≤ A ∧ |g t x - g t y| ≤ B * |x - y|

private theorem zeroCorrectionBound : HasUniformGapCorrectionBound (fun _ _ _ => 0) := by
  refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
  intros
  simp

private theorem limitScale_mem_band (k : ℕ) :
    limitScale k ∈ Icc (limitScale k / 2) (3 * limitScale k / 2) := by
  have h := limitScale_pos k
  exact ⟨by linarith, by linarith⟩

private theorem reciprocalBoundRejected : ¬ boundedRescaledArena.Law reciprocalGap := by
  intro h
  obtain ⟨A, B, hA, _, hbound⟩ := h (fun _ _ _ => 0) zeroCorrectionBound 0
  have hAp : 0 < A + 1 := by linarith
  have hq : |(A + 1)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hAp)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have ha := (hbound (p := 0) (q := (A + 1)⁻¹) (l := 0)
    (by norm_num) hq le_rfl (by norm_num) (by norm_num)
    (limitScale_mem_band 0) (limitScale_mem_band 0)).1
  change |((A + 1)⁻¹)⁻¹| ≤ A at ha
  rw [inv_inv, abs_of_pos hAp] at ha
  linarith

private theorem reciprocalUniformRejected : ¬ uniformRescaledArena.Law reciprocalGap := by
  intro h
  obtain ⟨A, B, hA, _, hbound⟩ :=
    h (fun _ _ _ => 0) zeroCorrectionBound 0 halfGap id linearGap_tendsto halfGap_ordered
  have hAp : 0 < A + 1 := by linarith
  have hsmall := linearGap_tendsto.eventually (Iio_mem_nhds (inv_pos.mpr hAp))
  obtain ⟨t, ht, hlt, h⟩ := (halfGap_ordered.and (hsmall.and hbound)).exists
  have htp : 0 < t := ht.1.trans ht.2
  have ha := (h (limitScale 0) (limitScale_mem_band 0)
    (limitScale 0) (limitScale_mem_band 0)).1
  change |t⁻¹| ≤ A at ha
  rw [abs_of_pos (inv_pos.mpr htp)] at ha
  change t < (A + 1)⁻¹ at hlt
  have hrec := (lt_inv_comm₀ htp hAp).mp hlt
  linarith

private theorem rescaledDependence : ObservationalDependence balanceSignature actualRescaled := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(), (fun _ _ _ => 0), (fun _ _ _ => 1), ?_⟩
  intro he
  have heval := congrFun (congrFun (congrFun (congrFun (congrFun he 0) 0) 0) 0) 1
  norm_num [actualRescaled, realize, rescaledGapCorrection] at heval

def boundedRescaledFamily : Registration boundedRescaledArena
    (type_of% @bounded_rescaledGapCorrection) where
  actual := actualRescaled
  bridge := Iff.rfl
  variation := ⟨@bounded_rescaledGapCorrection, reciprocalGap, reciprocalBoundRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity boundedRescaledArena.Law
    actualRescaled reciprocalGap reciprocalBoundRejected
  dependence := rescaledDependence

def uniformRescaledFamily : Registration uniformRescaledArena
    (type_of% @eventually_uniform_rescaledGapCorrection) where
  actual := actualRescaled
  bridge := Iff.rfl
  variation := ⟨@eventually_uniform_rescaledGapCorrection, reciprocalGap, reciprocalUniformRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity uniformRescaledArena.Law
    actualRescaled reciprocalGap reciprocalUniformRejected
  dependence := rescaledDependence

def boundedRescaledAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bounded_rescaledGapCorrection) (Realization balanceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance.boundedRescaledAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance.boundedRescaledFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundedRescaledArena⟩
  objectArena := .source ⟨boundedRescaledArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundedRescaledArena ⟨boundedRescaledFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize balanceSignature actualRescaled.readout actualRescaled.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg",
        "arg", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "fn", "fn",
        "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def uniformRescaledAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventually_uniform_rescaledGapCorrection) (Realization balanceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance.uniformRescaledAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance.uniformRescaledFamily
  realizationSource := none
  generated := false
  arena := .source ⟨uniformRescaledArena⟩
  objectArena := .source ⟨uniformRescaledArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniformRescaledArena ⟨uniformRescaledFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize balanceSignature actualRescaled.readout actualRescaled.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value", "body", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.GapAsymptotics.NymanCorrectedBalance
