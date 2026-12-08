import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The weighted endpoint transition reads the original scale-one inverse cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingStability (triplePositiveFactor)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Filter LeanInformationAudit Set
open scoped Topology

private def interiorDesign : ℝ × ℝ := (1 / 3, 2 / 3)

private theorem interiorDesign_mem : interiorDesign ∈ legalRatios := by
  norm_num [interiorDesign, legalRatios]

private abbrev quadraticSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ × ℝ) (fun _ => ℝ)

private def quadraticActual : Realization quadraticSignature :=
  realize quadraticSignature (fun _ w p => weightedCost w.1 w.2.1 (w.1 - w.2.2) 1 p.1 p.2)
    (fun e => nomatch e)

private def quadraticZero : Realization quadraticSignature :=
  realize quadraticSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def quadraticArena : Arena where
  signature := quadraticSignature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ opt : ℝ → ℝ × ℝ,
    (∀ δ ∈ Icc (0 : ℝ) α, opt δ ∈ legalRatios ∧
      IsMinOn (fun p => R.readout () ⟨α, β, δ⟩ p) legalRatios (opt δ)) →
    let x₀ := (opt 0).1
    let A₀ := (α + β) * triplePositiveFactor 1 x₀ - α / (4 * x₀)
    let C := (1 - x₀) / (4 * A₀ + α * (2 - x₀))
    0 < C ∧
      Tendsto (fun δ => Real.sqrt (1 - (opt δ).2) / δ) (𝓝[>] (0 : ℝ)) (𝓝 C) ∧
      Tendsto (fun δ => (1 - (opt δ).2) / δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (C ^ 2))

private theorem quadratic_zero_rejected : ¬ quadraticArena.Law quadraticZero := by
  intro h
  have hp := h (α := 1) (β := 1) (by norm_num) (by norm_num) (fun _ => interiorDesign)
    (fun _ _ => ⟨interiorDesign_mem, fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl⟩)
  have hlim := hp.2.2
  have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hprod := hlim.mul (hδ.pow 2)
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero] at hprod
  have hconst : Tendsto (fun _ : ℝ => (1 : ℝ) - interiorDesign.2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply hprod.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
    exact div_mul_cancel₀ _ (pow_ne_zero _ (mem_Ioi.mp hδ).ne')
  have he : (1 : ℝ) - interiorDesign.2 = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  norm_num [interiorDesign] at he

private theorem inner_only_cost (y : ℝ) (hxy : (1 / 2 : ℝ) < y) (hy : y ≤ 1) :
    weightedCost 0 1 0 1 (1 / 2) y =
      ((8 - 2 * y) / (y - 1 / 2)) * triplePositiveFactor 1 (1 / 2) := by
  have hscalar := weightedCost_eq_scalar
    (α := 0) (β := 1) (γ := 0) (t := 1) (x := 1 / 2) (y := y)
    le_rfl zero_le_one le_rfl ⟨zero_lt_one, le_rfl⟩ (by norm_num) hxy hy
  refine hscalar.trans ?_
  change ((8 - 2 * (1 * y)) *
      ((0 + 1) * triplePositiveFactor 1 (1 / 2) - 0 * 1 / (4 * (1 / 2))) +
    (8 - 2 * (1 * (1 / 2))) * ((0 - 0) * triplePositiveFactor 1 y + 0 * 1 / (4 * y))) /
      (y - 1 / 2) = _
  ring

private theorem inner_only_distinct :
    weightedCost 0 1 0 1 (1 / 2) (3 / 4) ≠ weightedCost 0 1 0 1 (1 / 2) 1 := by
  let P := triplePositiveFactor 1 (1 / 2)
  have hcoeff₁ : ((8 - 2 * (3 / 4)) / ((3 / 4) - (1 / 2)) : ℝ) = 26 := by norm_num
  have hcoeff₂ : ((8 - 2 * 1) / (1 - (1 / 2)) : ℝ) = 12 := by norm_num
  have hp : weightedCost 0 1 0 1 (1 / 2) (3 / 4) = 26 * P :=
    (inner_only_cost (3 / 4) (by norm_num) (by norm_num)).trans
      (congrArg (fun c => c * P) hcoeff₁)
  have hq : weightedCost 0 1 0 1 (1 / 2) 1 = 12 * P :=
    (inner_only_cost 1 (by norm_num) le_rfl).trans
      (congrArg (fun c => c * P) hcoeff₂)
  have hP : 0 < P := by
    unfold P triplePositiveFactor
    positivity
  intro he
  have h : 26 * P = 12 * P := hp.symm.trans (he.trans hq)
  linarith only [h, hP]

private theorem quadratic_dependence : ObservationalDependence quadraticSignature quadraticActual := by
  intro _
  refine ⟨⟨0, 1, 0⟩, (1 / 2, 3 / 4), (1 / 2, 1), ?_⟩
  change weightedCost 0 1 (0 - 0) 1 (1 / 2) (3 / 4) ≠
    weightedCost 0 1 (0 - 0) 1 (1 / 2) 1
  rw [sub_self]
  exact inner_only_distinct

private def analyticArena : Arena where
  signature := quadraticSignature
  Law R := ∀ {α β : ℝ}, 0 < α → 0 < β → ∀ opt : ℝ → ℝ × ℝ,
    (∀ δ ∈ Icc (0 : ℝ) α, opt δ ∈ legalRatios ∧
      IsMinOn (fun p => R.readout () ⟨α, β, δ⟩ p) legalRatios (opt δ)) →
    ∃ branch : ℝ → ℝ × ℝ, AnalyticAt ℝ branch 0 ∧ branch 0 = ((opt 0).1, 0) ∧
      branch =ᶠ[𝓝[>] (0 : ℝ)] fun δ => ((opt δ).1, Real.sqrt (1 - (opt δ).2))

private theorem analytic_zero_rejected : ¬ analyticArena.Law quadraticZero := by
  intro h
  obtain ⟨branch, hanalytic, hzero, hevent⟩ :=
    h (α := 1) (β := 1) (by norm_num) (by norm_num) (fun _ => interiorDesign)
      (fun _ _ => ⟨interiorDesign_mem, fun _ _ => by
        change (0 : ℝ) ≤ 0
        exact le_rfl⟩)
  have hlim : Tendsto (fun δ => (branch δ).2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht := (continuous_snd.continuousAt.comp hanalytic.continuousAt).tendsto
    change Tendsto (fun δ => (branch δ).2) (𝓝 0) (𝓝 (branch 0).2) at ht
    rw [hzero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hroot : Tendsto (fun _ : ℝ => Real.sqrt (1 - interiorDesign.2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply hlim.congr'
    exact hevent.mono fun _ hδ => congrArg Prod.snd hδ
  have hs := tendsto_nhds_unique tendsto_const_nhds hroot
  have hp : 0 < Real.sqrt (1 - interiorDesign.2) :=
    Real.sqrt_pos.2 (by norm_num [interiorDesign])
  exact hp.ne' hs

def analyticFamily : Registration analyticArena (type_of% @weighted_optimizer_root_analytic) where
  actual := quadraticActual
  bridge := Iff.rfl
  variation := ⟨@weighted_optimizer_root_analytic, quadraticZero, analytic_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    analyticArena.Law quadraticActual quadraticZero analytic_zero_rejected
  dependence := quadratic_dependence

set_option linter.style.longLine false in
def analyticAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_optimizer_root_analytic) (Realization quadraticSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic.weighted_optimizer_root_analytic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic.analyticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨analyticArena⟩
  objectArena := .source ⟨analyticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source analyticArena ⟨analyticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadraticSignature quadraticActual.readout quadraticActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "body",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def quadraticFamily : Registration quadraticArena (type_of% @weighted_outer_quadratic_gap) where
  actual := quadraticActual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_quadratic_gap, quadraticZero, quadratic_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    quadraticArena.Law quadraticActual quadraticZero quadratic_zero_rejected
  dependence := quadratic_dependence

set_option linter.style.longLine false in
def quadraticAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_quadratic_gap) (Realization quadraticSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic.weighted_outer_quadratic_gap.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic.quadraticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quadraticArena⟩
  objectArena := .source ⟨quadraticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quadraticArena ⟨quadraticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quadraticSignature quadraticActual.readout quadraticActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "body",
        "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionQuadratic
