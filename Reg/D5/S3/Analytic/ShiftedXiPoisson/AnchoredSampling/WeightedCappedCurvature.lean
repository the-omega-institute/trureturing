import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Escape registration for the capped curvature and scaled trial certificates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set LeanInformationAudit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
  (transformedCost depthCoordinate transformRatios depthTriangle)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature
  (weighted_scaled_capped_trial_certificate weighted_capped_curvature_bounds)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter (weightedCost)
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ
    (fun _ => ℝ × (ℝ × (ℝ × ℝ))) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature
    (fun _ α input => transformedCost α input.1 input.2.1 input.2.2) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨1, (1, 0, (1 / 4, 1 / 2)), (1, 0, (1 / 3, 1 / 2)), ?_⟩
  change transformedCost 1 1 0 (1 / 4, 1 / 2) ≠ transformedCost 1 1 0 (1 / 3, 1 / 2)
  norm_num [transformedCost]


private def trialArena : Arena where
  signature := signature
  Law model :=
    ∀ {α : ℝ},
    let readCost := model.readout () α
    ∀ {β γ t : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ → t ∈ Ioc (0 : ℝ) 1 →
    let F := fun z => readCost (β, γ, z)
    let c := depthCoordinate t
    let m := 81 * β / (32 * c ^ 5)
    ∃ y ∈ legalRatios, IsMinOn (fun z : ℝ × ℝ => weightedCost α β γ t z.1 z.2) legalRatios y ∧
      ∀ x ∈ legalRatios, ∀ {multiplier R : ℝ}, 0 ≤ multiplier →
        let trial := transformRatios t x
        Real.sqrt ((fderiv ℝ F trial (1, 0)) ^ 2 + (fderiv ℝ F trial (0, 1) + multiplier) ^ 2) ≤ R →
        let target := transformRatios t y
        let numerator := R + Real.sqrt (R ^ 2 + 4 * m * (multiplier * (c - trial.2)))
        Real.sqrt ((trial.1 - target.1) ^ 2 + (trial.2 - target.2) ^ 2) ≤ numerator / (2 * m) ∧
        |t * x.1 - t * y.1| ≤ numerator / m ∧ |t * x.2 - t * y.2| ≤ numerator / m

private theorem trial_zero_rejected : ¬ trialArena.Law zeroReadout := by
  intro h
  obtain ⟨y, _, _, hBound⟩ := h (α := 1) (β := 1) (γ := 0) (t := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have zeroNorm (x : ℝ × ℝ) :
      Real.sqrt ((fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) x (1, 0)) ^ 2 +
          (fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) x (0, 1) + 0) ^ 2) ≤ 0 := by simp
  have hFirst := (hBound (1 / 4, 1 / 2) (by norm_num [legalRatios])
    (multiplier := 0) (R := 0) (le_refl 0) (zeroNorm _)).2.1
  have hSecond := (hBound (1 / 3, 1 / 2) (by norm_num [legalRatios])
    (multiplier := 0) (R := 0) (le_refl 0) (zeroNorm _)).2.1
  have h₁ : (1 / 2 : ℝ) * (1 / 4) = 1 / 2 * y.1 := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero, Real.sqrt_zero,
      zero_div, abs_nonpos_iff, sub_eq_zero] using hFirst
  have h₂ : (1 / 2 : ℝ) * (1 / 3) = 1 / 2 * y.1 := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero, Real.sqrt_zero,
      zero_div, abs_nonpos_iff, sub_eq_zero] using hSecond
  linarith only [h₁, h₂]

def scaledCappedTrialFamily :
    Registration trialArena (type_of% @weighted_scaled_capped_trial_certificate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_scaled_capped_trial_certificate, zeroReadout, trial_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity trialArena.Law actual
    zeroReadout trial_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def scaledCappedTrialAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_scaled_capped_trial_certificate) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature.weighted_scaled_capped_trial_certificate.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature.scaledCappedTrialFamily
  realizationSource := none
  generated := false
  arena := .source ⟨trialArena⟩
  objectArena := .source ⟨trialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source trialArena ⟨scaledCappedTrialFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def curvatureArena : Arena where
  signature := signature
  Law model :=
    ∀ {α : ℝ},
    let readCost := model.readout () α
    ∀ {β γ cap : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ → cap ∈ Ioc (0 : ℝ) 1 →
    let F := fun z => readCost (β, γ, z)
    ConvexOn ℝ (depthTriangle cap)
      (fun z => F z - (81 * β / (32 * cap ^ 5)) / 2 * (z.1 ^ 2 + z.2 ^ 2)) ∧
    ∀ m : ℝ, ConvexOn ℝ (depthTriangle cap) (fun z => F z - m / 2 * (z.1 ^ 2 + z.2 ^ 2)) →
      m ≤ 128 * (88 * α + 256 * β + 16 * γ) / cap ^ 5

private theorem curvature_zero_rejected : ¬ curvatureArena.Law zeroReadout := by
  intro h
  have hConvex := (h (α := 0) (β := 1) (γ := 0) (cap := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hx : ((1 / 4, 1) : ℝ × ℝ) ∈ depthTriangle 1 := by norm_num [depthTriangle]
  have hy : ((1 / 2, 1) : ℝ × ℝ) ∈ depthTriangle 1 := by norm_num [depthTriangle]
  have hMid : (1 / 2 : ℝ) • ((1 / 4, 1) : ℝ × ℝ) +
      (1 / 2 : ℝ) • ((1 / 2, 1) : ℝ × ℝ) = (3 / 8, 1) := by
    apply Prod.ext <;> norm_num [Prod.smul_mk, smul_eq_mul]
  have hJ := hConvex.2 hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hMid] at hJ
  norm_num [zeroReadout, realize, smul_eq_mul] at hJ

def curvatureFamily :
    Registration curvatureArena (type_of% @weighted_capped_curvature_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_capped_curvature_bounds, zeroReadout, curvature_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity curvatureArena.Law actual
    zeroReadout curvature_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def curvatureAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_capped_curvature_bounds) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature.weighted_capped_curvature_bounds.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature.curvatureFamily
  realizationSource := none
  generated := false
  arena := .source ⟨curvatureArena⟩
  objectArena := .source ⟨curvatureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source curvatureArena ⟨curvatureFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature
