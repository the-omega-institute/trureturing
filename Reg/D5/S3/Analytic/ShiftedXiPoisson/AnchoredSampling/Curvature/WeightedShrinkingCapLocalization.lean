import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedShrinkingCapLocalization
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the normalized depth gap in the near-minimizer limit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedShrinkingCapLocalization
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedShrinkingCapLocalization

open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Sample) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ p => p.1.2-p.1.1) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def gapArena : Arena where
  signature := signature
  Law model :=
    let readGap := model.readout () ()
    ∃ C ≥ 0,
      (∀ {α β γ c : ℝ}, 0 ≤ α → 0 ≤ β → 0 ≤ γ → c ∈ Icc 0 (1/2) →
      ∀ {z d : ℝ × ℝ}, z ∈ depthTriangle 1 → (1:ℝ)/3 ≤ z.1 → d.1^2+d.2^2 = 1 →
        |lineHessian (normalizeCost α β γ c) z d - lineHessian (limitingCost α β γ) z d -
          capSmoothCornerCorrection α β c| ≤
          C*c*(lineHessian (limitingCost α β γ) z d-4*(α+β))) ∧
    ∀ {a : ℝ}, 0 < a → ∀ t cap : ℝ → ℝ,
    (∀ᶠ e : ℝ in 𝓝[>] 0, t e ∈ Icc 0 1) →
    (∀ᶠ e : ℝ in 𝓝[>] 0, 0 < cap e) →
    Tendsto cap (𝓝[>] 0) (𝓝 0) →
    let b := fun e => a*e*t e
    let g := fun e => a*e*(1-t e)
    let F := fun e (p : Sample) => lineHessian (normalizeCost a (b e) (g e) (cap e)) p.1 p.2
    let M := fun e => (cap e)^5 * optimalPhysicalModulus a (b e) (g e) (cap e)
    let G := fun e => hess a (b e) (g e)
    let L := fun e => sInf (G e '' cappedUnitDirections)
    let B := fun e => 4 * (a + b e)
    let D := {p : Sample | p ∈ cappedUnitDirections ∧ (1:ℝ) / 3 ≤ p.1.1}
    let J := fun e => capSmoothCornerCorrection a (b e) (cap e)
    (∀ᶠ e : ℝ in 𝓝[>] 0,
        |M e - L e - J e| ≤ C * cap e * (L e - B e) ∧
        ∀ p ∈ D,
          (1 - C * cap e) * (G e p - L e) - 2 * (C * cap e) * (L e - B e) ≤ F e p - M e ∧
          F e p - M e ≤ (1 + C * cap e) * (G e p - L e) + 2 * (C * cap e) * (L e - B e)) ∧
    (∃ K ≥ 0, ∀ᶠ e : ℝ in 𝓝[>] 0, |M e - L e - J e| ≤ K * cap e * fourthRoot e) ∧
      ∀ p : ℝ → Sample, (∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections) →
        (Tendsto (fun e => (F e (p e)-M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ↔
          Tendsto (fun e => (1-(p e).1.2)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun e => readGap (p e)/fourthRoot e) (𝓝[>] 0) (𝓝 r₀) ∧
          Tendsto (fun e => ((p e).2.1+(p e).2.2)^2/fourthRoot e) (𝓝[>] 0) (𝓝 0))

private theorem zero_rejected : ¬ gapArena.Law zeroReadout := by
  rintro ⟨_, _, _, h⟩
  have hE : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hPos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < fourthRoot e :=
    hE.mono fun _ he => fourthRoot_pos he
  have hShrink : Tendsto fourthRoot (𝓝[>] (0:ℝ)) (𝓝 0) :=
    fourthRoot_tendsto.mono_right nhdsWithin_le_nhds
  have hShare : ∀ᶠ e : ℝ in 𝓝[>] 0, (0:ℝ) ∈ Icc 0 1 :=
    Eventually.of_forall fun _ => by norm_num
  have hCap : ∀ᶠ e : ℝ in 𝓝[>] 0, fourthRoot e ∈ Ioc 0 1 := by
    have hSmall := hShrink.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))
    filter_upwards [hPos,hSmall] with e hp hs using ⟨hp,hs⟩
  obtain ⟨p,hp,hNear⟩ :=
    (weighted_near_minimizer_localization (a := 1) (by norm_num)
      (fun _ => 0) fourthRoot hShare).1 hCap
  have hLaw := h (a := 1) (by norm_num) (fun _ => 0) fourthRoot hShare hPos hShrink
  have hGeometry := (hLaw.2.2 p (hp.mono fun _ h => h.1)).mp hNear
  have hGap : Tendsto (fun e : ℝ => (0:ℝ)/fourthRoot e) (𝓝[>] 0) (𝓝 r₀) :=
    hGeometry.2.1
  have hZero : Tendsto (fun e : ℝ => (0:ℝ)/fourthRoot e) (𝓝[>] 0) (𝓝 0) := by
    simp only [zero_div]
    exact tendsto_const_nhds
  have hr₀ : 0 < r₀ := fourthRoot_pos (by norm_num)
  exact hr₀.ne' (tendsto_nhds_unique hGap hZero)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), ((1/4,1),(1,0)), ((1/2,1),(1,0)), ?_⟩
  change (1:ℝ)-1/4 ≠ 1-1/2
  norm_num

noncomputable def shrinkingCapFamily : Registration gapArena (type_of% @weighted_shrinking_cap_localization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_shrinking_cap_localization, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity gapArena.Law actual
    zeroReadout zero_rejected
  dependence := dependence



set_option linter.style.longLine false in
noncomputable def shrinkingCapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_shrinking_cap_localization) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedShrinkingCapLocalization.weighted_shrinking_cap_localization.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedShrinkingCapLocalization.shrinkingCapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena ⟨shrinkingCapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedShrinkingCapLocalization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedShrinkingCapLocalization
