import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the normalized depth gap in the near-minimizer limit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization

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
    ∀ {a : ℝ}, 0 < a → ∀ t cap : ℝ → ℝ,
    (∀ᶠ e : ℝ in 𝓝[>] 0, t e ∈ Icc 0 1) →
    (∀ᶠ e : ℝ in 𝓝[>] 0, 0 < cap e) →
    Tendsto cap (𝓝[>] 0) (𝓝 0) →
    (∃ B, ∀ᶠ e : ℝ in 𝓝[>] 0, cap e/fourthRoot e ≤ B) →
    let b := fun e => a*e*t e
    let g := fun e => a*e*(1-t e)
    let M := fun e => (cap e)^5 * optimalPhysicalModulus a (b e) (g e) (cap e)
    let near := fun p : ℝ → Sample =>
      (∀ᶠ e : ℝ in 𝓝[>] 0, p e ∈ cappedUnitDirections) ∧
      Tendsto (fun e => (lineHessian (normalizeCost a (b e) (g e) (cap e))
        (p e).1 (p e).2 - M e)/fourthRoot e) (𝓝[>] 0) (𝓝 0)
    (∃ p, near p) ∧
    ∀ p, near p →
      Tendsto (fun e => (1-(p e).1.2)/fourthRoot e) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun e => readGap (p e)/fourthRoot e) (𝓝[>] 0) (𝓝 r₀) ∧
      Tendsto (fun e => ((p e).2.1+(p e).2.2)^2/fourthRoot e) (𝓝[>] 0) (𝓝 0)

private theorem zero_rejected : ¬ gapArena.Law zeroReadout := by
  intro h
  have hE : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hPos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < fourthRoot e :=
    hE.mono fun _ he => fourthRoot_pos he
  have hCap : Tendsto fourthRoot (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [fourthRoot] using fourthRoot_cont.continuousAt.tendsto.comp
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0))
  have hRatio : ∃ B, ∀ᶠ e : ℝ in 𝓝[>] 0, fourthRoot e/fourthRoot e ≤ B :=
    ⟨1, hPos.mono fun _ he => (div_self he.ne').le⟩
  have hLaw := h (a := 1) (by norm_num) (fun _ => 0) fourthRoot
    (Eventually.of_forall fun _ => by norm_num) hPos hCap hRatio
  obtain ⟨p,hp⟩ := hLaw.1
  have hGap : Tendsto (fun e : ℝ => (0:ℝ)/fourthRoot e) (𝓝[>] 0) (𝓝 r₀) := (hLaw.2 p hp).2.1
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

noncomputable def nearMinimizerFamily : Registration gapArena (type_of% @weighted_near_minimizer_localization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_near_minimizer_localization, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity gapArena.Law actual
    zeroReadout zero_rejected
  dependence := dependence



set_option linter.style.longLine false in
noncomputable def nearMinimizerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_near_minimizer_localization) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization.weighted_near_minimizer_localization.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization.nearMinimizerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena⟩
  objectArena := .source ⟨gapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena ⟨nearMinimizerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedNearMinimizerLocalization
