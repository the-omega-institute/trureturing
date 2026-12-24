import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for exact directional minimization at small positive scales. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

open private jointSeparation_smooth_pos from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
open private mean_direction_unit from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {c t r q : ℝ}, c ∈ Ioo 0 1 → anchorRadialNumerator c = 0 → 0 < t → 0 < r →
    depths (t, r, q) ∈ depthTriangle 1 → 0 < jointSeparation c (t, r, q) →
    let H (d : ℝ × ℝ) := readH (c, t ^ 5, depths (t, r, q), d)
    let V := diagonalCurvature c 1 + t ^ 2 * reducedJointProfile c (t, r, q)
    let dStar := jointDirection c (t, r, q)
    euclideanSquare dStar = 1 ∧ H dStar = V ∧
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
        V ≤ H d ∧ (H d = V ↔ d = dStar ∨ d = -dStar)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, hInterval, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hrho : rho ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  obtain ⟨hSmooth, hPos⟩ :=
    jointSeparation_smooth_pos (r := 1) (q := 1) hrho zero_lt_one
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun t : ℝ => (t, (1 : ℝ), (1 : ℝ))) (𝓝[>] 0) (𝓝 (0, 1, 1)) :=
    hT.prodMk_nhds tendsto_const_nhds
  have hD := (hSmooth.continuousAt.tendsto.comp hp).eventually (Ioi_mem_nhds hPos)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hSmall := hT.eventually (Iio_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))
  obtain ⟨t, ht, htSmall, hPositive⟩ := (ht.and (hSmall.and hD)).exists
  have htPos : 0 < t := ht
  have htUpper : t < 1/2 := htSmall
  have hx : depths (t, 1, 1) ∈ depthTriangle 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [depths] <;> linarith
  obtain ⟨_, hV, hClass⟩ := law hrho hRoot htPos zero_lt_one hx hPositive
  let f (d : ℝ × ℝ) := d.1 + d.2
  have hGap := (hClass gapDirection gap_direction_unit).2.mp hV
  have hGapZero : f gapDirection = 0 := by simp [f, gapDirection]
  have hMeanPos : 0 < f meanDirection := by
    have hSqrt := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    simpa [f, meanDirection] using hSqrt
  have hNeg (d : ℝ × ℝ) : f (-d) = -f d := by simp [f]; ring
  have hZero : f (jointDirection rho (t, 1, 1)) = 0 := by
    rcases hGap with h | h
    · rwa [h] at hGapZero
    · rwa [h, hNeg, neg_eq_zero] at hGapZero
  apply hMeanPos.ne'
  rcases (hClass meanDirection mean_direction_unit).2.mp hV with h | h
  · rw [h, hZero]
  · rw [h, hNeg, hZero, neg_zero]

noncomputable def directionReductionFamily :
    Registration arena (type_of% @reduced_joint_profile_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reduced_joint_profile_exact, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def directionReductionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reduced_joint_profile_exact) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction.reduced_joint_profile_exact.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction.directionReductionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨directionReductionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
