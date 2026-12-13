import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the moving-cap Hessian. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open ProfileHalfGap
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

open JointDirectionReduction

open private jointSeparation_smooth_pos from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho c t w r q : ℝ}, c ∈ Ioo 0 1 → 0 < t →
    0 < 1-t*w → rho < 1 → c*(1-t*w) = rho →
    anchorRadialNumerator rho = 0 → 0 < r →
    depths (t,r,q) ∈ depthTriangle 1 → 0 < jointSeparation c (t,r,q) →
    let H (d : ℝ × ℝ) := readH (c,t^5,depths (t,r,q),d)
    let V := diagonalCurvature c (1-t*w) + t^2*reducedMovingProfile rho c w (t,r,q)
    let dStar := movingJointDirection rho c w (t,r,q)
    euclideanSquare dStar = 1 ∧ H dStar = V ∧
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
        V ≤ H d ∧ (H d = V ↔ d = dStar ∨ d = -dStar)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, hInterval, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hρ : rho ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  obtain ⟨hs, hp⟩ := jointSeparation_smooth_pos (r := 1) (q := 1) hρ zero_lt_one
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hPair : Tendsto (fun t : ℝ => (t, (1 : ℝ), (1 : ℝ))) (𝓝[>] 0) (𝓝 (0,1,1)) :=
    ht.prodMk_nhds tendsto_const_nhds
  have hSep := (hs.continuousAt.tendsto.comp hPair).eventually (Ioi_mem_nhds hp)
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hSmall := ht.eventually (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨t, ht, hSmall, hSep⟩ := (hPos.and (hSmall.and hSep)).exists
  have hx : depths (t,1,1) ∈ depthTriangle 1 := by
    refine ⟨?_,?_,?_⟩ <;> dsimp [depths] <;> linarith
  have hc : 0 < 1-t*(0:ℝ) := by simp
  have hProduct : rho*(1-t*(0:ℝ)) = rho := by simp
  obtain ⟨_, hValue, hDirections⟩ :=
    law hρ ht hc hρ.2 hProduct hRoot zero_lt_one hx hSep
  let e := movingJointDirection rho rho 0 (t,1,1)
  have hU : euclideanSquare ((1,0) : ℝ × ℝ) = 1 := by norm_num [euclideanSquare]
  have hV : euclideanSquare ((0,1) : ℝ × ℝ) = 1 := by norm_num [euclideanSquare]
  have hEq₁ : ((1,0) : ℝ × ℝ) = e ∨ ((1,0) : ℝ × ℝ) = -e :=
    (hDirections _ hU).2.mp hValue
  have hEq₂ : ((0,1) : ℝ × ℝ) = e ∨ ((0,1) : ℝ × ℝ) = -e :=
    (hDirections _ hV).2.mp hValue
  have h₁ : (1:ℝ) = e.1^2 := by
    rcases hEq₁ with h|h <;>
      simpa only [Prod.fst_neg, neg_sq, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        congrArg (fun x : ℝ × ℝ => x.1 ^ 2) h
  have h₂ : (0:ℝ) = e.1^2 := by
    rcases hEq₂ with h|h <;>
      simpa only [Prod.fst_neg, neg_sq, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        congrArg (fun x : ℝ × ℝ => x.1 ^ 2) h
  linarith

noncomputable def movingDirectionFamily :
    Registration arena (type_of% @reduced_moving_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reduced_moving_exact, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def movingDirectionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reduced_moving_exact) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile.reduced_moving_exact.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile.movingDirectionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨movingDirectionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
