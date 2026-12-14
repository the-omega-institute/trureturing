import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for the depth error around the moving-cap minimum. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap AllPathWeakGap WeightedCappedLimit SignedDirectionGain
open ProfileHalfGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open ContinuousLinearMap
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*A))^((5 : ℝ)⁻¹)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∀ η > 0, ∃ R > 0, ∃ α > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        0 ≤ μ ∧ μ*(x.1-x.2) = 0 ∧
          (∀ z ∈ Metric.ball (k,k) R, z.1 ≤ z.2 →
            ∃ dStar, (depths (p.1,z),dStar) ∈ cappedUnitDirections ∧
              (∀ d, (depths (p.1,z),d) ∈ cappedUnitDirections →
                H p (depths (p.1,z),dStar) ≤ H p (depths (p.1,z),d)) ∧
              |(H p (depths (p.1,z),dStar)-Q p)/p.1^2 - μ*(z.2-z.1) -
                (5*A*(z.1-x.1)^2+D*(z.2-x.2)^2)| ≤ η*((z.1-x.1)^2+(z.2-x.2)^2)) ∧
          ∀ sample ∈ cappedUnitDirections, H p sample < Q p + α*p.1^2 →
            let z := scaledDepth p.1 sample.1
            μ*(z.2-z.1) + (5*A-η)*(z.1-x.1)^2+(D-η)*(z.2-x.2)^2 ≤ (H p sample-Q p)/p.1^2

set_option maxHeartbeats 1000000 in
private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let k := (3*leadingGap rho 1/(2*A))^((5 : ℝ)⁻¹)
  obtain ⟨_,hA,_,hD,_,_,_,_,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  let η := min (5*A) D / 2
  have hη : 0 < η := half_pos (lt_min (by dsimp [A]; positivity) hD)
  have hηA : η < 5*A := (half_lt_self (lt_min (by dsimp [A]; positivity) hD)).trans_le (min_le_left _ _)
  have hηD : η < D := (half_lt_self (lt_min (by dsimp [A]; positivity) hD)).trans_le (min_le_right _ _)
  obtain ⟨R,hR,_,_,hLoc⟩ := law hRoot η hη
  have hp : Tendsto (fun t : ℝ => (t,k)) (𝓝[>] 0) (𝓝 (0,k)) :=
    (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hAttain⟩ := (htPos.and (hp.eventually hLoc)).exists
  obtain ⟨y,hy,hyQ,_,_,hAll,_⟩ := hAttain ht
  let x := scaledDepth t y.1
  have hPoint (u : ℝ) (hu : (u,u) ∈ Metric.ball (k,k) R) : x.1 = u := by
    obtain ⟨d,_,_,herr⟩ := hAll (u,u) hu le_rfl
    have hQ : sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0:ℝ)) '' cappedUnitDirections) = 0 := by
      exact hyQ.symm
    change |(0-sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0:ℝ)) '' cappedUnitDirections))/t^2 -
      (movingGradient rho ((t,k),x)).2*(u-u)-(5*A*(u-x.1)^2+D*(u-x.2)^2)| ≤
        η*((u-x.1)^2+(u-x.2)^2) at herr
    rw [hQ, sub_self, zero_div, sub_self, zero_sub] at herr
    have hb := (abs_le.mp herr).1
    have ha := sub_pos.mpr hηA
    have hd := sub_pos.mpr hηD
    have h₂ := mul_nonneg hd.le (sq_nonneg (u-x.2))
    by_contra hn
    have h₁ := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))
    nlinarith only [hb,h₁,h₂]
  have h0 : (k,k) ∈ Metric.ball ((k,k) : ℝ × ℝ) R := Metric.mem_ball_self hR
  have h1 : (k+R/2,k+R/2) ∈ Metric.ball ((k,k) : ℝ × ℝ) R := by
    rw [Metric.mem_ball,Prod.dist_eq,max_self,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hR)]
    exact half_lt_self hR
  have he := (hPoint k h0).symm.trans (hPoint (k+R/2) h1)
  linarith only [he,hR]

noncomputable def movingContactNearMinimizerFamily :
    Registration arena (type_of% @moving_cap_near_minimum_depth_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_near_minimum_depth_error, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def movingContactNearMinimizerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_near_minimum_depth_error) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer.moving_cap_near_minimum_depth_error.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer.movingContactNearMinimizerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨movingContactNearMinimizerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactNearMinimizer
