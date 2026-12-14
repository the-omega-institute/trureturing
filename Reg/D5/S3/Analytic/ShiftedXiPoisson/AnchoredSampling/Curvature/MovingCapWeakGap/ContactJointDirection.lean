import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection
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
open ProfileHalfGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open ContinuousLinearMap
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.QuarticDepthInfima

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
  (signature actual zeroReadout dependence)

open private directionDet from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*A))^((5 : ℝ)⁻¹)
    let G0 := jointSeparation rho (0,k,k)
    let H (p : ℝ × ℝ) (sample : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,sample.1,sample.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∀ η > 0, ∃ R > 0, ∃ α > 0, ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
      ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
        let x := scaledDepth p.1 y.1
        let μ := (movingGradient rho (p,x)).2
        let depthErr (z : ℝ × ℝ) := (z.1-x.1)^2+(z.2-x.2)^2
        let directionErr (d : ℝ × ℝ) := (directionDet y.2 d / p.1)^2
        let model (z d : ℝ × ℝ) :=
          μ*(z.2-z.1)+5*A*(z.1-x.1)^2+D*(z.2-x.2)^2+G0*directionErr d
        let errorBound (z d : ℝ × ℝ) := η*(depthErr z+directionErr d)
        0 ≤ μ ∧ μ*(x.1-x.2) = 0 ∧
        (∀ z ∈ Metric.ball (k,k) R, z.1 ≤ z.2 →
          ∀ d, euclideanSquare d = 1 →
          (depths (p.1,z),d) ∈ cappedUnitDirections ∧
          |(H p (depths (p.1,z),d)-Q p)/p.1^2 - model z d| ≤ errorBound z d) ∧
        (∀ sample ∈ cappedUnitDirections, H p sample < Q p + α*p.1^2 →
          let z := scaledDepth p.1 sample.1
          z ∈ Metric.ball (k,k) R ∧
          |(H p sample-Q p)/p.1^2 - model z sample.2| ≤ errorBound z sample.2)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho, _, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let k := (3*leadingGap rho 1/(2*A))^((5 : ℝ)⁻¹)
  let G := jointSeparation rho (0,k,k)
  obtain ⟨hρ,hA,_,hD,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨_,_,hGap,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
  have hG : 0 < G := by simpa [G,movingCap] using hGap
  let m := min (5*A) (min D G)
  have hm : 0 < m := lt_min (by dsimp [A]; positivity) (lt_min hD hG)
  let η := m/2
  have hη : 0 < η := half_pos hm
  have hηm : η < m := half_lt_self hm
  have hηA : η < 5*A := hηm.trans_le (min_le_left _ _)
  have hηD : η < D := hηm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηG : η < G := hηm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨R,hR,_,_,hLoc⟩ := law hRoot η hη
  have hp : Tendsto (fun t : ℝ => (t,k)) (𝓝[>] 0) (𝓝 (0,k)) :=
    (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hAttain⟩ := (htPos.and (hp.eventually hLoc)).exists
  obtain ⟨y,hy,hyQ,_,_,hAll,_⟩ := hAttain ht
  let x := scaledDepth t y.1
  let b := (directionDet y.2 y.2 / t)^2
  have hQ : sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0:ℝ)) '' cappedUnitDirections) = 0 :=
    hyQ.symm
  have hPoint (u : ℝ) (hu : (u,u) ∈ Metric.ball (k,k) R) : x.1 = u := by
    obtain ⟨_,herr⟩ := hAll (u,u) hu le_rfl y.2 hy.2
    change |(0-sInf ((fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0:ℝ)) '' cappedUnitDirections))/t^2 -
      ((movingGradient rho ((t,k),x)).2*(u-u)+5*A*(u-x.1)^2+D*(u-x.2)^2+G*b)| ≤
      η*((u-x.1)^2+(u-x.2)^2+b) at herr
    rw [hQ,sub_self,zero_div,sub_self,mul_zero,zero_add] at herr
    have hb := (abs_le.mp herr).1
    have h₂ := mul_nonneg (sub_nonneg.mpr hηD.le) (sq_nonneg (u-x.2))
    have h₃ := mul_nonneg (sub_nonneg.mpr hηG.le) (show 0 ≤ b from sq_nonneg _)
    by_contra hn
    have h₁ := mul_pos (sub_pos.mpr hηA) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))
    nlinarith only [hb,h₁,h₂,h₃]
  have h0 : (k,k) ∈ Metric.ball ((k,k) : ℝ × ℝ) R := Metric.mem_ball_self hR
  have h1 : (k+R/2,k+R/2) ∈ Metric.ball ((k,k) : ℝ × ℝ) R := by
    rw [Metric.mem_ball,Prod.dist_eq,max_self,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hR)]
    exact half_lt_self hR
  have he := (hPoint k h0).symm.trans (hPoint (k+R/2) h1)
  linarith only [he,hR]

noncomputable def movingContactJointDirectionFamily :
    Registration arena (type_of% @moving_cap_joint_depth_direction_error) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_joint_depth_direction_error, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence


set_option linter.style.longLine false in
noncomputable def movingContactJointDirectionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_joint_depth_direction_error) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection.moving_cap_joint_depth_direction_error.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection.movingContactJointDirectionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨movingContactJointDirectionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactJointDirection
