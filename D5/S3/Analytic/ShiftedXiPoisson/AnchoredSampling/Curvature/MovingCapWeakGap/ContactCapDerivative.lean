/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapDerivative
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapDerivative
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Derivative of the attained directional Hessian value when the moving cap varies. -/

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactMultiplier
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve
import Mathlib.Analysis.Calculus.Deriv.Pow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The parameter derivative of the attained Hessian value near moving-cap contact. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapDerivative

open Filter Set Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.ContactMultiplier

private theorem tendsto_unique_minimizer
    {P X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {p₀ : P} {F : P × X → ℝ} {z : P → X}
    (hF : ∀ x ∈ K, ContinuousAt F (p₀,x))
    (hz₀ : z p₀ ∈ K)
    (hMin : ∀ᶠ p in 𝓝 p₀, z p ∈ K ∧ IsMinOn (fun x => F (p,x)) K (z p))
    (hUnique : ∀ x ∈ K, F (p₀,x) ≤ F (p₀,z p₀) → x = z p₀) :
    Tendsto z (𝓝 p₀) (𝓝 (z p₀)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let L := K \ Metric.ball (z p₀) ε
  have hL : IsCompact L := hK.diff Metric.isOpen_ball
  have hNear : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ L, F (p,z p₀) < F (p,x) := by
    refine hL.eventually_forall_of_forall_eventually ?_
    intro x hx
    have hxne : x ≠ z p₀ := fun he => hx.2 (he ▸ Metric.mem_ball_self hε)
    have hlt : F (p₀,z p₀) < F (p₀,x) := lt_of_not_ge fun h => hxne (hUnique x hx.1 h)
    have hFixed : ContinuousAt (fun q : P × X => F (q.1,z p₀)) (p₀,x) :=
      (hF (z p₀) hz₀).comp_of_eq (continuous_fst.continuousAt.prodMk continuousAt_const) rfl
    exact hFixed.eventually_lt (hF x hx.1) hlt
  filter_upwards [hMin,hNear] with p hp hclose
  change z p ∈ Metric.ball (z p₀) ε
  by_contra hnot
  exact (not_lt_of_ge (hp.2 hz₀)) (hclose (z p) ⟨hp.1,hnot⟩)

private theorem uniform_parameter_remainder
    {X : Type*} [PseudoMetricSpace X] {F G : ℝ × X → ℝ} {p₀ : ℝ} {x₀ : X}
    (hG : ContinuousAt G (p₀,x₀))
    (hDiff : ∀ᶠ v in 𝓝 (p₀,x₀), HasDerivAt (fun p => F (p,v.2)) (G v) v.1) :
    ∀ ε > 0, ∃ R > 0, ∀ p ∈ Metric.ball p₀ R, ∀ x ∈ Metric.ball x₀ R,
      ‖F (p,x)-F (p₀,x)-(p-p₀)*G (p₀,x₀)‖ ≤ ε*‖p-p₀‖ := by
  intro ε hε
  have hClose : ∀ᶠ v in 𝓝 (p₀,x₀), ‖G v-G (p₀,x₀)‖ < ε := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hG.eventually (Metric.ball_mem_nhds (G (p₀,x₀)) hε)
  obtain ⟨R,hR,hBox⟩ := Metric.eventually_nhds_iff_ball.mp (hDiff.and hClose)
  refine ⟨R,hR,?_⟩
  intro p hp x hx
  let a := G (p₀,x₀)
  let f (u : ℝ) := F (u,x)-(u-p₀)*a
  have hAt (u : ℝ) (hu : u ∈ Metric.ball p₀ R) :
      HasDerivAt f (G (u,x)-a) u ∧ ‖G (u,x)-a‖ ≤ ε := by
    have hProd : (u,x) ∈ Metric.ball (p₀,x₀) R := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hu) (Metric.mem_ball.mp hx)
    have hLin : HasDerivAt (fun w : ℝ => (w-p₀)*a) a u := by
      simpa using (((hasDerivAt_id u).sub_const p₀).mul_const a)
    have h := hBox (u,x) hProd
    exact ⟨h.1.sub hLin,h.2.le⟩
  have h := (convex_ball p₀ R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hAt u hu).1.hasDerivWithinAt)
    (fun u hu => (hAt u hu).2) (Metric.mem_ball_self hR) hp
  convert h using 2
  simp [f,a]
  ring

private theorem envelope_derivative_of_continuous_minimizer
    {X : Type*} [PseudoMetricSpace X] {F G : ℝ × X → ℝ} {p₀ : ℝ} {K : Set X} {z : ℝ → X}
    (hG : ContinuousAt G (p₀,z p₀))
    (hDiff : ∀ᶠ v in 𝓝 (p₀,z p₀), HasDerivAt (fun p => F (p,v.2)) (G v) v.1)
    (hz₀ : z p₀ ∈ K) (hMin₀ : IsMinOn (fun x => F (p₀,x)) K (z p₀))
    (hMin : ∀ᶠ p in 𝓝 p₀, z p ∈ K ∧ IsMinOn (fun x => F (p,x)) K (z p))
    (hz : Tendsto z (𝓝 p₀) (𝓝 (z p₀))) :
    HasDerivAt (fun p => F (p,z p)) (G (p₀,z p₀)) p₀ := by
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨R,hR,hErr⟩ := uniform_parameter_remainder hG hDiff ε hε
  filter_upwards [hMin,Metric.ball_mem_nhds p₀ hR,hz.eventually (Metric.ball_mem_nhds (z p₀) hR)]
    with p hp hClose hZclose
  have hLo := hErr p hClose (z p) hZclose
  have hHi := hErr p hClose (z p₀) (Metric.mem_ball_self hR)
  rw [Real.norm_eq_abs, abs_le] at hLo hHi
  have hOld : F (p₀,z p₀) ≤ F (p₀,z p) := hMin₀ hp.1
  have hNew : F (p,z p) ≤ F (p,z p₀) := hp.2 hz₀
  rw [Real.norm_eq_abs, abs_le, smul_eq_mul]
  exact ⟨by linarith only [hLo.1,hOld],by linarith only [hHi.2,hNew]⟩

set_option maxHeartbeats 1000000 in
private theorem compact_actual_minimum {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let F (p z : ℝ × ℝ) := movingJointProfile rho (p.1,p.2,z)
    ∃ R > 0,
      let K := Metric.closedBall ((k,k) : ℝ × ℝ) R ∩ {x : ℝ × ℝ | x.1 ≤ x.2}
      IsCompact K ∧
      (∀ᶠ p in 𝓝 (0,k), ∀ z ∈ K, ContDiffAt ℝ 2 (movingJointProfile rho) (p.1,p.2,z)) ∧
      ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          let x := scaledDepth p.1 y.1
          x ∈ K ∧ IsMinOn (F p) K x ∧
          Q p = diagonalCurvature (capAt rho p) (1-p.1*p.2)+p.1^2*F p x ∧
          ∀ z ∈ K, F p z ≤ F p x → z = x := by
  intro k H Q F
  obtain ⟨S,hS,hConv⟩ := moving_profile_local_convexity hRoot (k := k) rfl
  obtain ⟨T,hT,hRed⟩ := moving_reduced_minimizer hRoot (k := k) rfl
  obtain ⟨_,_,_,hOpt⟩ := moving_cap_contact_curve hRoot
  obtain ⟨hρ,_,_,_,hk,_,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  let L (v : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (v.1.1,v.1.2,v.2)
  have hProduct : ∀ᶠ v : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((0,k),(k,k)),
      ContDiffAt ℝ 2 (movingJointProfile rho) (L v) := by
    have hL : ContinuousAt L ((0,k),(k,k)) := by unfold L; fun_prop
    exact (hL.tendsto.eventually
      ((moving_joint_profile_smooth (w := k) (q := k) hρ hk.ne').1.eventually
        (by norm_num))).mono fun _ h => h.of_le (by norm_num)
  obtain ⟨J,hJ,hJointBox⟩ := Metric.eventually_nhds_iff_ball.mp hProduct
  let U := min S (min T J)
  let R := U/2
  have hU : 0 < U := lt_min hS (lt_min hT hJ)
  have hR : 0 < R := half_pos hU
  have hRU : R < U := half_lt_self hU
  have hUT : U ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have hUJ : U ≤ J := (min_le_right _ _).trans (min_le_right _ _)
  have hUS : U ≤ S := min_le_left _ _
  let K := Metric.closedBall ((k,k) : ℝ × ℝ) R ∩ {x : ℝ × ℝ | x.1 ≤ x.2}
  have hHalf : IsClosed {x : ℝ × ℝ | x.1 ≤ x.2} :=
    isClosed_le continuous_fst continuous_snd
  have hK : IsCompact K := (isCompact_closedBall ((k,k) : ℝ × ℝ) R).inter_right hHalf
  have hConvK : Convex ℝ K :=
    (convex_closedBall _ _).inter (by
      intro x hx y hy a b ha hb hab
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))
  have hKB : K ⊆ Metric.ball (k,k) U ∩ {x : ℝ × ℝ | x.1 ≤ x.2} := by
    intro x hx
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx.1).trans_lt hRU),hx.2⟩
  refine ⟨R,hR,hK,?_,?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0,k) hJ] with p hp
    intro z hz
    apply hJointBox (p,z)
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hp) (((Metric.mem_closedBall.mp hz.1).trans_lt hRU).trans_le hUJ)
  filter_upwards [Metric.ball_mem_nhds (0,k) hS, hRed U ⟨hU,hUT⟩,
    hRed R ⟨hR,hRU.le.trans hUT⟩, hOpt] with p hp hBig hSmall hAttain
  intro ht
  obtain ⟨depth,d,hy,hValue,_,_⟩ := hAttain ht
  let y := (depth,d)
  obtain ⟨_,hEq,hMin⟩ := hBig ht y hy hValue
  have hxSmall := (hSmall ht y hy hValue).1
  let x := scaledDepth p.1 y.1
  have hx : x ∈ K := ⟨Metric.ball_subset_closedBall hxSmall.1,hxSmall.2⟩
  have hMinK : IsMinOn (F p) K x := fun _ hz => hMin (hKB hz)
  have hStrict : StrictConvexOn ℝ K (F p) :=
    (hConv p hp).1.subset (fun _ hz => Metric.ball_subset_ball hUS (hKB hz).1) hConvK
  refine ⟨y,hy,hValue,hx,hMinK,hEq,?_⟩
  intro z hz hzx
  have hMinZ : IsMinOn (F p) K z := fun _ ha => hzx.trans (hMinK ha)
  exact hStrict.eq_of_isMinOn hMinZ hMinK hz hx

private theorem moving_cap_diagonal_derivative {ρ t W : ℝ} (hm : 1-t*W ≠ 0) :
    HasDerivAt (fun w => diagonalCurvature (capAt ρ (t,w)) (1-t*w))
      (5*t*diagonalCurvature ρ 1/(1-t*W)^6) W := by
  let m (w : ℝ) := 1-t*w
  let c := diagonalCurvature ρ 1
  have hM : HasDerivAt m (-t) W := by
    simpa [m] using ((hasDerivAt_id W).const_mul t).const_sub 1
  have hD : HasDerivAt (fun w => c/(m w)^5)
      (-(c * (5 : ℝ) * m W^4 * (-t))/(m W)^(5*2)) W := by
    convert (hasDerivAt_const W c).div (hM.pow 5) (pow_ne_zero _ hm) using 1
    simp only [Pi.pow_apply]
    ring
  have hBound : ∀ᶠ w in 𝓝 W, m w ≠ 0 :=
    hM.continuousAt.eventually_ne hm
  have hEq : (fun w => c/(m w)^5) =ᶠ[𝓝 W]
      (fun w => diagonalCurvature (capAt ρ (t,w)) (1-t*w)) := by
    filter_upwards [hBound] with w hw
    have hProd : capAt ρ (t,w) * (1-t*w) = ρ := by
      exact div_mul_cancel₀ ρ hw
    unfold diagonalCurvature
    rw [mul_assoc 7 (capAt ρ (t,w)) (1-t*w), hProd]
    change ((8-7*ρ*1+6*(ρ*1)^2)/(2*(1-ρ*1)*1^5)) / (1-t*w)^5 = _
    rw [div_div]
    norm_num
  refine (hD.congr_of_eventuallyEq hEq.symm).congr_deriv ?_
  change -(c * (5 : ℝ) * m W^4 * (-t))/(m W)^10 = 5*t*c/(m W)^6
  field_simp [show m W ≠ 0 from hm]

private theorem moving_profile_partial {rho t w : ℝ} {z : ℝ × ℝ}
    (hSmooth : ContDiffAt ℝ 2 (movingJointProfile rho) (t,w,z)) :
    let F (v : ℝ × (ℝ × ℝ)) := movingJointProfile rho (t,v.1,v.2)
    let G (v : ℝ × (ℝ × ℝ)) :=
      fderiv ℝ (movingJointProfile rho) (t,v.1,v.2) (0,1,0,0)
    ContinuousAt G (w,z) ∧
      (∀ᶠ v in 𝓝 (w,z), HasDerivAt (fun u => F (u,v.2)) (G v) v.1) := by
  intro F G
  let L (v : ℝ × (ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ := (t,v.1,v.2)
  have hL : ContinuousAt L (w,z) := by unfold L; fun_prop
  have hCont := (hSmooth.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hGcont : ContinuousAt G (w,z) :=
    (hCont.comp_of_eq hL rfl).clm_apply continuousAt_const
  refine ⟨hGcont,?_⟩
  have hNear : ∀ᶠ v in 𝓝 (w,z), ContDiffAt ℝ 1 (movingJointProfile rho) (L v) :=
    (hL.tendsto.eventually (hSmooth.eventually (by norm_num))).mono fun _ h =>
      h.of_le (by norm_num)
  filter_upwards [hNear] with v hv
  have hPath : HasDerivAt (fun u : ℝ => (t,u,v.2)) (0,1,0,0) v.1 :=
    (hasDerivAt_const v.1 t).prodMk ((hasDerivAt_id v.1).prodMk (hasDerivAt_const v.1 v.2))
  exact (hv.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt v.1 hPath

private theorem cap_offset_derivative {rho t c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun d => (1-rho/d)/t) (rho/(t*c^2)) c := by
  have hRatio := (hasDerivAt_const c rho).div (hasDerivAt_id c) hc
  convert (hRatio.const_sub 1).div_const t using 1
  · ext d
    simp only [Pi.div_apply,id_eq]
  · simp only [id_eq,zero_mul,mul_one,zero_sub,neg_div,neg_neg,div_div]
    rw [mul_comm]

set_option maxHeartbeats 1000000 in
/-- Vary the cap at a fixed positive scale while retaining the fixed depth domain. -/
theorem moving_cap_hessian_value_derivative :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H (t c : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) := readH (c,t^5,y.1,y.2)
    let Q (t c : ℝ) := sInf (H t c '' cappedUnitDirections)
    ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
      let c := capAt rho p
      ∃ y ∈ cappedUnitDirections, H p.1 c y = Q p.1 c ∧
        ∀ x ∈ cappedUnitDirections, H p.1 c x = Q p.1 c →
          let z := scaledDepth p.1 x.1
          let g := 5*p.1*diagonalCurvature rho 1/(1-p.1*p.2)^6 +
            p.1^2*fderiv ℝ (movingJointProfile rho) (p.1,p.2,z) (0,1,0,0)
          x.1 = y.1 ∧
            HasDerivAt (fun w => Q p.1 (capAt rho (p.1,w))) g p.2 ∧
            HasDerivAt (Q p.1) (g * (rho/(p.1*c^2))) c := by
  intro readH rho hRoot k H Q
  obtain ⟨hρ,_⟩ := radial_threshold_data hRoot
  obtain ⟨R,hR,hK,hSmooth,hAttain⟩ := compact_actual_minimum hRoot
  obtain ⟨_,_,_,hOpt⟩ := moving_cap_contact_curve hRoot
  let K := Metric.closedBall ((k,k) : ℝ × ℝ) R ∩ {x : ℝ × ℝ | x.1 ≤ x.2}
  obtain ⟨S,hS,hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hSmooth.and hAttain)
  filter_upwards [Metric.ball_mem_nhds (0,k) hS,capAt_admissible (k := k) hρ,hOpt]
    with p hp hCap hOptP
  intro ht c
  let P (w : ℝ) := (p.1,w)
  let W (d : ℝ) := (1-rho/d)/p.1
  have hc : c ≠ 0 := hCap.1.1.ne'
  have hDen := hCap.2.ne'
  have hWc : W c = p.2 := by
    change (1-rho/(rho/(1-p.1*p.2)))/p.1 = p.2
    field_simp [hρ.1.ne',ht.ne',hDen]
    <;> ring
  let F (v : ℝ × (ℝ × ℝ)) := movingJointProfile rho (p.1,v.1,v.2)
  let G (v : ℝ × (ℝ × ℝ)) := fderiv ℝ (movingJointProfile rho) (p.1,v.1,v.2) (0,1,0,0)
  let D₀ (w : ℝ) := diagonalCurvature (capAt rho (P w)) (1-p.1*w)
  have hP : ContinuousAt P p.2 := by unfold P; fun_prop
  have hPW : ∀ᶠ w in 𝓝 p.2, P w ∈ Metric.ball (0,k) S :=
    hP.tendsto.eventually (Metric.isOpen_ball.mem_nhds hp)
  let E (w : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
    y ∈ cappedUnitDirections ∧ H p.1 (capAt rho (P w)) y = Q p.1 (capAt rho (P w)) ∧
    let x := scaledDepth p.1 y.1
    x ∈ K ∧ IsMinOn (fun z => F (w,z)) K x ∧
      Q p.1 (capAt rho (P w)) = D₀ w+p.1^2*F (w,x) ∧
      ∀ z ∈ K, F (w,z) ≤ F (w,x) → z = x
  have hE (w : ℝ) (hw : P w ∈ Metric.ball (0,k) S) : ∃ y, E w y := (hBall _ hw).2 ht
  classical
  let y (w : ℝ) := if h : ∃ v, E w v then h.choose else ((0,0),(0,0))
  let z (w : ℝ) := scaledDepth p.1 (y w).1
  have hY (w : ℝ) (hw : P w ∈ Metric.ball (0,k) S) : E w (y w) := by
    dsimp [y]
    rw [dite_eq_left (hE w hw)]
    exact (hE w hw).choose_spec
  obtain ⟨hy,hQ,hz,hMin,hValue,hUnique⟩ := hY p.2 hp
  have hzMin : ∀ᶠ w in 𝓝 p.2, z w ∈ K ∧ IsMinOn (fun x => F (w,x)) K (z w) :=
    hPW.mono fun w hw => ⟨(hY w hw).2.2.1,(hY w hw).2.2.2.1⟩
  have hCont (x : ℝ × ℝ) (hx : x ∈ K) : ContinuousAt F (p.2,x) := by
    have hLift : ContinuousAt (fun v : ℝ × (ℝ × ℝ) => (p.1,v.1,v.2)) (p.2,x) := by fun_prop
    exact ((hBall p hp).1 x hx).continuousAt.comp_of_eq hLift rfl
  have hzCont : Tendsto z (𝓝 p.2) (𝓝 (z p.2)) :=
    tendsto_unique_minimizer hK hCont hz hzMin hUnique
  have hFD := moving_profile_partial ((hBall p hp).1 (z p.2) hz)
  have hProfile := envelope_derivative_of_continuous_minimizer hFD.1 hFD.2 hz hMin hzMin hzCont
  have hOffset := moving_cap_diagonal_derivative (ρ := rho) hDen
  have hCombined := hOffset.add (hProfile.const_mul (p.1^2))
  have hEq : (fun w => Q p.1 (capAt rho (P w))) =ᶠ[𝓝 p.2]
      (fun w => D₀ w+p.1^2*F (w,z w)) :=
    hPW.mono fun w hw => (hY w hw).2.2.2.2.1
  refine ⟨y p.2,hy,hQ,?_⟩
  intro x hx hQx
  obtain ⟨a,d,_,_,_,hShared⟩ := hOptP ht
  have hDepth : x.1 = (y p.2).1 :=
    (((hShared x hx).mp hQx).1).trans (((hShared (y p.2) hy).mp hQ).1).symm
  refine ⟨hDepth,?_⟩
  rw [hDepth]
  have hOffsetValue := hCombined.congr_of_eventuallyEq hEq
  refine ⟨hOffsetValue,?_⟩
  have hInverse : HasDerivAt W (rho/(p.1*c^2)) c := cap_offset_derivative hc
  have hComp := (show HasDerivAt (fun w => Q p.1 (capAt rho (P w))) _ (W c) by
    rw [hWc]
    exact hOffsetValue).comp c hInverse
  apply hComp.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hc] with d hd
  change Q p.1 d = Q p.1 (capAt rho (p.1,W d))
  congr 1
  unfold capAt W
  dsimp
  field_simp [ht.ne',hd,hρ.1.ne']
  <;> ring

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapDerivative
