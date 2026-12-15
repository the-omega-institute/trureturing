/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapCurvature
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactCapCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The one-sided second derivatives of the attained moving-cap Hessian differ at contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactMultiplier
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapDerivative


/-! The curvature jump at the moving-cap contact threshold. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature

noncomputable section
open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction MovingCapWeakGap.ContactCurve

set_option maxHeartbeats 1000000 in
private theorem active_branch {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let G (v : (ℝ × ℝ) × ℝ) :=
      let d := movingGradient rho (v.1,(v.2,v.2))
      d.1 + d.2
    ∃ a : ℝ × ℝ → ℝ, a (0,k) = k ∧ ContDiffAt ℝ 2 a (0,k) ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), G (p,a p) = 0) ∧
      ∀ᶠ v in 𝓝 (((0,k),k) : (ℝ × ℝ) × ℝ), G v = 0 ↔ a v.1 = v.2 := by
  intro G
  obtain ⟨hρ,hA,_,hD,hk,_,hDiag,_,s,hs₀,_,hs,_⟩ := moving_stationary_branch hRoot hkDef
  let p₀ : ℝ × ℝ := (0,k)
  let u : (ℝ × ℝ) × ℝ := (p₀,k)
  let v : (ℝ × ℝ) × (ℝ × ℝ) := (p₀,(k,k))
  let pull (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := (p.1,(p.2,p.2))
  have hSmooth := moving_gradient_smooth (w := k) (q := k) hρ hk.ne'
  have hLift : ContDiffAt ℝ 2 pull u := by unfold pull; fun_prop
  have hGrad : ContDiffAt ℝ 2 (movingGradient rho ∘ pull) u := hSmooth.comp u hLift
  have hG : ContDiffAt ℝ 2 G u := hGrad.fst.add hGrad.snd
  have hGzero : G u = 0 := by
    have he := hs.self_of_nhds
    rw [hs₀] at he
    change (movingGradient rho v).1 + (movingGradient rho v).2 = 0
    change movingGradient rho v = 0 at he
    simp [he]
  let incl := ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  let toDiag := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  let x (q : ℝ) : ℝ × ℝ := (q,q)
  have hx : HasFDerivAt x toDiag k := (hasFDerivAt_id k).prodMk (hasFDerivAt_id k)
  have hPath : HasFDerivAt (fun q => (p₀,x q))
      ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) ∘L toDiag) k := by
    convert (hasFDerivAt_const p₀ k).prodMk hx using 1
    ext <;> rfl
  have hVG := (hSmooth.differentiableAt (by norm_num)).hasFDerivAt.comp k hPath
  have hAlong := hVG.fst.add hVG.snd
  have hIncl : HasFDerivAt (fun q => (p₀,q)) incl k := by
    exact (hasFDerivAt_const p₀ k).prodMk (hasFDerivAt_id k)
  have hComp := (hG.differentiableAt (by norm_num)).hasFDerivAt.comp k hIncl
  have hEq := hComp.unique hAlong
  let m := 10*anchorScaleCoefficient rho 1 + 2*radialCoefficient rho rho 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hAux : fderiv ℝ (movingGradient rho) v ∘L
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ) ∘L toDiag) =
      diagonalMap (10*anchorScaleCoefficient rho 1) (2*radialCoefficient rho rho 1) ∘L toDiag := by
    rw [← ContinuousLinearMap.comp_assoc]
    change (fderiv ℝ (movingGradient rho) ((0,k),(k,k)) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) ∘L toDiag = _
    rw [hDiag]
  have hLin : fderiv ℝ G u ∘L incl = m • ContinuousLinearMap.id ℝ ℝ := by
    rw [hEq, hAux]
    ext
    simp [toDiag,diagonalMap,m]
  have hInv : (fderiv ℝ G u ∘L incl).IsInvertible := by
    rw [hLin]
    let e : ℝ ≃L[ℝ] ℝ := {
      toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ m hm.ne'
      continuous_toFun := by change Continuous (fun q : ℝ => m*q); fun_prop
      continuous_invFun := by change Continuous (fun q : ℝ => m⁻¹*q); fun_prop }
    exact ⟨e,rfl⟩
  let a := hG.implicitFunction (by norm_num) hInv
  have ha := hG.eventually_apply_implicitFunction (by norm_num) hInv
  have hU := hG.eventually_apply_eq_iff_implicitFunction (by norm_num) hInv
  refine ⟨a,hG.implicitFunction_apply_self (by norm_num) hInv,
    hG.contDiffAt_implicitFunction (by norm_num) hInv,?_,?_⟩
  · exact ha.mono fun p hp => hp.trans hGzero
  · exact hU.mono fun q hq => by rwa [hGzero] at hq

open MovingCapWeakGap.ContactDeficit MovingCapWeakGap.ContactProfile


set_option maxHeartbeats 1500000 in
private theorem contact_branch_values {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ (s : ℝ × ℝ → ℝ × ℝ) (a : ℝ × ℝ → ℝ) (W : ℝ → ℝ),
      s (0,k) = (k,k) ∧ ContDiffAt ℝ 2 s (0,k) ∧
      a (0,k) = k ∧ ContDiffAt ℝ 2 a (0,k) ∧ W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), movingGradient rho (p,s p) = 0) ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ),
        let g := movingGradient rho (p,a p,a p)
        g.1 + g.2 = 0) ∧
      (∀ᶠ w in 𝓝 k, s (0,w) = (k,w)) ∧
      (∀ᶠ t in 𝓝 0, s (t,W t) = (a (t,W t),a (t,W t))) ∧
      ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p →
            let Z := if p.2 ≤ W p.1 then (a p,a p) else s p
            (z.1.2 = 1 ↔ p.2 ≤ W p.1) ∧ scaledDepth p.1 z.1 = Z ∧
              Q p = diagonalCurvature (capAt rho p) (1-p.1*p.2) +
                p.1^2 * movingJointProfile rho (p.1,p.2,Z) := by
  intro H Q
  obtain ⟨hρ,hA,_,_,hk,hScale,_,_,s,hs₀,hs,hStat,hUnique,hZero⟩ := moving_stationary_branch hRoot hkDef
  obtain ⟨W,hW₀,hW,hContact,hOpt⟩ :=
    moving_contact_curve hRoot hk hA hScale hkDef hs₀ hs hStat hUnique hZero
  obtain ⟨a,ha₀,ha,hAct,hActUnique⟩ := active_branch hRoot hkDef
  refine ⟨s,a,W,hs₀,hs,ha₀,ha,hW₀,hW,hStat,hAct,hZero,?_,?_⟩
  · let delay (t : ℝ) := (t,W t)
    have hDelay : Tendsto delay (𝓝 0) (𝓝 ((0,k) : ℝ × ℝ)) := by
      have hC : ContinuousAt delay 0 := continuousAt_id.prodMk hW.continuousAt
      simpa [delay,hW₀] using hC.tendsto
    have hPair : Tendsto (fun t => (delay t, (s (delay t)).1)) (𝓝 0)
        (𝓝 (((0,k),k) : (ℝ × ℝ) × ℝ)) := by
      have hLeft := hs.continuousAt.tendsto
      rw [hs₀] at hLeft
      exact hDelay.prodMk_nhds (continuous_fst.continuousAt.tendsto.comp (hLeft.comp hDelay))
    filter_upwards [hContact,hDelay.eventually hStat,hPair.eventually hActUnique] with t hEq hSt hAc
    have hExact : (s (delay t)) = ((s (delay t)).1,(s (delay t)).1) := Prod.ext rfl hEq
    have hZ : (movingGradient rho (delay t, (s (delay t)).1, (s (delay t)).1)).1 +
        (movingGradient rho (delay t, (s (delay t)).1, (s (delay t)).1)).2 = 0 := by
      change movingGradient rho (delay t, s (delay t)) = 0 at hSt
      have he := congrArg (fun z => movingGradient rho (delay t,z)) hExact
      rw [← he, hSt]
      simp
    have hA := hAc.mp hZ
    simpa only [← hA] using hExact
  obtain ⟨T,hT,hReduce⟩ := moving_reduced_minimizer hRoot hkDef
  obtain ⟨R,hR,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hActUnique
  obtain ⟨_,_,_,_,_,_,hMultiplier⟩ :=
    MovingCapWeakGap.ContactMultiplier.moving_cap_contact_multiplier hRoot
  rw [← hkDef] at hMultiplier
  let S := min T R
  have hS : S ∈ Ioc 0 T := ⟨lt_min hT hR, min_le_left _ _⟩
  have hInterior := interior_optimizer_depth hRoot hkDef hUnique
  filter_upwards [hOpt,hReduce S hS,Metric.ball_mem_nhds ((0,k) : ℝ × ℝ) hR,
    hMultiplier 1 zero_lt_one,hInterior] with p hOptP hRedP hp hMult hFree
  intro ht
  obtain ⟨x,d,hy,hVal,hActive,hShared⟩ := hOptP ht
  refine ⟨(x,d),hy,hVal,?_⟩
  intro y hy' hY
  let Z := scaledDepth p.1 y.1
  obtain ⟨hz,hValue,_⟩ := hRedP ht y hy' hY
  have hCap : y.1.2 = 1 ↔ p.2 ≤ W p.1 := by
    have hDepth := ((hShared y hy').mp hY).1
    rw [hDepth]
    exact hActive
  by_cases hw : p.2 ≤ W p.1
  · have hYcap := hCap.mpr hw
    have hDiag : Z.1 = Z.2 := by
      change (y.1.2-y.1.1)/2/p.1 = (1-(y.1.1+y.1.2)/2)/p.1
      rw [hYcap]
      congr 1
      ring
    have hZ : Z = (Z.1,Z.1) := Prod.ext rfl hDiag.symm
    have hFirst := (hMult ht y hy' hY).2.2.1
    change (movingGradient rho (p,Z)).1 = -(movingGradient rho (p,Z)).2 at hFirst
    have hStation : (movingGradient rho (p,Z.1,Z.1)).1 +
        (movingGradient rho (p,Z.1,Z.1)).2 = 0 := by
      have hSum : (movingGradient rho (p,Z)).1 + (movingGradient rho (p,Z)).2 = 0 :=
        by rw [hFirst, neg_add_cancel]
      have hEq := congrArg (fun v => movingGradient rho (p,v)) hZ
      rw [← hEq]
      exact hSum
    have hArg : (p,Z.1) ∈ Metric.ball (((0,k),k) : (ℝ × ℝ) × ℝ) R := by
      rw [Metric.mem_ball,Prod.dist_eq]
      have hFirst := (Metric.mem_ball.mp hz.1)
      rw [Prod.dist_eq] at hFirst
      exact max_lt (Metric.mem_ball.mp hp) ((max_lt_iff.mp hFirst).1.trans_le (min_le_right _ _))
    have hAe : a p = Z.1 := (hBall _ hArg).mp hStation
    simp only [ite_eq_left hw]
    have hDepth : Z = (a p,a p) := by simpa [hAe] using hZ
    exact ⟨hCap,hDepth,hDepth ▸ hValue⟩
  · have hLt : y.1.2 < 1 := lt_of_le_of_ne hy'.1.2.2 (fun h => hw (hCap.mp h))
    have hD := hFree ht y hy' hY hLt
    have hDepth : Z = s p := by
      unfold Z
      rw [hD]
      apply Prod.ext <;> dsimp [scaledDepth,depths] <;> field_simp [ht.ne'] <;> ring
    simp only [ite_eq_right hw]
    exact ⟨hCap,hDepth,hDepth ▸ hValue⟩
private def depthInclusion : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
  (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))

private theorem depth_slice_deriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ × ℝ × ℝ × ℝ → Y} {p z : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (p.1,p.2,z)) (e : ℝ × ℝ) :
    fderiv ℝ (fun x => F (p.1,p.2,x)) z e =
      fderiv ℝ F (p.1,p.2,z) (0,0,e) := by
  let j (x : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (p.1,p.2,x)
  have hj : HasFDerivAt j depthInclusion z := by
    exact (hasFDerivAt_const (𝕜 := ℝ) p.1 z).prodMk ((hasFDerivAt_const (𝕜 := ℝ) p.2 z).prodMk (hasFDerivAt_id z))
  have hFj : HasFDerivAt F (fderiv ℝ F (p.1,p.2,z)) (j z) := hF.hasFDerivAt
  change fderiv ℝ (F ∘ j) z e = _
  rw [(hFj.comp z hj).fderiv]
  simp [depthInclusion]

private theorem gradient_representation {ρ : ℝ} {p z : ℝ × ℝ}
    (hF : DifferentiableAt ℝ (movingJointProfile ρ) (p.1,p.2,z)) :
    movingGradient ρ (p,z) =
      (fderiv ℝ (movingJointProfile ρ) (p.1,p.2,z) (0,0,1,0),
       fderiv ℝ (movingJointProfile ρ) (p.1,p.2,z) (0,0,0,1)) := by
  exact Prod.ext (depth_slice_deriv hF (1,0)) (depth_slice_deriv hF (0,1))

set_option maxHeartbeats 1000000 in
private theorem hessian_at_radial_limit {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let B := fderiv ℝ (fderiv ℝ (movingJointProfile rho)) (0,k,k,k)
    B (0,0,1,0) (0,0,1,0) = 10*anchorScaleCoefficient rho 1 ∧
      B (0,0,1,0) (0,0,0,1) = 0 ∧
      B (0,0,0,1) (0,0,0,1) = 2*radialCoefficient rho rho 1 := by
  intro B
  obtain ⟨hρ,_,_,_,hk,_,hDiag,_⟩ := moving_stationary_branch hRoot hkDef
  let p₀ : ℝ × ℝ := (0,k)
  let z₀ : ℝ × ℝ := (k,k)
  let F := movingJointProfile rho
  let pLift (z : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (0,k,z)
  let xLift (z : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := (p₀,z)
  have hF := (moving_joint_profile_smooth (w := k) (q := k) hρ hk.ne').1
  have hNear : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ F (pLift z) := by
    have hLift : ContinuousAt pLift z₀ := by unfold pLift; fun_prop
    exact (hLift.tendsto.eventually (hF.eventually (by norm_num))).mono
      (fun _ h => h.differentiableAt (by norm_num))
  have hRep : (fun z => movingGradient rho (p₀,z)) =ᶠ[𝓝 z₀]
      (fun z => (fderiv ℝ F (pLift z) (0,0,1,0), fderiv ℝ F (pLift z) (0,0,0,1))) :=
    hNear.mono fun _ h => gradient_representation h
  have hx : HasFDerivAt xLift (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) z₀ := by
    exact (hasFDerivAt_const p₀ z₀).prodMk (hasFDerivAt_id z₀)
  have hGrad := moving_gradient_smooth (w := k) (q := k) hρ hk.ne'
  have hG' := (hGrad.differentiableAt (by norm_num)).hasFDerivAt.comp z₀ hx
  rw [hDiag] at hG'
  have hG'' := hG'.congr_of_eventuallyEq hRep.symm
  have hPL : HasFDerivAt pLift depthInclusion z₀ := by
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z₀).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) k z₀).prodMk (hasFDerivAt_id z₀))
  have hB : HasFDerivAt (fderiv ℝ F) B (pLift z₀) :=
    ((hF.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hEval (e : ℝ × ℝ × ℝ × ℝ) :
      HasFDerivAt (fun z => fderiv ℝ F (pLift z) e)
        (((B ∘L depthInclusion).flip e)) z₀ := by
    simpa using (hB.comp z₀ hPL).clm_apply (hasFDerivAt_const e z₀)
  have he := hG''.unique ((hEval (0,0,1,0)).prodMk (hEval (0,0,0,1)))
  have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L (1,0)) he
  have h2 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L (0,1)) he
  have h1' : (10*anchorScaleCoefficient rho 1,0) =
      (B (0,0,1,0) (0,0,1,0),B (0,0,1,0) (0,0,0,1)) := by
    simpa [diagonalMap,depthInclusion] using h1
  have h2' : (0,2*radialCoefficient rho rho 1) =
      (B (0,0,0,1) (0,0,1,0),B (0,0,0,1) (0,0,0,1)) := by
    simpa [diagonalMap,depthInclusion] using h2
  exact ⟨(congrArg Prod.fst h1').symm,(congrArg Prod.snd h1').symm,(congrArg Prod.snd h2').symm⟩

private theorem jump_algebra {a b c g₁ g₂ r q d : ℝ} (hD : a+2*b+c ≠ 0)
    (hFree₁ : g₁ + a*r + b*q = 0) (hFree₂ : g₂ + b*r + c*q = 0)
    (hActive : g₁ + g₂ + (a+2*b+c)*d = 0) :
    g₁*(d-r) + g₂*(d-q) = ((a*c-b^2)/(a+2*b+c))*(r-q)^2 := by
  have hd : d = ((a+b)*r+(b+c)*q)/(a+2*b+c) := by
    apply (eq_div_iff hD).mpr
    linear_combination hActive - hFree₁ - hFree₂
  have hg₁ : g₁ = -(a*r+b*q) := by linarith
  have hg₂ : g₂ = -(b*r+c*q) := by linarith
  rw [hd,hg₁,hg₂]
  have hD1 : a+b*2+c ≠ 0 := by simpa [mul_comm b 2] using hD
  field_simp [hD,hD1]
  ring

open Set Filter Topology

set_option maxHeartbeats 1000000 in
private theorem switch_second_derivative {F : ℝ × ℝ × ℝ × ℝ → ℝ} {t w r₀ : ℝ} {s : ℝ → ℝ × ℝ} {a : ℝ → ℝ}
    {r q d : ℝ}
    (hs₀ : s w = (r₀,r₀)) (ha₀ : a w = r₀)
    (hF : ContDiffAt ℝ 2 F (t,w,r₀,r₀))
    (hs : HasDerivAt s (r,q) w) (ha : HasDerivAt a d w)
    (hStat₁ : ∀ᶠ u in 𝓝 w, fderiv ℝ F (t,u,s u) (0,0,1,0) = 0)
    (hStat₂ : ∀ᶠ u in 𝓝 w, fderiv ℝ F (t,u,s u) (0,0,0,1) = 0)
    (hActive : ∀ᶠ u in 𝓝 w, fderiv ℝ F (t,u,a u,a u) (0,0,1,1) = 0) :
    let B := fderiv ℝ (fderiv ℝ F) (t,w,r₀,r₀)
    let m₁₁ := B (0,0,1,0) (0,0,1,0)
    let m₁₂ := B (0,0,1,0) (0,0,0,1)
    let m₂₂ := B (0,0,0,1) (0,0,0,1)
    m₁₁+2*m₁₂+m₂₂ ≠ 0 →
    ∃ L R : ℝ,
      HasDerivAt (fun u => fderiv ℝ F (t,u,a u,a u) (0,1,0,0)) L w ∧
      HasDerivAt (fun u => fderiv ℝ F (t,u,s u) (0,1,0,0)) R w ∧
      L-R = ((m₁₁*m₂₂-m₁₂^2)/(m₁₁+2*m₁₂+m₂₂))*(r-q)^2 := by
  intro B m₁₁ m₁₂ m₂₂ hDen
  let i : ℝ × ℝ × ℝ × ℝ := (0,1,0,0)
  let j : ℝ × ℝ × ℝ × ℝ := (0,0,1,0)
  let k : ℝ × ℝ × ℝ × ℝ := (0,0,0,1)
  let J := B i j
  let K := B i k
  have hF' : HasFDerivAt (fderiv ℝ F) B (t,w,r₀,r₀) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hSymm := hF.isSymmSndFDerivAt (by norm_num [minSmoothness])
  have hFreePath : HasDerivAt (fun u => (t,u,s u)) (0,1,r,q) w := (hasDerivAt_const w t).prodMk ((hasDerivAt_id w).prodMk hs)
  have hActivePath : HasDerivAt (fun u => (t,u,a u,a u)) (0,1,d,d) w :=
    (hasDerivAt_const w t).prodMk ((hasDerivAt_id w).prodMk (ha.prodMk ha))
  have hF₀ : HasFDerivAt (fderiv ℝ F) B (t,w,s w) := by simpa only [hs₀] using hF'
  have hA₀ : HasFDerivAt (fderiv ℝ F) B (t,w,a w,a w) := by simpa only [ha₀] using hF'
  have hFp := hF₀.comp_hasDerivAt w hFreePath
  have hAp := hA₀.comp_hasDerivAt w hActivePath
  have hFreeEval (e : ℝ × ℝ × ℝ × ℝ) :
      HasDerivAt (fun u => fderiv ℝ F (t,u,s u) e) (B (0,1,r,q) e) w := by
    simpa using hFp.clm_apply (hasDerivAt_const w e)
  have hActiveEval (e : ℝ × ℝ × ℝ × ℝ) :
      HasDerivAt (fun u => fderiv ℝ F (t,u,a u,a u) e) (B (0,1,d,d) e) w := by
    simpa using hAp.clm_apply (hasDerivAt_const w e)
  have hFirst : B (0,1,r,q) j = 0 :=
    (hFreeEval j).unique ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hStat₁)
  have hSecond : B (0,1,r,q) k = 0 :=
    (hFreeEval k).unique ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hStat₂)
  have hTangent : B (0,1,d,d) (0,0,1,1) = 0 :=
    (hActiveEval (0,0,1,1)).unique ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hActive)
  have hRs (x y : ℝ) : ((0,1,x,y) : ℝ × ℝ × ℝ × ℝ) = i + x • j + y • k := by
    ext <;> simp [i,j,k]
  have hJs : ((0,0,1,1) : ℝ × ℝ × ℝ × ℝ) = j+k := by
    ext <;> simp [j,k]
  have hCross : B k j = m₁₂ := hSymm.eq k j
  have hRj : J+m₁₁*r+m₁₂*q = 0 := by
    rw [hRs r q, map_add, map_add, map_smul, map_smul] at hFirst
    simpa [J,m₁₁,m₁₂,j,k,hCross,mul_comm] using hFirst
  have hRk : K+m₁₂*r+m₂₂*q = 0 := by
    rw [hRs r q, map_add, map_add, map_smul, map_smul] at hSecond
    simpa [K,m₁₂,m₂₂,j,k,mul_comm] using hSecond
  have hT : J+K+(m₁₁+2*m₁₂+m₂₂)*d = 0 := by
    rw [hRs d d, hJs] at hTangent
    simp only [add_apply, smul_apply,
      smul_eq_mul, map_add, map_smul, hCross] at hTangent
    unfold J K m₁₁ m₁₂ m₂₂
    change B i j + B i k + (B j j + 2*B j k + B k k)*d = 0
    linarith only [hTangent]
  refine ⟨B (0,1,d,d) i,B (0,1,r,q) i,hActiveEval i,hFreeEval i,?_⟩
  calc
    _ = J*(d-r)+K*(d-q) := by
      rw [hRs d d, hRs r q]
      simp only [map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul]
      rw [hSymm.eq j i, hSymm.eq k i]
      unfold J K
      ring
    _ = _ := jump_algebra hDen hRj hRk hT

open Set Filter Topology

private theorem second_derivatives_of_envelope {V B PLeft PRight : ℝ → ℝ} {w scale b pLeft pRight : ℝ}
    (hB : HasDerivAt B b w) (hL : HasDerivAt PLeft pLeft w) (hR : HasDerivAt PRight pRight w)
    (hVLeft : ∀ᶠ u in 𝓝[Iic w] w, HasDerivAt V (B u+scale*PLeft u) u)
    (hVRight : ∀ᶠ u in 𝓝[Ici w] w, HasDerivAt V (B u+scale*PRight u) u) :
    HasDerivWithinAt (deriv V) (b+scale*pLeft) (Iic w) w ∧
    HasDerivWithinAt (deriv V) (b+scale*pRight) (Ici w) w := by
  exact ⟨(hB.add (hL.const_mul scale)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (hVLeft.mono fun _ h => h.deriv) (Set.mem_Iic.mpr (le_refl w)),
    (hB.add (hR.const_mul scale)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (hVRight.mono fun _ h => h.deriv) (Set.mem_Ici.mpr (le_refl w))⟩

private theorem not_differentiable_of_jump {V : ℝ → ℝ} {w l r : ℝ}
    (hl : HasDerivWithinAt (deriv V) l (Iic w) w)
    (hr : HasDerivWithinAt (deriv V) r (Ici w) w)
    (hne : l ≠ r) :
    ¬ DifferentiableAt ℝ (deriv V) w := by
  intro h
  have hdl := h.hasDerivAt.hasDerivWithinAt (s := Iic w)
  have hdr := h.hasDerivAt.hasDerivWithinAt (s := Ici w)
  have e₁ := (hl.derivWithin (uniqueDiffWithinAt_Iic w)).symm.trans
    (hdl.derivWithin (uniqueDiffWithinAt_Iic w))
  have e₂ := (hr.derivWithin (uniqueDiffWithinAt_Ici w)).symm.trans
    (hdr.derivWithin (uniqueDiffWithinAt_Ici w))
  exact hne (e₁.trans e₂.symm)

open MovingCapWeakGap.ContactCapDerivative

set_option maxHeartbeats 2000000 in
private theorem actual_curvature_sides {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (t w : ℝ) := sInf (H (t,w) '' cappedUnitDirections)
    let F := movingJointProfile rho
    ∃ (W : ℝ → ℝ) (s : ℝ × ℝ → ℝ × ℝ),
      W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ s (0,k) = (k,k) ∧ ContDiffAt ℝ 2 s (0,k) ∧
      (∀ᶠ w in 𝓝 k, s (0,w) = (k,w)) ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), movingGradient rho (p,s p) = 0) ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p.1 p.2 ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p.1 p.2 →
            (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        let w := W t
        let B := fderiv ℝ (fderiv ℝ F) (t,w,s (t,w))
        let v := fderiv ℝ s (t,w) (0,1)
        let a := B (0,0,1,0) (0,0,1,0)
        let b := B (0,0,1,0) (0,0,0,1)
        let c := B (0,0,0,1) (0,0,0,1)
        ∃ L R : ℝ,
          HasDerivWithinAt (deriv (Q t)) L (Iic w) w ∧
          HasDerivWithinAt (deriv (Q t)) R (Ici w) w ∧
          L-R = t^2*((a*c-b^2)/(a+2*b+c))*(v.1-v.2)^2 := by
  intro H Q F
  obtain ⟨hρ,hA,_,hD,hk,_⟩ := moving_stationary_branch hRoot hkDef
  obtain ⟨s,g,W,hs₀,hs,hg₀,hg,hW₀,hW,hStat,hAct,hZero,hCommon,hOpt⟩ :=
    contact_branch_values hRoot hkDef
  have hDerivQ := moving_cap_hessian_value_derivative hRoot
  rw [← hkDef] at hDerivQ
  let P (t : ℝ) : ℝ × ℝ := (t,W t)
  have hP : Tendsto P (𝓝 0) (𝓝 (0,k)) := by
    have h := continuousAt_id.prodMk hW.continuousAt
    simpa [P,hW₀] using h.tendsto
  have hPS : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 (0,k)) := hP.mono_left nhdsWithin_le_nhds
  let U (p : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (p.1,p.2,s p)
  have hUC : ContinuousAt U (0,k) := by
    unfold U
    exact continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.prodMk hs.continuousAt)
  have hU : Tendsto U (𝓝 (0,k)) (𝓝 (0,k,k,k)) := by
    simpa only [U,hs₀] using hUC.tendsto
  have hF : ContDiffAt ℝ 3 F (0,k,k,k) := (moving_joint_profile_smooth hρ hk.ne').1
  have hNearF : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), ContDiffAt ℝ 2 F (U p) :=
    hU.eventually ((hF.eventually (by norm_num)).mono (fun _ h => h.of_le (by norm_num)))
  let UAct (p : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (p.1,p.2,g p,g p)
  have hUAct : Tendsto UAct (𝓝 (0,k)) (𝓝 (0,k,k,k)) := by
    have hC : ContinuousAt UAct (0,k) := by
      unfold UAct
      exact continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.prodMk
        (hg.continuousAt.prodMk hg.continuousAt))
    simpa only [UAct,hg₀] using hC.tendsto
  have hStat' : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ),
      fderiv ℝ F (U p) (0,0,1,0) = 0 ∧ fderiv ℝ F (U p) (0,0,0,1) = 0 := by
    filter_upwards [hNearF,hStat] with p hp h
    have he := gradient_representation (hp.differentiableAt (by norm_num))
    change movingGradient rho (p,s p) = _ at he
    rw [h] at he
    exact ⟨(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
  have hAct' : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), fderiv ℝ F (UAct p) (0,0,1,1) = 0 := by
    filter_upwards [hAct,hUAct.eventually (hF.eventually (by norm_num))] with p hh h
    have he := gradient_representation (h.differentiableAt (by norm_num))
    change movingGradient rho (p,g p,g p) = _ at he
    have hSplit : ((0,0,1,1) : ℝ × ℝ × ℝ × ℝ) = (0,0,1,0)+(0,0,0,1) := by
      ext <;> norm_num
    rw [hSplit, map_add]
    exact (congrArg (fun u : ℝ × ℝ => u.1+u.2) he).symm.trans hh
  let E (p : ℝ × ℝ) := fderiv ℝ (fderiv ℝ F) (U p)
  have hEC : ContinuousAt E (0,k) := by
    have hDC := ((hF.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).continuousAt
    exact hDC.comp_of_eq hUC (by simp [U,hs₀])
  let D (p : ℝ × ℝ) :=
    E p (0,0,1,0) (0,0,1,0) + 2*E p (0,0,1,0) (0,0,0,1) + E p (0,0,0,1) (0,0,0,1)
  have hDC : ContinuousAt D (0,k) := by
    have hEval (u v : ℝ × ℝ × ℝ × ℝ) : ContinuousAt (fun p => E p u v) (0,k) :=
      (hEC.clm_apply continuousAt_const).clm_apply continuousAt_const
    exact ((hEval _ _).add (continuousAt_const.mul (hEval _ _))).add (hEval _ _)
  obtain ⟨hB11,hB12,hB22⟩ := hessian_at_radial_limit hRoot hkDef
  have hDen0 : D (0,k) ≠ 0 := by
    have h₀ : U (0,k) = (0,k,k,k) := by simp [U,hs₀]
    unfold D E
    rw [h₀,hB11,hB12,hB22]
    positivity
  have hDen := hDC.eventually_ne hDen0
  let conditions (p : ℝ × ℝ) :=
    (0 < p.1 → ∃ y ∈ cappedUnitDirections, H p y = Q p.1 p.2 ∧
      ∀ z ∈ cappedUnitDirections, H p z = Q p.1 p.2 →
        scaledDepth p.1 z.1 = (if p.2 ≤ W p.1 then (g p,g p) else s p)) ∧
    (0 < p.1 → ∀ y ∈ cappedUnitDirections, H p y = Q p.1 p.2 →
      HasDerivAt (Q p.1) (5*p.1*diagonalCurvature rho 1/(1-p.1*p.2)^6 +
        p.1^2*fderiv ℝ F (p.1,p.2,scaledDepth p.1 y.1) (0,1,0,0)) p.2) ∧
    (fderiv ℝ F (U p) (0,0,1,0) = 0 ∧ fderiv ℝ F (U p) (0,0,0,1) = 0) ∧
    fderiv ℝ F (UAct p) (0,0,1,1) = 0
  have hCond : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), conditions p := by
    filter_upwards [hOpt,hDerivQ,hStat',hAct'] with p h₁ h₂ h₃ h₄
    refine ⟨?_,?_,h₃,h₄⟩
    · intro ht
      obtain ⟨y,hy,hValue,hAll⟩ := h₁ ht
      exact ⟨y,hy,hValue,fun z hz hValueZ => (hAll z hz hValueZ).2.1⟩
    · intro ht y hy hValue
      obtain ⟨z,_,_,hEvery⟩ := h₂ ht
      exact (hEvery y hy hValue).2.1
  obtain ⟨S,hS,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hCond
  refine ⟨W,s,hW₀,hW,hs₀,hs,hZero,hStat,?_,?_⟩
  · filter_upwards [hOpt] with p h
    intro ht
    obtain ⟨y,hy,hV,hAll⟩ := h ht
    exact ⟨y,hy,hV,fun z hz hw => (hAll z hz hw).1⟩
  filter_upwards [hPS.eventually (Metric.ball_mem_nhds (0,k) hS), hPS.eventually hNearF,
    hPS.eventually (hs.eventually (by norm_num)), hPS.eventually (hg.eventually (by norm_num)),
    hPS.eventually hDen, hPS.eventually (capAt_admissible hρ), self_mem_nhdsWithin,
    nhdsWithin_le_nhds hCommon] with t hp hFt hst hgt hDenT hCap ht hShared
  dsimp only
  let w := W t
  let v := fderiv ℝ s (t,w) (0,1)
  let b₀ (u : ℝ) := 5*t*diagonalCurvature rho 1/(1-t*u)^6
  have hb₀ : DifferentiableAt ℝ b₀ w := by
    have hNon : (1-t*w)^6 ≠ 0 := pow_ne_zero _ hCap.2.ne'
    unfold b₀
    fun_prop (disch := exact hNon)
  let p (u : ℝ) := (t,u)
  have hp' : HasDerivAt p (0,1) w := (hasDerivAt_const w t).prodMk (hasDerivAt_id w)
  have hSlice : ∀ᶠ u in 𝓝 w, conditions (p u) :=
    (hp'.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hp)).mono fun _ hu => hBall _ hu
  have hDs : HasDerivAt (fun u => s (t,u)) (v.1,v.2) w :=
    (hst.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt w hp'
  have hDg := (hgt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt w hp'
  have hF' : ContDiffAt ℝ 2 F (t,w,g (t,w),g (t,w)) := by
    rw [← hShared]
    exact hFt
  obtain ⟨l,r,hL,hR,hJump⟩ := switch_second_derivative hShared rfl hF' hDs hDg
    (hSlice.mono fun _ h => h.2.2.1.1) (hSlice.mono fun _ h => h.2.2.1.2)
    (hSlice.mono fun _ h => h.2.2.2) (by
      simpa [D,E,U,P,w,hShared,Function.comp_def] using hDenT)
  have hl : ∀ᶠ u in 𝓝[Iic w] w, HasDerivAt (Q t)
      (b₀ u + t^2*fderiv ℝ F (t,u,g (t,u),g (t,u)) (0,1,0,0)) u := by
    filter_upwards [nhdsWithin_le_nhds hSlice, self_mem_nhdsWithin] with u hu huW
    obtain ⟨y,hy,hVal,hDep⟩ := hu.1 ht
    have he := hDep y hy hVal
    have huW' : u ≤ W t := huW
    have hEq : scaledDepth t y.1 = (g (t,u),g (t,u)) := by
      simpa only [p,ite_eq_left huW'] using he
    simpa only [p,hEq] using hu.2.1 ht y hy hVal
  have hr : ∀ᶠ u in 𝓝[Ici w] w, HasDerivAt (Q t)
      (b₀ u + t^2*fderiv ℝ F (t,u,s (t,u)) (0,1,0,0)) u := by
    filter_upwards [nhdsWithin_le_nhds hSlice, self_mem_nhdsWithin] with u hu huW
    obtain ⟨y,hy,hVal,hDep⟩ := hu.1 ht
    have he := hDep y hy hVal
    have huW' : W t ≤ u := huW
    have hEq : scaledDepth t y.1 = s (t,u) := by
      rcases eq_or_lt_of_le huW' with eq | lt
      · subst u
        simpa only [p,ite_eq_left (le_refl (W t)),← hShared] using he
      · simpa only [p,ite_eq_right (not_le.mpr lt)] using he
    simpa only [p,hEq] using hu.2.1 ht y hy hVal
  obtain ⟨hVL,hVR⟩ := second_derivatives_of_envelope hb₀.hasDerivAt hL hR hl hr
  refine ⟨_,_,hVL,hVR,?_⟩
  rw [hShared]
  simp only [Function.comp_def] at hJump
  calc
    _ = t^2*(l-r) := by ring
    _ = _ := by rw [hJump]; ring

set_option maxHeartbeats 1000000 in
private theorem normalized_jump_limit {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    {s : ℝ × ℝ → ℝ × ℝ} (hs₀ : s (0,k) = (k,k)) (hs : ContDiffAt ℝ 2 s (0,k))
    (hZero : ∀ᶠ w in 𝓝 k, s (0,w) = (k,w))
    {W : ℝ → ℝ} (hW₀ : W 0 = k) (hW : ContinuousAt W 0) :
    let F := movingJointProfile rho
    let J (t : ℝ) :=
      let p := (t,W t)
      let B := fderiv ℝ (fderiv ℝ F) (t,W t,s p)
      let v := fderiv ℝ s p (0,1)
      let a := B (0,0,1,0) (0,0,1,0)
      let b := B (0,0,1,0) (0,0,0,1)
      let c := B (0,0,0,1) (0,0,0,1)
      (a*c-b^2)/(a+2*b+c)*(v.1-v.2)^2
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    Tendsto J (𝓝 0) (𝓝 (10*A*D/(5*A+D))) := by
  intro F J A D
  obtain ⟨hρ,hA,_,hD,hk,_⟩ := moving_stationary_branch hRoot hkDef
  let P (t : ℝ) : ℝ × ℝ := (t,W t)
  have hP : Tendsto P (𝓝 0) (𝓝 (0,k)) := by
    have h := continuousAt_id.prodMk hW
    simpa [P,hW₀] using h.tendsto
  let U (p : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (p.1,p.2,s p)
  have hUC : ContinuousAt U (0,k) := by
    unfold U
    exact continuous_fst.continuousAt.prodMk (continuous_snd.continuousAt.prodMk hs.continuousAt)
  have hU : Tendsto U (𝓝 (0,k)) (𝓝 (0,k,k,k)) := by
    simpa only [U,hs₀] using hUC.tendsto
  have hF : ContDiffAt ℝ 3 F (0,k,k,k) := (moving_joint_profile_smooth hρ hk.ne').1
  have hCont := ((hF.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).continuousAt
  let B (t : ℝ) := fderiv ℝ (fderiv ℝ F) (U (P t))
  let B₀ := fderiv ℝ (fderiv ℝ F) (0,k,k,k)
  have hB : Tendsto B (𝓝 0) (𝓝 B₀) := hCont.tendsto.comp (hU.comp hP)
  have hEv (x y : ℝ × ℝ × ℝ × ℝ) :
      Tendsto (fun t => B t x y) (𝓝 0) (𝓝 (B₀ x y)) := by
    exact ((hCont.clm_apply continuousAt_const).clm_apply continuousAt_const).tendsto.comp (hU.comp hP)
  obtain ⟨hB11,hB12,hB22⟩ := hessian_at_radial_limit hRoot hkDef
  change B₀ (0,0,1,0) (0,0,1,0) = 10*A at hB11
  change B₀ (0,0,1,0) (0,0,0,1) = 0 at hB12
  change B₀ (0,0,0,1) (0,0,0,1) = 2*D at hB22
  have h11 := hB11 ▸ hEv (0,0,1,0) (0,0,1,0)
  have h12 := hB12 ▸ hEv (0,0,1,0) (0,0,0,1)
  have h22 := hB22 ▸ hEv (0,0,0,1) (0,0,0,1)
  let slice (w : ℝ) : ℝ × ℝ := (0,w)
  have hSlice : HasDerivAt slice (0,1) k := (hasDerivAt_const k 0).prodMk (hasDerivAt_id k)
  have hsd : HasDerivAt (fun w => s (0,w)) (fderiv ℝ s (0,k) (0,1)) k :=
    (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt k hSlice
  have hRef : HasDerivAt (fun w : ℝ => (k,w)) (0,1) k :=
    (hasDerivAt_const k k).prodMk (hasDerivAt_id k)
  have hV0 := hsd.unique (hRef.congr_of_eventuallyEq hZero)
  let V (t : ℝ) := fderiv ℝ s (P t) (0,1)
  have hv : Tendsto V (𝓝 0) (𝓝 ((0,1) : ℝ × ℝ)) := by
    rw [← hV0]
    exact (((hs.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
      continuousAt_const).tendsto).comp hP
  have hDiff : Tendsto (fun t => (V t).1-(V t).2) (𝓝 0) (𝓝 ((0:ℝ)-1)) :=
    (continuous_fst.continuousAt.tendsto.comp hv).sub (continuous_snd.continuousAt.tendsto.comp hv)
  have hPos : 0 < 5*A+D := by dsimp [A,D]; positivity
  have hNZ : 10*A + 2*0 + 2*D ≠ 0 := by
    have he : 10*A+2*0+2*D=2*(5*A+D) := by ring
    rw [he]
    positivity
  have hlim := (((h11.mul h22).sub (h12.pow 2)).div
    ((h11.add (tendsto_const_nhds.mul h12)).add h22) hNZ).mul (hDiff.pow 2)
  change Tendsto J (𝓝 0) (𝓝 _)
  convert hlim using 2
  have hForm : 10*A+2*0+2*D=2*(5*A+D) := by ring
  rw [hForm]
  field_simp [hPos.ne']
  ring

set_option maxHeartbeats 1500000 in
/-- At contact the one-sided second derivatives have a positive jump of order `t^2`. -/
theorem moving_cap_curvature_jump_at_contact :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*A))^((5 : ℝ)⁻¹)
    let H (t w : ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho (t,w),t^5,y.1,y.2)
    let Q (t w : ℝ) := sInf (H t w '' cappedUnitDirections)
    let F := movingJointProfile rho
    ∃ (W : ℝ → ℝ) (s : ℝ × ℝ → ℝ × ℝ),
      W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      s (0,k) = (k,k) ∧ ContDiffAt ℝ 2 s (0,k) ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), movingGradient rho (p,s p) = 0) ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p.1 p.2 y = Q p.1 p.2 ∧
          ∀ z ∈ cappedUnitDirections, H p.1 p.2 z = Q p.1 p.2 →
            (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      let J (t : ℝ) :=
        let w := W t
        let B := fderiv ℝ (fderiv ℝ F) (t,w,s (t,w))
        let v := fderiv ℝ s (t,w) (0,1)
        let a := B (0,0,1,0) (0,0,1,0)
        let b := B (0,0,1,0) (0,0,0,1)
        let c := B (0,0,0,1) (0,0,0,1)
        (a*c-b^2)/(a+2*b+c)*(v.1-v.2)^2
      Tendsto J (𝓝 0) (𝓝 (10*A*D/(5*A+D))) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ L R : ℝ,
          HasDerivWithinAt (deriv (Q t)) L (Iic (W t)) (W t) ∧
          HasDerivWithinAt (deriv (Q t)) R (Ici (W t)) (W t) ∧
          L-R = t^2*J t ∧ 0 < L-R ∧ ¬ DifferentiableAt ℝ (deriv (Q t)) (W t) := by
  intro readH rho hRoot A D k H Q F
  obtain ⟨W,s,hW₀,hW,hs₀,hs,hZero,hStat,hCap,hCurv⟩ := actual_curvature_sides hRoot (k := k) rfl
  have hLim := normalized_jump_limit hRoot rfl hs₀ hs hZero hW₀ hW.continuousAt
  obtain ⟨_,hA,_,hD,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  let J (t : ℝ) :=
    let w := W t
    let B := fderiv ℝ (fderiv ℝ F) (t,w,s (t,w))
    let v := fderiv ℝ s (t,w) (0,1)
    let a := B (0,0,1,0) (0,0,1,0)
    let b := B (0,0,1,0) (0,0,0,1)
    let c := B (0,0,0,1) (0,0,0,1)
    (a*c-b^2)/(a+2*b+c)*(v.1-v.2)^2
  change Tendsto J (𝓝 0) (𝓝 (10*A*D/(5*A+D))) at hLim
  have hPos : 0 < 10*A*D/(5*A+D) := by dsimp [A,D]; positivity
  refine ⟨W,s,hW₀,hW,hs₀,hs,hStat,hCap,hLim,?_⟩
  filter_upwards [hCurv,nhdsWithin_le_nhds (hLim.eventually (Ioi_mem_nhds hPos)),
    self_mem_nhdsWithin] with t hT hJ ht
  obtain ⟨L,R,hL,hR,hJump⟩ := hT
  have hEq : L-R = t^2*J t := by
    rw [hJump]
    unfold J
    ring
  have hJpos : 0 < J t := hJ
  have htpos : (0:ℝ) < t := ht
  have hPosJump : 0 < L-R := hEq ▸ mul_pos (pow_pos htpos 2) hJpos
  exact ⟨L,R,hL,hR,hEq,hPosJump,not_differentiable_of_jump hL hR (sub_pos.mp hPosJump).ne'⟩

private theorem local_division_bound {M : ℝ × ℝ → ℝ}
    (hSmooth : ContDiffAt ℝ 2 M (0,0))
    (hZero : ∀ᶠ t in 𝓝 0, M (t,0) = 0) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ t d : ℝ, |t| < δ → 0 < d → d < δ →
        |M (t,d)/d - fderiv ℝ M (0,0) (0,1)| ≤ C*(|t|+d) := by
  let S := fun p : ℝ × ℝ => fderiv ℝ M p (0,1)
  have hS : ContDiffAt ℝ 1 S (0,0) := by
    exact (hSmooth.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const
  have hO := hS.differentiableAt_one.isBigO_sub
  obtain ⟨C, hC0, hC⟩ := hO.exists_nonneg
  have hAll : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0),
      |S p-S (0,0)| ≤ C * max |p.1| |p.2| ∧ DifferentiableAt ℝ M p := by
    have hD := hSmooth.eventually (by norm_num)
    filter_upwards [hC.bound,hD] with p hp hdp
    refine ⟨?_,hdp.differentiableAt (by norm_num)⟩
    simpa [Real.norm_eq_abs,Prod.norm_def] using hp
  obtain ⟨δ,hδ,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hAll
  obtain ⟨r,hr,hLine⟩ := Metric.eventually_nhds_iff_ball.mp hZero
  refine ⟨C,min δ r,?_,lt_min hδ hr,?_⟩
  · exact hC0
  intro t d ht hd hdd
  let f := fun u : ℝ => M (t,u)
  have htδ := ht.trans_le (min_le_left δ r)
  have hdδ := hdd.trans_le (min_le_left δ r)
  have hAll' (u : ℝ) (hu : u ∈ Icc 0 d) :
      |S (t,u)-S (0,0)| ≤ C*max |t| |u| ∧ DifferentiableAt ℝ M (t,u) := by
    apply hBall
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_lt_iff,abs_of_nonneg hu.1]
    exact ⟨htδ,hu.2.trans_lt hdδ⟩
  have hDeriv (u : ℝ) (hu : u ∈ Icc 0 d) : HasDerivAt f (S (t,u)) u := by
    have hG : HasDerivAt (fun v : ℝ => (t,v)) (0,1) u := (hasDerivAt_const u t).prodMk (hasDerivAt_id u)
    exact (hAll' u hu).2.hasFDerivAt.comp_hasDerivAt u hG
  have hCont : ContinuousOn f (Icc 0 d) := fun u hu => (hDeriv u hu).continuousAt.continuousWithinAt
  have hDiff : DifferentiableOn ℝ f (Ioo 0 d) := fun u hu =>
    (hDeriv u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
  obtain ⟨u,hu,hSlope⟩ := exists_deriv_eq_slope f hd hCont hDiff
  rw [(hDeriv u (Ioo_subset_Icc_self hu)).deriv] at hSlope
  have hf0 : f 0 = 0 := hLine t (by simpa [Metric.mem_ball,Real.dist_eq] using ht.trans_le (min_le_right δ r))
  rw [hf0,sub_zero,sub_zero] at hSlope
  change |f d/d-S (0,0)| ≤ _
  rw [← hSlope]
  apply (hAll' u (Ioo_subset_Icc_self hu)).1.trans
  have hm : max |t| |u| ≤ |t|+d := by
    rw [max_le_iff,abs_of_pos hu.1]
    exact ⟨le_add_of_nonneg_right hd.le, hu.2.le.trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  gcongr


set_option maxHeartbeats 2000000 in
-- The derivative and uniform neighborhood estimates elaborate in the same proof.
/-- The actual active branch admits a common attaining depth, with linear bounds
for its displacement and normalized multiplier. -/
theorem active_reference_setup :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho k : ℝ}, anchorRadialNumerator rho = 0 →
      k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹) →
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (x : ℝ × ℝ → ℝ × ℝ) (C δ : ℝ),
      W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧ 0 < δ ∧
      (∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p → (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ t d : ℝ, 0 < t → t < δ → 0 < d → d < δ →
        let w := W t - d
        (∃ y ∈ cappedUnitDirections, H (t,w) y = Q (t,w)) ∧
        ∀ y ∈ cappedUnitDirections, H (t,w) y = Q (t,w) →
          y.1.2 = 1 ∧ scaledDepth t y.1 = x (t,d) ∧
          ‖x (t,d)-(k,k)‖ ≤ C*(t+d) ∧
          |(movingGradient rho ((t,w),scaledDepth t y.1)).2/d -
            10*anchorScaleCoefficient rho 1*radialCoefficient rho rho 1 /
              (5*anchorScaleCoefficient rho 1+radialCoefficient rho rho 1)| ≤ C*(t+d) := by
  intro readH rho k hRoot hkDef H Q
  obtain ⟨s,a,W,hs0,hs,ha0,ha,hW0,hW,hStat,hAct,hZero,hCommon,hOpt⟩ :=
    contact_branch_values hRoot hkDef
  obtain ⟨hrho,hA,_,hD,hk,_,hDiag,hAt,_⟩ := moving_stationary_branch hRoot hkDef
  let p (u : ℝ × ℝ) := (u.1,W u.1-u.2)
  let lift (u : ℝ × ℝ) := (p u, (a (p u), a (p u)))
  let M (u : ℝ × ℝ) := (movingGradient rho (lift u)).2
  have hp0 : p (0,0) = (0,k) := by simp [p,hW0]
  have hp : ContDiffAt ℝ 2 p (0,0) :=
    contDiffAt_fst.prodMk ((hW.comp (0,0) contDiffAt_fst).sub contDiffAt_snd)
  have hap : ContDiffAt ℝ 2 (a ∘ p) (0,0) := by
    apply ContDiffAt.comp (0,0) _ hp
    rwa [hp0]
  have hlift0 : lift (0,0) = ((0,k),(k,k)) := by simp [lift,hp0,ha0]
  have hlift : ContDiffAt ℝ 2 lift (0,0) := hp.prodMk (hap.prodMk hap)
  have hM : ContDiffAt ℝ 2 M (0,0) := by
    have hg := moving_gradient_smooth (w := k) (q := k) hrho hk.ne'
    have hg' : ContDiffAt ℝ 2 (movingGradient rho) (lift (0,0)) := hlift0.symm ▸ hg
    exact (hg'.comp (0,0) hlift).snd
  have hLine : Tendsto (fun t : ℝ => (t,W t)) (𝓝 0) (𝓝 (0,k)) := by
    simpa only [hW0,id_eq] using (continuousAt_id.prodMk hW.continuousAt).tendsto
  have hM0 : ∀ᶠ t in 𝓝 0, M (t,0) = 0 := by
    filter_upwards [hCommon, hLine.eventually hStat] with t hEq hGrad
    have hL : lift (t,0) = ((t,W t),s (t,W t)) := by
      simp only [lift,p,sub_zero,hEq]
    exact congrArg Prod.snd (by simpa only [hL] using hGrad :
      movingGradient rho (lift (t,0)) = 0)
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let v : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  let DG := fderiv ℝ (movingGradient rho) v
  have hG : HasFDerivAt (movingGradient rho) DG v :=
    (moving_gradient_smooth (w := k) (q := k) hrho hk.ne').differentiableAt (by norm_num) |>.hasFDerivAt
  let line (d : ℝ) : ℝ × ℝ := (0,k-d)
  have hline : HasDerivAt line (0,-1) 0 := by
    refine (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ?_
    convert (hasDerivAt_const (0:ℝ) k).sub (hasDerivAt_id (0:ℝ)) using 1 <;> simp [Pi.sub_def]
  have hline0 : line 0 = (0,k) := by simp [line]
  let q' := fderiv ℝ a (0,k) (0,-1)
  have haq : HasDerivAt (a ∘ line) q' 0 := by
    have hda := ha.differentiableAt (by norm_num)
    have hda' : HasFDerivAt a (fderiv ℝ a (0,k)) (line 0) := hline0.symm ▸ hda.hasFDerivAt
    exact hda'.comp_hasDerivAt 0 hline
  let path (d : ℝ) := (line d,(a (line d),a (line d)))
  have hpath0 : path 0 = v := by simp [path,hline0,ha0,v]
  have hpath : HasDerivAt path ((0,-1),(q',q')) 0 :=
    hline.prodMk (haq.prodMk haq)
  have hpure : DG ((0,-1),(0,0)) = (0,2*D) := by
    let purePath (d : ℝ) := (line d,(k,k))
    have hPurePath : HasDerivAt purePath ((0,-1),(0,0)) 0 :=
      hline.prodMk (hasDerivAt_const (0:ℝ) (k,k))
    have hPure0 : purePath 0 = v := by simp [purePath,hline0,v]
    have hP := (hPure0.symm ▸ hG : HasFDerivAt (movingGradient rho) DG (purePath 0)).comp_hasDerivAt 0 hPurePath
    have hQ : HasDerivAt (movingGradient rho ∘ purePath) (0,2*D) 0 := by
      have hEq : movingGradient rho ∘ purePath =
        (fun d : ℝ => (2*A*k-3*leadingGap rho 1/k^4,2*D*d)) := by
        funext d
        change movingGradient rho ((0,k-d),(k,k)) = _
        rw [hAt]
        simp [A,D]
      rw [hEq]
      exact (hasDerivAt_const (0:ℝ) _).prodMk (by simpa using (hasDerivAt_id (0:ℝ)).const_mul (2*D))
    exact hP.unique hQ
  have hdiag : DG ((0,0),(q',q')) = (10*A*q',2*D*q') := by
    have hp := congrArg (fun (g : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) => g (q',q')) hDiag
    change DG ((0,0),(q',q')) = _
    have hpp : DG ((0,0),(q',q')) = diagonalMap (10*A) (2*D) (q',q') := hp
    rw [hpp]
    rfl
  have hGval : DG ((0,-1),(q',q')) = (10*A*q',2*D+2*D*q') := by
    have hx : (((0,-1),(q',q')) : (ℝ × ℝ) × (ℝ × ℝ)) =
      ((0,-1),(0,0)) + ((0,0),(q',q')) := by ext <;> simp
    rw [hx,map_add,hpure,hdiag]
    ext <;> simp
  have hder := (hpath0.symm ▸ hG : HasFDerivAt (movingGradient rho) DG (path 0)).comp_hasDerivAt 0 hpath
  rw [hGval] at hder
  have hstat : (fun d : ℝ => ((movingGradient rho ∘ path) d).1 +
      ((movingGradient rho ∘ path) d).2) =ᶠ[𝓝 0] (fun _ => 0) := by
    have hL := hline.continuousAt.tendsto
    rw [hline0] at hL
    filter_upwards [hL.eventually hAct] with d hd
    exact hd
  have hder1 : HasDerivAt (fun d => ((movingGradient rho ∘ path) d).1) (10*A*q') 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hder
  have hder2 : HasDerivAt (fun d => ((movingGradient rho ∘ path) d).2) (2*D+2*D*q') 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hder
  have hsum := hder1.add hder2
  have heq : 10*A*q'+(2*D+2*D*q') = 0 :=
    hsum.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hstat)
  have hcoef : 2*D+2*D*q' = 10*A*D/(5*A+D) := by
    have hpos : 0 < 5*A+D := by dsimp [A,D]; positivity
    apply (eq_div_iff hpos.ne').2
    linear_combination D * heq
  have hderLine : HasDerivAt (fun d : ℝ => M (0,d)) (2*D+2*D*q') 0 := by
    simpa [M,lift,p,path,line,hW0,Function.comp_def] using hder2
  have he : HasDerivAt (fun d : ℝ => ((0,d):ℝ × ℝ)) (0,1) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))
  have hderM : fderiv ℝ M (0,0) (0,1) = 10*A*D/(5*A+D) := by
    have h := (hM.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 he
    exact (h.unique hderLine).trans hcoef
  obtain ⟨C,δ,hC,hδ,hBound⟩ := local_division_bound hM hM0
  rw [hderM] at hBound
  have hOpt' : ∀ᶠ u : ℝ × ℝ in 𝓝 (0,0),
    0 < u.1 → (∃ y ∈ cappedUnitDirections, H (p u) y = Q (p u)) ∧
      ∀ y ∈ cappedUnitDirections, H (p u) y = Q (p u) →
        (y.1.2 = 1 ↔ (p u).2 ≤ W (p u).1) ∧
          scaledDepth u.1 y.1 =
            if (p u).2 ≤ W (p u).1 then (a (p u),a (p u)) else s (p u) := by
    have hP : Tendsto p (𝓝 (0,0)) (𝓝 (0,k)) := hp0 ▸ hp.continuousAt.tendsto
    filter_upwards [hP.eventually hOpt] with u hu ht
    obtain ⟨y,hy,hyQ,hu⟩ := hu ht
    exact ⟨⟨y,hy,hyQ⟩,fun z hz hzQ => ⟨(hu z hz hzQ).1,(hu z hz hzQ).2.1⟩⟩
  obtain ⟨r,hr,hbox⟩ := Metric.eventually_nhds_iff_ball.mp hOpt'
  let x (u : ℝ × ℝ) := (a (p u),a (p u))
  have hx : ContDiffAt ℝ 2 x (0,0) := hap.prodMk hap
  have hx0 : x (0,0) = (k,k) := by simp [x,hp0,ha0]
  obtain ⟨L,hL,hB⟩ := (hx.differentiableAt (by norm_num)).isBigO_sub.exists_nonneg
  obtain ⟨r',hr',hLoc⟩ := Metric.eventually_nhds_iff_ball.mp hB.bound
  have hδ' : 0 < min (min δ r) r' := lt_min (lt_min hδ hr) hr'
  refine ⟨W,x,C+L,min (min δ r) r',hW0,hW,add_nonneg hC hL,hδ',?_,?_⟩
  · filter_upwards [hOpt] with p hp ht
    obtain ⟨y,hy,hyQ,hz⟩ := hp ht
    exact ⟨y,hy,hyQ,fun z hz₁ hz₂ => (hz z hz₁ hz₂).1⟩
  intro t d ht htd hd hdd
  have htd' := htd.trans_le (min_le_left (min δ r) r')
  have hdd' := hdd.trans_le (min_le_left (min δ r) r')
  have htr := htd'.trans_le (min_le_right δ r)
  have hdr := hdd'.trans_le (min_le_right δ r)
  have hmem : (t,d) ∈ Metric.ball ((0,0):ℝ × ℝ) r := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
      abs_of_pos ht,abs_of_pos hd,max_lt_iff]
    exact ⟨htr,hdr⟩
  obtain ⟨hExist,hRef⟩ := hbox (t,d) hmem ht
  refine ⟨hExist,?_⟩
  intro y hy hyQ
  have hCut : W t-d ≤ W t := sub_le_self _ hd.le
  obtain ⟨hAtCut,hDepth⟩ := hRef y hy hyQ
  rw [ite_eq_left hCut] at hDepth
  refine ⟨hAtCut.mpr hCut,hDepth,?_,?_⟩
  · have hmem' : (t,d) ∈ Metric.ball ((0,0):ℝ × ℝ) r' := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
        abs_of_pos ht,abs_of_pos hd,max_lt_iff]
      exact ⟨htd.trans_le (min_le_right (min δ r) r'),hdd.trans_le (min_le_right (min δ r) r')⟩
    have h := hLoc (t,d) hmem'
    rw [hx0] at h
    have hN : ‖((t,d) : ℝ × ℝ)-(0,0)‖ ≤ t+d := by
      rw [show ((0,0) : ℝ × ℝ) = 0 from rfl, sub_zero, Prod.norm_def,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hd, max_le_iff]
      exact ⟨le_add_of_nonneg_right hd.le,le_add_of_nonneg_left ht.le⟩
    exact h.trans ((mul_le_mul_of_nonneg_left hN hL).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity)))
  rw [hDepth]
  have hBound' := hBound t d (by simpa [abs_of_pos ht] using htd'.trans_le (min_le_left δ r))
    hd (hdd'.trans_le (min_le_left δ r))
  have hb := hBound'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) (by positivity : 0 ≤ |t|+d))
  simpa [M,lift,p,A,D,abs_of_pos ht] using hb

/-- The strongly active contact multiplier divided by the setback differs from its
limiting coefficient by at most a constant times the scale plus the setback. -/
theorem moving_cap_active_multiplier_rate :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    ∀ {rho k : ℝ}, anchorRadialNumerator rho = 0 →
      k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹) →
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (capAt rho p,p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ (W : ℝ → ℝ) (C δ : ℝ),
      W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧ 0 < δ ∧
      ∀ t d : ℝ, 0 < t → t < δ → 0 < d → d < δ →
        let w := W t - d
        (∃ y ∈ cappedUnitDirections, H (t,w) y = Q (t,w)) ∧
        ∀ y ∈ cappedUnitDirections, H (t,w) y = Q (t,w) →
          y.1.2 = 1 ∧
          |(movingGradient rho ((t,w),scaledDepth t y.1)).2/d -
            10*anchorScaleCoefficient rho 1*radialCoefficient rho rho 1 /
              (5*anchorScaleCoefficient rho 1+radialCoefficient rho rho 1)| ≤ C*(t+d) := by
  intro readH rho k hRoot hkDef H Q
  obtain ⟨W, _, C, δ, hW₀, hW, hC, hδ, _, hSetup⟩ := active_reference_setup hRoot hkDef
  refine ⟨W, C, δ, hW₀, hW, hC, hδ, ?_⟩
  intro t d ht htd hd hdd
  obtain ⟨hExists, hRef⟩ := hSetup t d ht htd hd hdd
  exact ⟨hExists, fun y hy hyQ => ⟨(hRef y hy hyQ).1, (hRef y hy hyQ).2.2.2⟩⟩



set_option maxHeartbeats 1500000 in
/-- Quantitative displacement and complementarity at every actual capped attainer. -/
theorem centered_reference_rates {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    ∃ (W : ℝ → ℝ) (C : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ 0 ≤ C ∧
      ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
          ∀ z ∈ cappedUnitDirections, H p z = Q p →
            let x := scaledDepth p.1 z.1
            let g := movingGradient rho (p,x)
            let d := max 0 (W p.1-p.2)
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1) ∧
              ‖x-(k,k)‖ ≤ C*(p.1+|p.2-k|) ∧ g.1+g.2 = 0 ∧ g.2*(x.2-x.1) = 0 ∧
              |g.2-10*A*D/(5*A+D)*d| ≤ C*(p.1+|p.2-k|)*d := by
  intro H Q A D
  obtain ⟨s,a,W,hs₀,hs,ha₀,ha,hW₀,hW,hStat,hActive,_,hCommon,hOpt⟩ :=
    contact_branch_values hRoot hkDef
  obtain ⟨U,_,C,δ,hU₀,hU,hC,hδ,hUOpt,hURate⟩ := active_reference_setup hRoot hkDef
  have hCut : ∀ᶠ p in 𝓝 ((0,k) : ℝ × ℝ), 0 < p.1 → (p.2 ≤ W p.1 ↔ p.2 ≤ U p.1) := by
    filter_upwards [hOpt,hUOpt] with p hW hU
    intro ht
    obtain ⟨y,hy,hyQ,hRef⟩ := hW ht
    obtain ⟨_,_,_,hAlt⟩ := hU ht
    exact (hRef y hy hyQ).1.symm.trans (hAlt y hy hyQ)
  have hWlim : Tendsto W (𝓝 0) (𝓝 k) := hW₀ ▸ hW.continuousAt.tendsto
  have hUlim : Tendsto U (𝓝[>] 0) (𝓝 k) :=
    hU₀ ▸ hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hEq := eventually_nhdsWithin_iff.mp
    (nearby_lower_cuts_eq (hWlim.mono_left nhdsWithin_le_nhds) hUlim hCut)
  let b (p : ℝ × ℝ) := (a p,a p)
  have hb₀ : b (0,k) = (k,k) := by simp [b,ha₀]
  have hb : ContDiffAt ℝ 2 b (0,k) := ha.prodMk ha
  obtain ⟨B,hB,hBound⟩ := (hb.differentiableAt (by norm_num)).isBigO_sub.exists_nonneg
  obtain ⟨S,hS,hSBound⟩ := (hs.differentiableAt (by norm_num)).isBigO_sub.exists_nonneg
  obtain ⟨M,hM,hWBound⟩ := (hW.differentiableAt (by norm_num)).isBigO_sub.exists_nonneg
  have ht : Tendsto Prod.fst (𝓝 ((0,k) : ℝ × ℝ)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have hw : Tendsto Prod.snd (𝓝 ((0,k) : ℝ × ℝ)) (𝓝 k) :=
    continuous_snd.continuousAt.tendsto
  have hSmall := ((hWlim.comp ht).sub hw).eventually
    (Iio_mem_nhds (show k-k < δ by simpa using hδ))
  let K := B+S+C*(1+M)
  refine ⟨W,K,hW₀,hW,by dsimp [K]; positivity,?_⟩
  filter_upwards [hOpt,hStat,hActive,ht.eventually hEq,ht.eventually hCommon,
    hBound.bound,hSBound.bound,ht.eventually hWBound.bound,
    hSmall,ht.eventually (Iio_mem_nhds hδ)] with
    p hOpt hStat hAct hEq hCommon hBnd hSBnd hWBnd hSm hTime
  intro ht'
  obtain ⟨y,hy,hyQ,hRef⟩ := hOpt ht'
  refine ⟨y,hy,hyQ,?_⟩
  intro z hz hzQ x g d
  obtain ⟨hCut,hDepth,_⟩ := hRef z hz hzQ
  have hSame : z.1 = y.1 := by
    have hY := (hRef y hy hyQ).2.1
    rw [← scaledDepth_inverse ht'.ne' z.1, ← scaledDepth_inverse ht'.ne' y.1, hDepth, hY]
  have hNorm : ‖p-((0,k) : ℝ × ℝ)‖ ≤ p.1+|p.2-k| := by
    change ‖(p.1-0,p.2-k)‖ ≤ _
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_pos ht']
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left ht'.le)
  have hR : 0 ≤ p.1+|p.2-k| := by positivity
  have hK₁ : B ≤ K := by dsimp [K]; linarith only [hS,show 0 ≤ C*(1+M) by positivity]
  have hK₂ : S ≤ K := by dsimp [K]; linarith only [hB,show 0 ≤ C*(1+M) by positivity]
  have hK₃ : C*(1+M) ≤ K := by dsimp [K]; linarith only [hB,hS]
  refine ⟨hSame,hCut,?_⟩
  by_cases hle : p.2 ≤ W p.1
  · rw [ite_eq_left hle] at hDepth
    have hx : x = b p := hDepth
    have hg : g.1+g.2 = 0 := by
      change (movingGradient rho (p,x)).1+(movingGradient rho (p,x)).2 = 0
      rw [hx]
      exact hAct
    refine ⟨?_,hg,?_,?_⟩
    · rw [hx,← hb₀]
      exact hBnd.trans ((mul_le_mul_of_nonneg_left hNorm hB).trans
        (mul_le_mul_of_nonneg_right hK₁ hR))
    · rw [show x.2=x.1 by rw [hx], sub_self, mul_zero]
    rcases eq_or_lt_of_le hle with he | hl
    · have hd : d = 0 := by simp [d,he]
      have hPair : (p.1,W p.1) = p := Prod.ext rfl he.symm
      have hx' : x = s p := hx.trans (by simpa only [hPair,b] using hCommon.symm)
      have hg' : g = 0 := by change movingGradient rho (p,x) = _; rw [hx']; exact hStat
      simp [hd,hg']
    · let Δ := W p.1-p.2
      have hΔ : 0 < Δ := sub_pos.mpr hl
      have hd : d = Δ := max_eq_right hΔ.le
      have hP : U p.1-Δ = p.2 := by rw [← hEq ht']; dsimp [Δ]; ring
      have hRate := (hURate p.1 Δ ht' hTime hΔ hSm).2
      rw [hP] at hRate
      have hμ := (hRate z hz hzQ).2.2.2
      change |g.2/Δ-10*A*D/(5*A+D)| ≤ C*(p.1+Δ) at hμ
      have hTravel : |W p.1-k| ≤ M*p.1 := by
        simpa only [Real.norm_eq_abs,hW₀,sub_zero,abs_of_pos ht'] using hWBnd
      have hΔle : p.1+Δ ≤ (1+M)*(p.1+|p.2-k|) := by
        dsimp [Δ]
        nlinarith only [le_abs_self (W p.1-k),neg_le_abs (p.2-k),
          mul_nonneg hM (abs_nonneg (p.2-k)),hTravel]
      rw [hd]
      calc
        _ = |g.2/Δ-10*A*D/(5*A+D)| * Δ := by
          rw [← show |(g.2/Δ-10*A*D/(5*A+D))*Δ| =
            |g.2/Δ-10*A*D/(5*A+D)| * Δ by rw [abs_mul,abs_of_pos hΔ]]
          congr 1
          field_simp [hΔ.ne']
        _ ≤ (C*(p.1+Δ))*Δ := mul_le_mul_of_nonneg_right hμ hΔ.le
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hΔ.le
          calc
            _ ≤ C*((1+M)*(p.1+|p.2-k|)) := mul_le_mul_of_nonneg_left hΔle hC
            _ = (C*(1+M))*(p.1+|p.2-k|) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hK₃ hR
  · rw [ite_eq_right hle] at hDepth
    have hx : x = s p := hDepth
    have hg : g = 0 := by change movingGradient rho (p,x) = _; rw [hx]; exact hStat
    have hd : d = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_ge hle))
    refine ⟨?_,by simp [hg],by simp [hg],by simp [hg,hd]⟩
    rw [hx,← hs₀]
    exact hSBnd.trans ((mul_le_mul_of_nonneg_left hNorm hS).trans
      (mul_le_mul_of_nonneg_right hK₂ hR))

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCapCurvature
