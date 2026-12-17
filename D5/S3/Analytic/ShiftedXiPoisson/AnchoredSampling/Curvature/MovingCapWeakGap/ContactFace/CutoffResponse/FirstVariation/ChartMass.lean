/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ChartMass
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ChartMass
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Differentiability and radius independence of the actual uncut chart mass. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

set_option maxHeartbeats 3000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass

noncomputable section

open Filter MeasureTheory Metric Set Real
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit QuarticDepthInfima JointDirectionReduction
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactBranchJointGeometry MovingCapWeakGap.ContactFace.UpperFaceMinimum
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactBranchSmallExcess
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.PolarMass D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

private theorem mixed_average_at_contact {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (q : ℝ × ℝ) :
    mixedAverage rho ((0,k,k,k),0,q) = (2*radialCoefficient rho rho 1)*k*q.2 := by
  obtain ⟨hRho,_,_,_,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hC := radial_mixed_identity hRoot hRho
  have hSlope := cap_rotation_derivative_on_sample hRho hk₀ q
  change fderiv ℝ (capRotationMixed rho) (0,k,(k,k),(k,k)) (0,0,(0,0),q) =
    k * (-(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))) * q.2 at hSlope
  have hC' : -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)) = 2*radialCoefficient rho rho 1 := by
    rw [← neg_div]
    convert hC using 1
    ring
  unfold mixedAverage
  have hFun (s : ℝ) : sampleSegment (((0,k,k,k),0,q),s) = (0,k,(k,k),(k,k)) := by
    simp [sampleSegment,sampleBase]
  simp only [hFun,sampleDisplacement]
  change (∫ s in (0:ℝ)..1, fderiv ℝ (capRotationMixed rho) (0,k,(k,k),(k,k)) (0,0,(0,0),q)) = _
  rw [hSlope,hC',intervalIntegral.integral_const]
  rw [mul_comm k (2 * radialCoefficient rho rho 1)]
  norm_num [smul_eq_mul]


abbrev LevelParameter := (ℝ × ℝ) × ℝ
abbrev PolarArguments := (LevelParameter × (ℝ × ℝ)) × ℝ

noncomputable def polarChart {H D : ℝ} (W : ℝ → ℝ) (x : ℝ × ℝ → ℝ × ℝ)
    (u : PolarArguments) : ChartParameter :=
  let p := u.1.1.1
  let r := u.2
  let θ := u.1.2.1
  ((p.1,p.2,x p), p.2-W p.1, (r*cos θ/√H,r*sin θ/√D))

private theorem polarChart_smooth {H D k a : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hW : ContDiffAt ℝ 1 W 0) (hx : ContDiffAt ℝ 1 x (0,k))
    (z : ℝ × ℝ) (r : ℝ) :
    ContDiffAt ℝ 1 (polarChart (H := H) (D := D) W x) ((((0,k),a),z),r) := by
  have hTime : ContDiffAt ℝ 1 (fun u : PolarArguments => u.1.1.1.1) ((((0,k),a),z),r) := by fun_prop
  have hPar : ContDiffAt ℝ 1 (fun u : PolarArguments => u.1.1.1) ((((0,k),a),z),r) := by fun_prop
  have hW' := hW.comp ((((0,k),a),z),r) hTime
  have hx' := hx.comp ((((0,k),a),z),r) hPar
  unfold polarChart
  fun_prop (disch := assumption)

noncomputable def actualPolarMass (rho S : ℝ) (W : ℝ → ℝ) (x : ℝ × ℝ → ℝ × ℝ)
    (p : LevelParameter) : ℝ :=
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let chart := polarChart (H := H) (D := D) W x
    let c := mixedAverage rho ∘ chart
    let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
    let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
    let F (u : PolarArguments) := energyAverage rho (chart u) -
      (u.1.1.1.1)^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
    let rad (u : LevelParameter × (ℝ × ℝ)) := sSup {r ∈ Icc (√a/2) S | F (u,r) = 0}
    let c₁ (u : LevelParameter × PolarPoint) := c ((u.1,u.2.1,u.2.2.1),rad (u.1,u.2.1,u.2.2.1)*u.2.2.2)
    let g₁ (u : LevelParameter × PolarPoint) :=
      let r := rad (u.1,u.2.1,u.2.2.1)
      4*r^2*u.2.2.2/(√H*√D*U ((u.1,u.2.1,u.2.2.1),r*u.2.2.2))
    ∫ z, |c₁ (p,z)| * g₁ (p,z) ∂polarUnitMeasure

theorem actual_polar_contact_data
    {rho k : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 1 x (0,k)) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    let p₀ : LevelParameter := ((0,k),a)
    let chart := polarChart (H := H) (D := D) W x
    let c := mixedAverage rho ∘ chart
    let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
    let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
    let F (u : PolarArguments) := energyAverage rho (chart u) -
      (u.1.1.1.1)^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
    ∀ (z : ℝ × ℝ) (r : ℝ),
      chart ((p₀,z),r) = ((0,k,k,k),0,(r*cos z.1/√H,r*sin z.1/√D)) ∧
      ContDiffAt ℝ 1 c ((p₀,z),r) ∧
      ContDiffAt ℝ 1 U ((p₀,z),r) ∧ U ((p₀,z),r) = jointSeparation rho (0,k,k) ∧
      ContDiffAt ℝ 1 F ((p₀,z),r) ∧ F ((p₀,z),r) = r^2-a := by
  intro H D a p₀ chart c g U F
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hChart (z : ℝ × ℝ) (r : ℝ) :
      chart ((p₀,z),r) = ((0,k,k,k),0,(r*cos z.1/√H,r*sin z.1/√D)) := by
    simp [chart,polarChart,p₀,hW₀,hx₀]
  have hChartSmooth (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 1 chart ((p₀,z),r) :=
    polarChart_smooth hW hx z r
  have hC (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 1 c ((p₀,z),r) := by
    have h : ContDiffAt ℝ 1 (mixedAverage rho) (chart ((p₀,z),r)) := by
      rw [hChart]
      exact actual_mixed_has_smooth_derivative_average hRho hk₀.ne' _
    exact h.comp _ (hChartSmooth z r)
  have hg (z : ℝ × ℝ) (r : ℝ) :
      ContDiffAt ℝ 1 g ((p₀,z),r) ∧ g ((p₀,z),r) = G := by
    let lift (u : PolarArguments) := (chart u,(1:ℝ))
    have hLift : ContDiffAt ℝ 1 lift ((p₀,z),r) := (hChartSmooth z r).prodMk contDiffAt_const
    have hSeg : ContDiff ℝ 1 sampleSegment := by unfold sampleSegment sampleBase; fun_prop
    have hBase : sampleSegment (lift ((p₀,z),r)) = (0,k,(k,k),(k,k)) := by
      change sampleSegment (chart ((p₀,z),r),1) = _
      rw [hChart]
      simp [sampleSegment,sampleBase]
    have h := cap_rotation_separation_smooth hRho hk₀
    have hs := h.1
    change ContDiffAt ℝ 1 (capRotationSeparation rho) (0,k,(k,k),(k,k)) at hs
    rw [← hBase] at hs
    refine ⟨hs.comp ((p₀,z),r) (hSeg.contDiffAt.comp ((p₀,z),r) hLift),?_⟩
    change capRotationSeparation rho (sampleSegment (lift ((p₀,z),r))) = G
    rw [hBase]
    exact h.2
  have hU (z : ℝ × ℝ) (r : ℝ) :
      ContDiffAt ℝ 1 U ((p₀,z),r) ∧ U ((p₀,z),r) = G := by
    let u₀ := ((p₀,z),r)
    let inside (u : PolarArguments) := (g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2
    have h : inside u₀ = G^2 := by simp [inside,u₀,p₀,(hg z r).2]
    have hSmooth : ContDiffAt ℝ 1 inside u₀ := by
      have hg' := (hg z r).1
      have hc' := hC z r
      have hh := hChartSmooth z r
      unfold inside u₀
      fun_prop (disch := assumption)
    refine ⟨hSmooth.sqrt (by rw [h]; positivity),?_⟩
    change √(inside u₀) = G
    rw [h,sqrt_sq hG.le]
  have hFSmooth (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 1 F ((p₀,z),r) := by
    let u₀ := ((p₀,z),r)
    have hES : ContDiffAt ℝ 1 (energyAverage rho) (chart u₀) := by
      rw [hChart]
      exact actual_energy_has_smooth_hessian_average hRho hk₀.ne' _
    have hE' := hES.comp u₀ (hChartSmooth z r)
    have hDen : U u₀+g u₀ ≠ 0 := by
      rw [(hU z r).2,(hg z r).2]
      positivity
    have hQuot := ((contDiffAt_const (c := (2:ℝ))).mul ((hC z r).pow 2)).div
      ((hU z r).1.add (hg z r).1) hDen
    have ht : ContDiffAt ℝ 1 (fun u : PolarArguments => u.1.1.1.1^2) u₀ := by fun_prop
    have hz : ContDiffAt ℝ 1 (fun u : PolarArguments => 1-u.1.2.2^2) u₀ := by fun_prop
    have hb : ContDiffAt ℝ 1 (fun u : PolarArguments => u.1.1.2) u₀ := by fun_prop
    exact (hE'.sub ((ht.mul hQuot).mul hz)).sub hb
  have hBase (z : ℝ × ℝ) (r : ℝ) : F ((p₀,z),r) = r^2-a := by
    have hE := energy_average_at_contact hRoot hk (r*cos z.1/√H,r*sin z.1/√D)
    change energyAverage rho (chart ((p₀,z),r)) -
      (p₀.1.1)^2*(2*(c ((p₀,z),r))^2/(U ((p₀,z),r)+g ((p₀,z),r)))*(1-z.2^2)-p₀.2 = _
    rw [hChart,hE]
    simp only [p₀,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_zero,sub_left_inj]
    change H*(r*cos z.1/√H)^2+D*(r*sin z.1/√D)^2 = r^2
    exact D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell.ellipse_value_via_ellipse hH hD r z.1
  intro z r
  exact ⟨hChart z r,hC z r,(hU z r).1,(hU z r).2,hFSmooth z r,hBase z r⟩

theorem actual_fixed_interval_polar_mass_hasFDerivAt
    {rho k S : ℝ}
    {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 1 x (0,k)) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    √a < S →
    let p₀ : LevelParameter := ((0,k),a)
    let chart := polarChart (H := H) (D := D) W x
    let c := mixedAverage rho ∘ chart
    let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
    let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
    let F (u : PolarArguments) := energyAverage rho (chart u) -
      (u.1.1.1.1)^2*(2*(c u)^2/(U u+g u))*(1-u.1.2.2^2)-u.1.1.2
    let rad (u : LevelParameter × (ℝ × ℝ)) := sSup {r ∈ Icc (√a/2) S | F (u,r) = 0}
    let c₁ (u : LevelParameter × PolarPoint) := c ((u.1,u.2.1,u.2.2.1),rad (u.1,u.2.1,u.2.2.1)*u.2.2.2)
    let g₁ (u : LevelParameter × PolarPoint) :=
      let r := rad (u.1,u.2.1,u.2.2.1)
      4*r^2*u.2.2.2/(√H*√D*U ((u.1,u.2.1,u.2.2.1),r*u.2.2.2))
    let M := actualPolarMass rho S W x
    let c' (z : PolarPoint) := (fderiv ℝ c₁ (p₀,z)).comp (ContinuousLinearMap.inl ℝ LevelParameter PolarPoint)
    let g' (z : PolarPoint) := (fderiv ℝ g₁ (p₀,z)).comp (ContinuousLinearMap.inl ℝ LevelParameter PolarPoint)
    (∀ᶠ p in 𝓝 p₀, ∀ z ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1,
      rad (p,z) ∈ Ioo (√a/2) S ∧
        {r | r ∈ Icc (0:ℝ) S ∧ F ((p,z),r) < 0} = Ico 0 (rad (p,z))) ∧
    (∀ᶠ p in 𝓝 p₀, Integrable (fun z => |c₁ (p,z)| * g₁ (p,z)) polarUnitMeasure) ∧
    (∀ᶠ p in 𝓝 p₀, let d := p.1.2-W p.1.1
      d ≠ 0 → movingGradient rho (p.1,x p.1) = 0 →
        let v (q : ℝ × ℝ) := x p.1+d • q
        let E (q : ℝ × ℝ) := normalizedReferenceExcess rho p.1.2 (p.1.1,x p.1,v q)/d^2
        let c (q : ℝ × ℝ) := scaledRotatedMixed rho p.1.2 (p.1.1,x p.1,v q)/d
        let g (q : ℝ × ℝ) := rotatedSeparation rho p.1.2 (p.1.1,x p.1,v q)
        let U (q : ℝ × ℝ) := √((g q)^2+4*p.1.1^4*d^2*(c q)^2)
        let A := {q : (ℝ × ℝ) × ℝ | H*q.1.1^2+D*q.1.2^2 ≤ S^2 ∧ q.2 ∈ Icc (0:ℝ) 1 ∧
          E q.1-p.1.1^2*(2*(c q.1)^2/(U q.1+g q.1))*(1-q.2^2) < p.2}
        let ν := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)
        (∫ q, A.indicator (fun q => 4*|c q.1|/U q.1) q ∂volume.prod ν) =
          M p) ∧
    M p₀ =
      32*k*(√a)^3/(3*jointSeparation rho (0,k,k)*√H) ∧
    HasFDerivAt M
      (∫ z, (SignType.sign (c₁ (p₀,z)) : ℝ) • (g₁ (p₀,z) • c' z) +
        |c₁ (p₀,z)| • g' z ∂polarUnitMeasure) p₀ := by
  classical
  intro H D a hS p₀ chart c g U F rad c₁ g₁ Mass c' g'
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by dsimp [a]; positivity
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have hContact := actual_polar_contact_data hRoot hk hW₀ hW hx₀ hx
  have hChart (z : ℝ × ℝ) (r : ℝ) :
      chart ((p₀,z),r) = ((0,k,k,k),0,(r*cos z.1/√H,r*sin z.1/√D)) := (hContact z r).1
  have hC (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 1 c ((p₀,z),r) := (hContact z r).2.1
  have hU (z : ℝ × ℝ) (r : ℝ) :
      ContDiffAt ℝ 1 U ((p₀,z),r) ∧ U ((p₀,z),r) = G :=
    ⟨(hContact z r).2.2.1,(hContact z r).2.2.2.1⟩
  have hFSmooth (z : ℝ × ℝ) (r : ℝ) : ContDiffAt ℝ 1 F ((p₀,z),r) :=
    (hContact z r).2.2.2.2.1
  have hBase (z : ℝ × ℝ) (r : ℝ) : F ((p₀,z),r) = r^2-a :=
    (hContact z r).2.2.2.2.2
  have hSquared := fixed_interval_polar_mass_hasFDerivAt (J := √H*√D) ha hS
    (mul_ne_zero (sqrt_ne_zero'.mpr hH) (sqrt_ne_zero'.mpr hD))
    (α := 2*D*k/√D) (by positivity) (fun z _ r _ => hFSmooth z r) (fun z _ r => hBase z r)
    (fun z _ r _ => hC z r)
    (fun z _ r _ => ⟨(hU z r).1,(hU z r).2.trans_ne hG.ne'⟩)
    (by
      intro z _ r _
      change mixedAverage rho (chart ((p₀,z),r)) = _
      rw [hChart,mixed_average_at_contact hRoot hk]
      change (2*D)*k*(r*sin z.1/√D) = (2*D*k/√D)*r*sin z.1
      ring)
  have hEnd := smooth_compact_radial_sublevel (K := Icc (-π) π ×ˢ Icc (0:ℝ) 1) (isCompact_Icc.prod isCompact_Icc) ha hS
    (fun z _ r _ => hFSmooth z r) (fun z _ r => hBase z r)
  have hBaseMass : (∫ z, |c₁ (p₀,z)| * g₁ (p₀,z) ∂polarUnitMeasure) =
      32*k*(√a)^3/(3*G*√H) := by
    rw [← integral_base_polar_density (H := H) (G := G) (k := k) (a := a)]
    apply integral_congr_ae
    filter_upwards [polarUnitMeasure_ae_mem] with z hz
    have hr₀ : 0 < √a := sqrt_pos.mpr ha
    have hAngle : (z.1,z.2.1) ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1 := ⟨hz.1,hz.2.1⟩
    have hRadius : rad (p₀,z.1,z.2.1) = √a := by
      have hSet := (hEnd.self_of_nhds (z.1,z.2.1) hAngle).2
      have hSet₀ : {r | r ∈ Icc 0 S ∧ F ((p₀,z.1,z.2.1),r) < 0} = Ico 0 (√a) := by
        ext r
        rw [mem_ofPred_eq,mem_Ico,hBase]
        constructor
        · rintro ⟨hh,h⟩
          exact ⟨hh.1,lt_of_not_ge (fun h' => by
            have hSq := pow_le_pow_left₀ hr₀.le h' 2
            rw [sq_sqrt ha.le] at hSq
            linarith)⟩
        · rintro ⟨h₀,hlt⟩
          refine ⟨⟨h₀,hlt.le.trans hS.le⟩,?_⟩
          have hSq := pow_lt_pow_left₀ hlt h₀ two_ne_zero
          rw [sq_sqrt ha.le] at hSq
          linarith
      have hEq := hSet.symm.trans hSet₀
      exact ((Ico_eq_Ico_iff (Or.inr hr₀)).mp hEq).2
    change |c ((p₀,z.1,z.2.1),rad (p₀,z.1,z.2.1)*z.2.2)| *
      (4*(rad (p₀,z.1,z.2.1))^2*z.2.2/(√H*√D*U ((p₀,z.1,z.2.1),rad (p₀,z.1,z.2.1)*z.2.2))) = _
    rw [hRadius,(hU (z.1,z.2.1) _).2]
    have hMixed : c ((p₀,z.1,z.2.1),√a*z.2.2) =
        (2*D)*k*(√a*z.2.2*sin z.1/√D) := by
      change mixedAverage rho (chart ((p₀,z.1,z.2.1),√a*z.2.2)) = _
      rw [hChart,mixed_average_at_contact hRoot hk]
    rw [hMixed,abs_mul,abs_of_pos (by positivity : 0 < (2*D)*k),abs_div,
      abs_of_pos (sqrt_pos.mpr hD),abs_mul,abs_of_nonneg (mul_nonneg hr₀.le hz.2.2.1)]
    have hh : √H ≠ 0 := (sqrt_pos.mpr hH).ne'
    have hd : √D ≠ 0 := (sqrt_pos.mpr hD).ne'
    field_simp [hh,hd,hG.ne']
    change 2 * D * z.2.2^2 * |sin z.1| * 4 = z.2.2^2 * |sin z.1| * √D * √D * 8
    rw [mul_assoc (z.2.2^2*|sin z.1|),← pow_two,sq_sqrt hD.le]
    ring
  let Disk := {q : ℝ × ℝ | H*q.1^2+D*q.2^2 ≤ S^2}
  let chart₀ (v : LevelParameter × (ℝ × ℝ)) : ChartParameter :=
    ((v.1.1.1,v.1.1.2,x v.1.1),v.1.1.2-W v.1.1.1,v.2)
  let E (v : LevelParameter × (ℝ × ℝ)) := energyAverage rho (chart₀ v)
  let M (v : LevelParameter × (ℝ × ℝ)) := mixedAverage rho (chart₀ v)
  let lift (v : LevelParameter × (ℝ × ℝ)) := sampleSegment (chart₀ v,1)
  let Sep (v : LevelParameter × (ℝ × ℝ)) := capRotationSeparation rho (lift v)
  let Dis (v : LevelParameter × (ℝ × ℝ)) :=
    √((Sep v)^2+4*(v.1.1.1)^4*(chart₀ v).2.1^2*(M v)^2)
  have hLift (q : ℝ × ℝ) : lift (p₀,q) = (0,k,(k,k),(k,k)) := by
    simp [lift,sampleSegment,sampleBase,chart₀,p₀,hx₀,hW₀]
  have hChart₀ (q : ℝ × ℝ) : chart₀ (p₀,q) = ((0,k,k,k),0,q) := by
    simp [chart₀,p₀,hW₀,hx₀]
  have hChart₀Smooth (q : ℝ × ℝ) : ContDiffAt ℝ 1 chart₀ (p₀,q) := by
    have hTime : ContDiffAt ℝ 1 (fun v : LevelParameter × (ℝ × ℝ) => v.1.1.1) (p₀,q) :=
      by fun_prop
    have hPar : ContDiffAt ℝ 1 (fun v : LevelParameter × (ℝ × ℝ) => v.1.1) (p₀,q) :=
      by fun_prop
    have hW' := hW.comp (p₀,q) hTime
    have hx' := hx.comp (p₀,q) hPar
    unfold chart₀
    fun_prop (disch := assumption)
  have hPlanar (q : ℝ × ℝ) : ContDiffAt ℝ 1 E (p₀,q) ∧ ContDiffAt ℝ 1 M (p₀,q) ∧
      ContDiffAt ℝ 1 Sep (p₀,q) ∧ ContDiffAt ℝ 1 Dis (p₀,q) ∧
      Dis (p₀,q) = G ∧ Sep (p₀,q) = G := by
    have hq := hChart₀Smooth q
    have hES : ContDiffAt ℝ 1 (energyAverage rho) (chart₀ (p₀,q)) := by
      rw [hChart₀]
      exact actual_energy_has_smooth_hessian_average hRho hk₀.ne' _
    have hMS : ContDiffAt ℝ 1 (mixedAverage rho) (chart₀ (p₀,q)) := by
      rw [hChart₀]
      exact actual_mixed_has_smooth_derivative_average hRho hk₀.ne' _
    have hES' : ContDiffAt ℝ 1 E (p₀,q) := hES.comp (p₀,q) hq
    have hMS' : ContDiffAt ℝ 1 M (p₀,q) := hMS.comp (p₀,q) hq
    have hL : ContDiffAt ℝ 1 lift (p₀,q) := by
      have hSeg : ContDiff ℝ 1 sampleSegment := by unfold sampleSegment sampleBase; fun_prop
      exact hSeg.contDiffAt.comp (p₀,q) (hq.prodMk contDiffAt_const)
    have hSep := cap_rotation_separation_smooth hRho hk₀
    have hSepS : ContDiffAt ℝ 1 (capRotationSeparation rho) (lift (p₀,q)) := by
      rw [hLift]
      exact hSep.1
    have hSepS' : ContDiffAt ℝ 1 Sep (p₀,q) := hSepS.comp (p₀,q) hL
    have hSep₀ : Sep (p₀,q) = G := by unfold Sep; rw [hLift]; exact hSep.2
    let v₀ := (p₀,q)
    let inside (v : LevelParameter × (ℝ × ℝ)) := (Sep v)^2+4*(v.1.1.1)^4*(chart₀ v).2.1^2*(M v)^2
    have hi₀ : inside v₀ = G^2 := by simp [inside,v₀,p₀,hSep₀]
    have hi : ContDiffAt ℝ 1 inside v₀ := by
      unfold inside v₀
      fun_prop (disch := assumption)
    refine ⟨hES',hMS',hSepS',hi.sqrt (by rw [hi₀]; positivity),?_,hSep₀⟩
    change √(inside v₀) = G
    rw [hi₀,sqrt_sq hG.le]
  have hUniform : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ Disk,
      ContDiffAt ℝ 1 E (p,q) ∧ ContDiffAt ℝ 1 M (p,q) ∧
      ContDiffAt ℝ 1 Sep (p,q) ∧ ContDiffAt ℝ 1 Dis (p,q) ∧
      Dis (p,q) ≠ 0 ∧ Dis (p,q)+Sep (p,q) ≠ 0 ∧
      ((chart₀ (p,q)).2.1 ≠ 0 → movingGradient rho (p.1,x p.1) = 0 →
        normalizedReferenceExcess rho p.1.2 (p.1.1,x p.1,x p.1+(chart₀ (p,q)).2.1 • q)/
          ((chart₀ (p,q)).2.1)^2 = E (p,q) ∧
        scaledRotatedMixed rho p.1.2 (p.1.1,x p.1,x p.1+(chart₀ (p,q)).2.1 • q)/
          (chart₀ (p,q)).2.1 = M (p,q)) := by
    apply (compact_elliptic_disk (S := S) hH hD).eventually_forall_of_forall_eventually
    intro q hq
    obtain ⟨hE,hM,hSep,hDis,hDis₀,hSep₀⟩ := hPlanar q
    have hDual : Dis (p₀,q)+Sep (p₀,q) ≠ 0 := by rw [hDis₀,hSep₀]; positivity
    have hMatch := (hChart₀Smooth q).continuousAt.tendsto.eventually (by
      rw [hChart₀]
      exact full_chart_quotients_match_averages hRho hk₀.ne' q)
    filter_upwards [hE.eventually (by simp),hM.eventually (by simp),hSep.eventually (by simp),
      hDis.eventually (by simp),hDis.continuousAt.eventually_ne (hDis₀.trans_ne hG.ne'),
      (hDis.continuousAt.add hSep.continuousAt).eventually_ne hDual,hMatch] with v hE hM hSep hDis hD' hS' hMatch
    exact ⟨hE,hM,hSep,hDis,hD',hS',hMatch⟩
  refine ⟨hEnd,hSquared.1,?_,hBaseMass,hSquared.2⟩
  filter_upwards [hEnd,hSquared.1,hUniform] with p hEnd hInt hUniform
  intro d hd hStat
  let φ (v : (ℝ × ℝ) × ℝ) := E (p,v.1) -
    (p.1.1)^2*(2*(M (p,v.1))^2/(Dis (p,v.1)+Sep (p,v.1)))*(1-v.2^2)
  let c₂ (q : ℝ × ℝ) := M (p,q)
  let U₂ (q : ℝ × ℝ) := Dis (p,q)
  let A₂ := {v : (ℝ × ℝ) × ℝ | v.1 ∈ Disk ∧ v.2 ∈ Icc (0:ℝ) 1 ∧ φ v < p.2}
  have hWeight : ContinuousOn (fun q => 4*|c₂ q|/U₂ q) Disk := by
    intro q hq
    have h := hUniform q hq
    have hLift : ContinuousAt (fun y => (p,y)) q := continuousAt_const.prodMk continuousAt_id
    exact (((continuousAt_const.mul ((h.2.1.continuousAt.comp_of_eq hLift rfl).abs)).div
      (h.2.2.2.1.continuousAt.comp_of_eq hLift rfl) h.2.2.2.2.1).continuousWithinAt)
  have hPhi : ContinuousOn φ (Disk ×ˢ Icc (0:ℝ) 1) := by
    intro v hv
    have h := hUniform v.1 hv.1
    have hLift : ContinuousAt (fun y : (ℝ × ℝ) × ℝ => (p,y.1)) v :=
      continuousAt_const.prodMk continuousAt_fst
    have hE := h.1.continuousAt.comp_of_eq hLift rfl
    have hC := h.2.1.continuousAt.comp_of_eq hLift rfl
    have hSep := h.2.2.1.continuousAt.comp_of_eq hLift rfl
    have hD' := h.2.2.2.1.continuousAt.comp_of_eq hLift rfl
    have hR : ContinuousAt (fun v : (ℝ × ℝ) × ℝ => 1-v.2^2) v := by fun_prop
    exact (hE.sub ((continuousAt_const.mul
      ((continuousAt_const.mul (hC.pow 2)).div (hD'.add hSep) h.2.2.2.2.2.1)).mul hR)).continuousWithinAt
  have hInputs := uncut_chart_integrable (b := p.2) hH hD
    ((sqrt_nonneg a).trans hS.le) φ (fun q => 4*|c₂ q|/U₂ q) hPhi hWeight
  have hPolar := uncut_polar_transport_to_fixed_interval (b := p.2) hH hD
    ((sqrt_nonneg a).trans hS.le) φ c₂ U₂ (fun z => rad (p,z)) (by
      intro z hz
      have h := hEnd z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
      refine ⟨lt_of_le_of_lt (by positivity) h.1.1,?_⟩
      ext r
      rw [← h.2]
      exact and_congr_right fun _ => sub_neg.symm)
    hInputs.1 hInputs.2 hInt
  refine Eq.trans ?_ hPolar
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  by_cases hv : v.1 ∈ Disk
  · have h := (hUniform v.1 hv).2.2.2.2.2.2 hd hStat
    have hE : normalizedReferenceExcess rho p.1.2 (p.1.1,x p.1,x p.1+d • v.1)/d^2 = E (p,v.1) := h.1
    have hc : scaledRotatedMixed rho p.1.2 (p.1.1,x p.1,x p.1+d • v.1)/d = M (p,v.1) := h.2
    have hg : rotatedSeparation rho p.1.2 (p.1.1,x p.1,x p.1+d • v.1) = Sep (p,v.1) := by
      simp [Sep,lift,sampleSegment,sampleBase,chart₀,capRotationSeparation,
        sampleInclusion,d,Prod.add_def,Prod.smul_fst,Prod.smul_snd]
    have hv' : H*v.1.1^2+D*v.1.2^2 ≤ S^2 := hv
    have hv'' : H*v.1.1^2+radialCoefficient rho rho 1*v.1.2^2 ≤ S^2 := hv
    simp only [Set.indicator,mem_ofPred_eq,hv',hv'',true_and,hE,hc,hg]
    rfl
  · have hv' : ¬ H*v.1.1^2+D*v.1.2^2 ≤ S^2 := hv
    have hv'' : ¬ H*v.1.1^2+radialCoefficient rho rho 1*v.1.2^2 ≤ S^2 := hv
    simp only [Set.indicator,mem_ofPred_eq,hv',hv'',false_and,if_false]


private theorem radial_interval_endpoints_eq {L S R r s : ℝ} {f : ℝ → ℝ}
    (hr : r ∈ Icc 0 R) (hs : s ∈ Icc 0 S)
    (hR : {u | u ∈ Icc 0 R ∧ f u < L} = Ico 0 r)
    (hS : {u | u ∈ Icc 0 S ∧ f u < L} = Ico 0 s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · have hh : r ∈ {u | u ∈ Icc 0 S ∧ f u < L} := by
      rw [hS]
      exact ⟨hr.1,h⟩
    have hn : r ∈ Ico 0 r := by
      rw [← hR]
      exact ⟨hr,hh.2⟩
    exact (lt_irrefl _ hn.2).elim
  · exact h
  · have hh : s ∈ {u | u ∈ Icc 0 R ∧ f u < L} := by
      rw [hR]
      exact ⟨hs.1,h⟩
    have hn : s ∈ Ico 0 s := by
      rw [← hS]
      exact ⟨hs,hh.2⟩
    exact (lt_irrefl _ hn.2).elim

theorem actual_polar_mass_radius_independent
    {rho k S T : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 1 x (0,k)) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    √a < S → √a < T →
    actualPolarMass rho S W x =ᶠ[𝓝 (((0,k),a) : LevelParameter)] actualPolarMass rho T W x := by
  intro H D a hS hT
  have hA := (actual_fixed_interval_polar_mass_hasFDerivAt hRoot hk hW₀ hW hx₀ hx hS).1
  have hB := (actual_fixed_interval_polar_mass_hasFDerivAt hRoot hk hW₀ hW hx₀ hx hT).1
  filter_upwards [hA,hB] with p hA hB
  unfold actualPolarMass
  apply integral_congr_ae
  filter_upwards [polarUnitMeasure_ae_mem] with z hz
  let y := (z.1,z.2.1)
  have hY : y ∈ Icc (-π) π ×ˢ Icc (0:ℝ) 1 := ⟨hz.1,hz.2.1⟩
  obtain ⟨hAS,hACut⟩ := hA y hY
  obtain ⟨hBS,hBCut⟩ := hB y hY
  have hAS₀ := (div_nonneg (sqrt_nonneg a) (by norm_num : (0:ℝ) ≤ 2)).trans hAS.1.le
  have hBS₀ := (div_nonneg (sqrt_nonneg a) (by norm_num : (0:ℝ) ≤ 2)).trans hBS.1.le
  have hEq := radial_interval_endpoints_eq ⟨hAS₀,hAS.2.le⟩ ⟨hBS₀,hBS.2.le⟩ hACut hBCut
  let chart := polarChart (H := H) (D := D) W x
  let c := mixedAverage rho ∘ chart
  let g := capRotationSeparation rho ∘ fun u => sampleSegment (chart u,1)
  let U (u : PolarArguments) := √((g u)^2+4*(u.1.1.1.1)^4*(chart u).2.1^2*(c u)^2)
  let weight (r : ℝ) := |c ((p,y),r*z.2.2)| * (4*r^2*z.2.2/(√H*√D*U ((p,y),r*z.2.2)))
  exact congrArg weight hEq

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
