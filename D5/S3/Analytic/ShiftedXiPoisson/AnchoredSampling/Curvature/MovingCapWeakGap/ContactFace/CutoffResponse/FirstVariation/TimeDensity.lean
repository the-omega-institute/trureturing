/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeDensity
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeDensity
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Implicit radial root and the derivative of the weighted polar density. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMixed
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeDensity

noncomputable section

set_option maxHeartbeats 3000000

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMixed

section

open Set Filter Real
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData (cutoff_radial_root_directional_derivative)


private theorem actual_cutoff_root_time_jet
    {rho k S b' : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) (z : ℝ × ℝ) :
    let A := anchorScaleCoefficient rho 1
    let H := 5*A
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    √a < S →
    let α := 7*A-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
    let E (q : ℝ × ℝ) := 7*k*H*q.1^2+(2*k*α-3*γ/k^4)*q.1*q.2+7*k*D*q.2^2 +
      (deriv W 0)*(4/3)*H*q.1^3/k
    let q := (√a*cos z.1/√H,√a*sin z.1/√D)
    let b (t : ℝ) := a+b'*t
    let C (t r : ℝ) := polarChart (H := H) (D := D) W x ((((t,k),b t),z),r)
    let c (t r : ℝ) := mixedAverage rho (C t r)
    let g (t r : ℝ) := capRotationSeparation rho (sampleSegment (C t r,1))
    let U (t r : ℝ) := √((g t r)^2+4*t^4*(C t r).2.1^2*(c t r)^2)
    let F (p : ℝ × ℝ) := energyAverage rho (C p.1 p.2) -
      p.1^2*(2*(c p.1 p.2)^2/(U p.1 p.2+g p.1 p.2))*(1-z.2^2)-b p.1
    let R (t : ℝ) := sSup {r ∈ Icc (√a/2) S | F (t,r) = 0}
    R 0 = √a ∧ HasDerivAt R ((b'-E q)/(2*√a)) 0 := by
  intro A H D a hS α γ E q b C c g U F R
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by dsimp [a]; positivity
  have hG : 0 < jointSeparation rho (0,k,k) := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk₀.ne'
    simpa [movingCap] using hG
  have hx₁ : ContDiffAt ℝ 1 x (0,k) := hx.of_le (by norm_num)
  have hContact := actual_polar_contact_data hRoot hk hW₀ hW hx₀ hx₁ z
  let lift (p : ℝ × ℝ) : PolarArguments := ((((p.1,k),b p.1),z),p.2)
  have hlift₀ (r : ℝ) : lift (0,r) = ((((0,k),a),z),r) := by simp [lift,b]
  have hlift (r : ℝ) : ContDiffAt ℝ 1 lift (0,r) := by unfold lift b; fun_prop
  have hF (r : ℝ) : ContDiffAt ℝ 1 F (0,r) := by
    have h := (hContact r).2.2.2.2.1
    rw [← hlift₀] at h
    exact h.comp (0,r) (hlift r)
  have hBase (r : ℝ) : F (0,r) = r^2-a := by
    have h := (hContact r).2.2.2.2.2
    rw [← hlift₀] at h
    exact h
  have hGap : HasDerivAt (fun t => k-W t) (-(deriv W 0)) 0 :=
    (hW.differentiableAt (by simp)).hasDerivAt.const_sub k
  have hE : HasDerivAt (fun t => energyAverage rho (C t (√a))) (E q) 0 := by
    have h := actual_energy_chart_time_jet hRoot hk hx₀ hx.continuousAt hStat
      (gap := fun t => k-W t) (sub_eq_zero.mpr hW₀.symm) hGap
      (q := q) rfl (hasDerivAt_const (0:ℝ) q)
    convert h using 1
    · rfl
    · change E q = 7*k*H*q.1^2+(2*k*α-3*γ/k^4)*q.1*q.2+7*k*D*q.2^2 -
        (-(deriv W 0))*(4/3)*H*q.1^3/k + 2*H*q.1*0 + 2*D*q.2*0
      unfold E
      ring
  have hc : ContDiffAt ℝ 1 (fun t => c t (√a)) 0 := by
    have h := (hContact (√a)).2.1
    rw [← hlift₀] at h
    exact h.comp 0 ((hlift (√a)).comp 0 (by fun_prop : ContDiffAt ℝ 1
      (fun t : ℝ => (t,√a)) 0))
  have hU : ContDiffAt ℝ 1 (fun t => U t (√a)) 0 := by
    have h := (hContact (√a)).2.2.1
    rw [← hlift₀] at h
    have hComp := h.comp 0 ((hlift (√a)).comp 0 (by fun_prop : ContDiffAt ℝ 1
      (fun t : ℝ => (t,√a)) 0))
    exact hComp
  have hU₀ : U 0 (√a) = jointSeparation rho (0,k,k) := by
    have h := (hContact (√a)).2.2.2.1
    rw [← hlift₀] at h
    exact h
  let seg (t : ℝ) := sampleSegment (C t (√a),1)
  have hSeg : ContDiffAt ℝ 1 seg 0 := by
    have hw := hW
    have htime : ContDiffAt ℝ 1 (fun t : ℝ => x (t,k)) 0 :=
      hx₁.comp 0 (by fun_prop : ContDiffAt ℝ 1 (fun t : ℝ => (t,k)) 0)
    unfold seg C polarChart sampleSegment sampleBase MovingCapWeakGap.ContactFace.UpperFaceMinimum.sampleInclusion
    dsimp only
    fun_prop (disch := assumption)
  have hSeg₀ : seg 0 = (0,k,(k,k),(k,k)) := by
    simp [seg,C,polarChart,sampleSegment,sampleBase,hW₀,hx₀]
  have hg : ContDiffAt ℝ 1 (fun t => g t (√a)) 0 := by
    have h := (cap_rotation_separation_smooth hRho hk₀).1
    rw [← hSeg₀] at h
    exact h.comp 0 hSeg
  have hg₀ : g 0 (√a) = jointSeparation rho (0,k,k) := by
    change capRotationSeparation rho (seg 0) = _
    rw [hSeg₀]
    exact (cap_rotation_separation_smooth hRho hk₀).2
  have hDen : U 0 (√a)+g 0 (√a) ≠ 0 := by rw [hU₀,hg₀]; positivity
  have hQ := (((contDiffAt_const (c := (2:ℝ))).mul (hc.pow 2)).div (hU.add hg) hDen
    |>.mul (contDiffAt_const (c := 1-z.2^2))).differentiableAt (by simp)
  have hT : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    have h := (hasDerivAt_id (0:ℝ)).pow 2
    convert h using 1
    · rfl
    · norm_num [id_eq]
  have hCorr : HasDerivAt (fun t : ℝ => t^2*(2*(c t (√a))^2/(U t (√a)+g t (√a)))*
      (1-z.2^2)) 0 0 := by
    have h := hT.mul hQ.hasDerivAt
    convert h using 1
    · funext t
      simp only [Pi.mul_apply,Pi.div_apply]
      ring
    · simp
  have hLevel : HasDerivAt b b' 0 := by
    simpa [b] using (((hasDerivAt_id (0:ℝ)).const_mul b').const_add a)
  have hFE : HasDerivAt (fun t => F (t,√a)) (E q-b') 0 := by
    have h := (hE.sub hCorr).sub hLevel
    rw [sub_zero] at h
    exact h
  have hline : HasDerivAt (fun t : ℝ => (t,√a)) (1,0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (√a))
  have hFval := (((hF (√a)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline rfl).unique hFE
  obtain ⟨hValue,hDeriv⟩ := cutoff_radial_root_directional_derivative ha hS (hF (√a))
    (fun r _ => (hF r).continuousAt) hBase
  refine ⟨hValue,?_⟩
  rw [hFval] at hDeriv
  convert hDeriv using 1
  ring

end

section

open Set Filter Real
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchVariableGeometry
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass


theorem actual_cutoff_density_time_jet
    {rho k S b' : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 1 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (z : ℝ × ℝ) {u : ℝ} (h : u = 0 ∨ sin z.1 ≠ 0) :
    let A := anchorScaleCoefficient rho 1
    let H := 5*A
    let D := radialCoefficient rho rho 1
    let a := H*D/(H+D)
    √a < S →
    let α := 7*A-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
    let E (q : ℝ × ℝ) := 7*k*H*q.1^2+(2*k*α-3*γ/k^4)*q.1*q.2+7*k*D*q.2^2 +
      (deriv W 0)*(4/3)*H*q.1^3/k
    let speed := -(k^2*α+γ/k^3)/(2*D)
    let C₁ := -deriv (fun r => mixedMovingTimeProfile rho k speed r k) k
    let q (r : ℝ) := (r*cos z.1/√H,r*sin z.1/√D)
    let G := jointSeparation rho (0,k,k)
    let J := √H*√D
    let b (t : ℝ) := a+b'*t
    let C (t r : ℝ) := polarChart (H := H) (D := D) W x ((((t,k),b t),z),r)
    let c (t r : ℝ) := mixedAverage rho (C t r)
    let g (t r : ℝ) := capRotationSeparation rho (sampleSegment (C t r,1))
    let U (t r : ℝ) := √((g t r)^2+4*t^4*(C t r).2.1^2*(c t r)^2)
    let F (p : ℝ × ℝ) := energyAverage rho (C p.1 p.2) -
      p.1^2*(2*(c p.1 p.2)^2/(U p.1 p.2+g p.1 p.2))*(1-z.2^2)-b p.1
    let R (t : ℝ) := sSup {r ∈ Icc (√a/2) S | F (t,r) = 0}
    let r' := (b'-E (q (√a)))/(2*√a)
    let q₀ := q (√a*u)
    let q' := q (r'*u)
    let c₀ := 2*D*k*q₀.2
    let c' := C₁*q₀.1+12*D*k^2*q₀.2-(deriv W 0)*(2*D*q₀.1*q₀.2)+2*D*k*q'.2
    HasDerivAt (fun t => |c t (R t*u)| * (4*(R t)^2*u/(J*U t (R t*u))))
      ((SignType.sign c₀ : ℝ)*c'*(4*(√a)^2*u/(J*G)) +
        |c₀| *((8*√a*r'*u-20*k*(√a)^2*u)/(J*G))) 0 := by
  intro A H D a hS α γ E speed C₁ q G J b C c g U F R r' q₀ q' c₀ c'
  by_cases hu : u = 0
  · subst u
    simpa using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hθ := h.resolve_left hu
  have hx := (stationary_contact_germ hRoot hk hx₀ hx hStat).1
  obtain ⟨hRho,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have ha : 0 < a := by unfold a; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk₀.ne'
    simpa [G,movingCap] using hG
  have ⟨hR₀,hR⟩ : R 0 = √a ∧ HasDerivAt R r' 0 :=
    actual_cutoff_root_time_jet (b' := b') hRoot hk hW₀ hW hx₀ hx hStat z hS
  let gap (t : ℝ) := k-W t
  have hGap₀ : gap 0 = 0 := by simp [gap,hW₀]
  have hGap : HasDerivAt gap (-(deriv W 0)) 0 :=
    (hW.differentiableAt (by simp)).hasDerivAt.const_sub k
  let dir (t : ℝ) := q (R t*u)
  have hDir₀ : dir 0 = q₀ := by
    change q (R 0*u) = q (√a*u)
    change R 0 = √a at hR₀
    rw [hR₀]
  have hDir : HasDerivAt dir q' 0 := by
    have h := hR.mul_const u
    have h1 := (h.mul_const (cos z.1)).div_const (√H)
    have h2 := (h.mul_const (sin z.1)).div_const (√D)
    exact h1.prodMk h2
  have hChart (t : ℝ) : C t (R t*u) = ((t,k,x (t,k)),gap t,dir t) := rfl
  have hc₀ : c 0 (R 0*u) = c₀ := by
    change mixedAverage rho (C 0 (R 0*u)) = c₀
    rw [hChart,hx₀,hGap₀,hDir₀,mixed_average_at_contact hRoot hk]
  have hc : HasDerivAt (fun t => c t (R t*u)) c' 0 := by
    have h := actual_moving_mixed_chart_time_jet hRoot hk hx₀ hx.continuousAt hStat hGap₀ hGap hDir₀ hDir
    convert h using 1
    · funext t
      exact congrArg (mixedAverage rho) (hChart t)
    · change c'=C₁*q₀.1+12*D*k^2*q₀.2+(-(deriv W 0))*(2*D*q₀.1*q₀.2)+2*D*k*q'.2
      unfold c'
      ring
  let X (t : ℝ) := x (t,k)
  have hX : DifferentiableAt ℝ X 0 :=
    (hx.differentiableAt (by norm_num)).comp 0
      (show DifferentiableAt ℝ (fun t : ℝ => (t,k)) 0 by fun_prop)
  let Y (t : ℝ) := X t + gap t • dir t
  have hY : DifferentiableAt ℝ Y 0 :=
    hX.add (hGap.differentiableAt.smul hDir.differentiableAt)
  have hY₀ : Y 0 = (k,k) := by simp [Y,X,hx₀,hGap₀]
  have hSeg (t : ℝ) : sampleSegment (C t (R t*u),1) = (t,k,X t,Y t) := by
    rw [hChart]
    simp [sampleSegment,sampleBase,MovingCapWeakGap.ContactFace.UpperFaceMinimum.sampleInclusion,X,Y]
  have hg₀ : g 0 (R 0*u) = G := by
    change capRotationSeparation rho (sampleSegment (C 0 (R 0*u),1)) = G
    rw [hSeg,show X 0 = (k,k) from hx₀,hY₀]
    exact (cap_rotation_separation_smooth hRho hk₀).2
  have hg : HasDerivAt (fun t => g t (R t*u)) (5*k*G) 0 := by
    apply (actual_rotated_separation_time_jet hRho hk₀.ne' hx₀ hY₀ hX.hasDerivAt hY.hasDerivAt).congr_of_eventuallyEq
    filter_upwards with t
    exact congrArg (capRotationSeparation rho) (hSeg t)
  let h (t : ℝ) := 4*(gap t)^2*(c t (R t*u))^2
  have hh : DifferentiableAt ℝ h 0 := by
    unfold h
    exact ((hGap.differentiableAt.pow 2).const_mul 4).mul (hc.differentiableAt.pow 2)
  have ht : HasDerivAt (fun t : ℝ => t^4) 0 0 := by
    have h₁ := (hasDerivAt_id (0:ℝ)).pow 4
    convert h₁ using 1
    · rfl
    · norm_num [id_eq]
  let Q (t : ℝ) := (g t (R t*u))^2 + t^4*h t
  have hQ₀ : Q 0 = G^2 := by simp [Q,hg₀]
  have hQ : HasDerivAt Q (2*G*(5*k*G)) 0 := by
    have hr := (hg.pow 2).add (ht.mul hh.hasDerivAt)
    convert hr using 1
    simp [hg₀]
  have hU₀ : U 0 (R 0*u) = G := by
    change √(g 0 (R 0*u)^2 + 4*0^4*(C 0 (R 0*u)).2.1^2*(c 0 (R 0*u))^2) = G
    simp [hg₀,sqrt_sq hG.le]
  have hU : HasDerivAt (fun t => U t (R t*u)) (5*k*G) 0 := by
    have hU' := hQ.sqrt (by rw [hQ₀]; positivity)
    rw [hQ₀,sqrt_sq hG.le] at hU'
    convert hU' using 1
    · funext t
      change U t (R t*u) = √(Q t)
      congr 1
      have hVal : (C t (R t*u)).2.1 = gap t := rfl
      dsimp [U,Q,h]
      rw [hVal]
      ring
    · field_simp [hG.ne'] <;> ring
  have hcNZ : c 0 (R 0*u) ≠ 0 := by
    rw [hc₀]
    have hqa : q₀.2 ≠ 0 := div_ne_zero
      (mul_ne_zero (mul_ne_zero (sqrt_ne_zero'.mpr ha) hu) hθ) (by positivity)
    exact mul_ne_zero (by positivity) hqa
  have hAbs : HasDerivAt (fun t => |c t (R t*u)|) ((SignType.sign c₀ : ℝ)*c') 0 := by
    have h := (hasDerivAt_abs hcNZ).comp 0 hc
    rw [hc₀] at h
    exact h
  change R 0 = √a at hR₀
  have hRad : HasDerivAt R r' 0 := hR
  have hNumer : HasDerivAt (fun t => 4*(R t)^2*u) (8*√a*r'*u) 0 := by
    have h := ((hRad.pow 2).const_mul 4).mul_const u
    convert h using 1
    change 8*√a*r'*u = (4*(2*(R 0)^(2-1)*r'))*u
    rw [hR₀]
    ring
  have hDen : HasDerivAt (fun t => J*U t (R t*u)) (J*(5*k*G)) 0 :=
    hU.const_mul J
  have hFrac : HasDerivAt (fun t => 4*(R t)^2*u/(J*U t (R t*u)))
      ((8*√a*r'*u-20*k*(√a)^2*u)/(J*G)) 0 := by
    have h := hNumer.div hDen (by simp [hU₀,hG.ne',hJ.ne'])
    rw [hU₀,hR₀] at h
    convert h using 1
    field_simp [hG.ne',hJ.ne']
    ring
  have hResult := hAbs.mul hFrac
  convert hResult using 1
  rw [hc₀,hU₀,hR₀]

end

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeDensity
