/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeMixed
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeMixed
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Time derivatives of the actual rotated mixed weight and separation along the sampled depths. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMixed

noncomputable section

set_option maxHeartbeats 3000000

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapWeakGap MovingCapWeakGap.ContactProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope (movingCap_hasDerivAt)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile (movingScaledMixed)
open scoped D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity

private theorem moving_anchor_mixed_time_jet {rho k r q : ℝ} (hRho : rho ∈ Ioo 0 1) :
    let delta := q-k
    let n := -76+106*rho-72*rho^2
    let p := 24*rho^3-42*rho^2+20*rho-8
    let B := rho*n/(2*(1-rho)^2)
    let C := -(53-72*rho)*rho^2/(2*(1-rho)^2)-2*B*rho/(1-rho)
    HasDerivAt (fun t => movingScaledMixed rho (movingCap rho (t,k,r,q)) t k r q)
      (r*(B*delta*(k+6*q)+C*delta^2+r^2*p/(2*(1-rho)^2))) 0 := by
  intro δ n p B C
  let c (t : ℝ) := movingCap rho (t,k,r,q)
  let m (t : ℝ) := 1-t*q
  let x (t : ℝ) := c t*m t
  let u (t : ℝ) := c t*δ
  let j (t : ℝ) := t*r/m t
  let a (t : ℝ) := n-(53-72*rho)*t*u t-24*(t*u t)^2
  let K (t : ℝ) := 24*(x t)^3-42*(x t)^2+20*x t-8
  have hc : HasDerivAt c (rho*k) 0 := movingCap_hasDerivAt _ _
  have hm : HasDerivAt m (-q) 0 := by
    simpa [m] using ((hasDerivAt_id (0:ℝ)).mul_const q).const_sub 1
  have hc₀ : c 0 = rho := by simp [c,movingCap]
  have hm₀ : m 0 = 1 := by simp [m]
  have hx₀ : x 0 = rho := by simp [x,hc₀,hm₀]
  have hu₀ : u 0 = rho*δ := by simp [u,hc₀]
  have hj₀ : j 0 = 0 := by simp [j]
  have ha₀ : a 0 = n := by simp [a]
  have hK₀ : K 0 = p := by simp [K,hx₀,p]
  have hx : HasDerivAt x (-rho*δ) 0 := by
    convert hc.mul hm using 1
    rw [hc₀,hm₀]
    dsimp [δ]
    ring
  have hu : HasDerivAt u (rho*k*δ) 0 := hc.mul_const δ
  have hjD : DifferentiableAt ℝ j 0 := by
    exact (((differentiableAt_id (x := (0:ℝ))).mul_const r).div hm.differentiableAt (by simp [hm₀]))
  let time := hasDerivAt_id (0:ℝ)
  have ha : HasDerivAt a (-(53-72*rho)*rho*δ) 0 := by
    have h := (((time.mul (hu.const_mul (53-72*rho))).const_sub n).sub
      (((time.mul hu).pow 2).const_mul 24))
    convert h using 1
    · funext t
      simp [a,id_eq,Pi.pow_apply,Pi.mul_apply]
      ring
    · simp [hu₀,Pi.mul_apply]
      ring
  have hK : DifferentiableAt ℝ K 0 := by
    have h := hx.differentiableAt
    unfold K
    fun_prop (disch := assumption)
  have hM : DifferentiableAt ℝ (fun t => r^2*K t/(m t)^2) 0 := by
    have hmD := hm.differentiableAt
    fun_prop (disch := simp [hm₀])
  have hTm : HasDerivAt (fun t : ℝ => t*(r^2*K t/(m t)^2)) (r^2*p) 0 := by
    have h := time.mul hM.hasDerivAt
    change HasDerivAt (fun t : ℝ => t*(r^2*K t/(m t)^2)) _ 0 at h
    simpa [hK₀,hm₀] using h
  have hE : DifferentiableAt ℝ (fun t => r^4*(x t)^2/(m t)^4) 0 := by
    have hmD := hm.differentiableAt
    have hxD := hx.differentiableAt
    fun_prop (disch := simp [hm₀])
  have hTe : HasDerivAt (fun t : ℝ => t^3*(r^4*(x t)^2/(m t)^4)) 0 0 := by
    have h := (time.pow 3).mul hE.hasDerivAt
    change HasDerivAt (fun t : ℝ => t^3*(r^4*(x t)^2/(m t)^4)) _ 0 at h
    simpa using h
  let den (t : ℝ) := 2*(m t)^6*(1-x t)^2*(1-(j t)^2)^4
  have hDen₀ : den 0 = 2*(1-rho)^2 := by simp [den,hm₀,hx₀,hj₀]
  have hO : (1-rho) ≠ 0 := (sub_pos.mpr hRho.2).ne'
  have hDenNe : den 0 ≠ 0 := by
    rw [hDen₀]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hO)
  have hDen : HasDerivAt den
      (-12*q*(1-rho)^2+4*(1-rho)*rho*δ) 0 := by
    have h := ((((hm.pow 6).const_mul 2).mul ((hx.const_sub 1).pow 2)).mul
      (((hjD.hasDerivAt.pow 2).const_sub 1).pow 4))
    convert h using 1
    simp only [Pi.pow_apply,Pi.mul_apply,hm₀,hx₀,hj₀]
    norm_num
    ring
  have hResult := (((((hu.mul ha).add hTm).sub hTe).const_mul r).div hDen hDenNe)
  convert hResult using 1
  · funext t
    change moving_anchor_mixed% rho (c t) t k r q = _
    simp [δ,n,a,K,j,x,u,m,den,p,Pi.mul_apply]
    ring
  · simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,hu₀,ha₀,hDen₀,zero_mul,zero_pow
      (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (3:ℕ) ≠ 0),add_zero,sub_zero]
    dsimp [B,C]
    field_simp [hO]
    ring

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap JointDirectionReduction WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap.ContactProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction (outerScaledMixed)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSlope (movingCap_hasDerivAt)

private theorem moving_outer_mixed_time_jet {rho k r q : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    HasDerivAt (fun t => outerScaledMixed (movingCap rho (t,k,r,q)) (t,r,q))
      (-(fderiv ℝ (outerResidue rho) (1,1) (1,1))/(4*r^2)) 0 := by
  let c (t : ℝ) := movingCap rho (t,k,r,q)
  let m (t : ℝ) := 1-t*q
  let g (t : ℝ) := t*r
  let z (t : ℝ) := depths (t,r,q)
  let point (t : ℝ) := (c t,z t)
  let p₀ : ℝ × (ℝ × ℝ) := (rho,1,1)
  have hc : HasDerivAt c (rho*k) 0 := movingCap_hasDerivAt _ _
  have hm : HasDerivAt m (-q) 0 := by
    simpa [m] using ((hasDerivAt_id (0:ℝ)).mul_const q).const_sub 1
  have hg : HasDerivAt g r 0 := by simpa [g] using (hasDerivAt_id (0:ℝ)).mul_const r
  have hz : HasDerivAt z (-q-r,-q+r) 0 := (hm.sub hg).prodMk (hm.add hg)
  have hPt := hc.prodMk hz
  have hP₀ : (c 0,z 0) = p₀ := by simp [c,z,movingCap,depths,p₀]
  have hg₀ : g 0 = 0 := by simp [g]
  let e₁ : ℝ × ℝ := (1,0)
  let e₂ : ℝ × ℝ := (0,1)
  let F (e : ℝ × ℝ) (p : ℝ × (ℝ × ℝ)) := fderiv ℝ (outerResidue p.1) p.2 e
  let S (e : ℝ × ℝ) (p : ℝ × (ℝ × ℝ)) :=
    iteratedFDeriv ℝ 2 (outerResidue p.1) p.2 (fun _ => e)
  have hParts (e : ℝ × ℝ) : DifferentiableAt ℝ (F e ∘ point) 0 ∧
      DifferentiableAt ℝ (S e ∘ point) 0 := by
    obtain ⟨_,_,hF,hS⟩ := regularizedHessian_smooth_in_cap hRho e
    have h1 : DifferentiableAt ℝ (F e) p₀ := hF.differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ (S e) p₀ := hS.differentiableAt (by norm_num)
    exact ⟨(h1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPt hP₀.symm).differentiableAt,
      (h2.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPt hP₀.symm).differentiableAt⟩
  have hSec := (hParts e₂).2.hasDerivAt.sub (hParts e₁).2.hasDerivAt
  have hFst := (hParts e₂).1.hasDerivAt.add (hParts e₁).1.hasDerivAt
  have hd2 := ((hg.pow 2).div_const 2).mul hSec
  have hd1 := (hg.div_const 2).mul hFst
  have h := (hd2.sub hd1).div_const (2*r^3)
  convert h using 1
  · funext t
    unfold outerScaledMixed regularizedHessian
    have hG : halfGap (depths (t,r,q)) = g t := by unfold halfGap depths g; ring
    rw [hG]
    change _ = ((g t)^2/2*(S e₂ (point t)-S e₁ (point t)) -
      g t/2*(F e₂ (point t)+F e₁ (point t)))/(2*r^3)
    simp only [F,S,e₁,e₂,point,c,z,halfGap]
    ring
  · have hp : point 0 = p₀ := hP₀
    simp only [Pi.pow_apply,hg₀, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, zero_mul,
      add_zero, zero_add, zero_sub, Function.comp_apply,hp]
    have hF : F e₂ p₀+F e₁ p₀ = fderiv ℝ (outerResidue rho) (1,1) (1,1) := by
      dsimp [F,p₀]
      rw [← map_add]
      congr 1
      ext <;> norm_num [e₁,e₂]
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, hp]
    rw [hF]
    norm_num
    field_simp [hr]
    norm_num

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity (moving_joint_mixed_smooth)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement
  (mixed_at_zero)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchSmallExcess (radial_mixed_identity)

noncomputable def mixedMovingTimeProfile (rho k speed r q : ℝ) : ℝ :=
  let δ := q-k
  let n := -76+106*rho-72*rho^2
  let p := 24*rho^3-42*rho^2+20*rho-8
  let B := rho*n/(2*(1-rho)^2)
  let C := -(53-72*rho)*rho^2/(2*(1-rho)^2)-2*B*rho/(1-rho)
  let D := radialCoefficient rho rho 1
  r*(B*δ*(k+6*q)+C*δ^2+r^2*p/(2*(1-rho)^2)) -
    (fderiv ℝ (outerResidue rho) (1,1) (1,1))/(4*r^2) -
    2*D*((-k^2)*δ+r*speed)

private theorem moving_cap_mixed_along_stationary_velocity {rho k r q speed : ℝ}
    {z : ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (hRho : rho ∈ Ioo 0 1) (hr : r ≠ 0)
    (hz₀ : z 0 = (r,q)) (hz : HasDerivAt z (-k^2,speed) 0) :
    HasDerivAt (fun t => capMix rho (t,k,z t)) (mixedMovingTimeProfile rho k speed r q) 0 := by
  let D := radialCoefficient rho rho 1
  let P (p : ℝ × (ℝ × ℝ)) := capMix rho (p.1,k,p.2)
  let o : ℝ × (ℝ × ℝ) := (0,r,q)
  let v : ℝ × ℝ := (-k^2,speed)
  have hP : DifferentiableAt ℝ P o := by
    let lift (p : ℝ × (ℝ × ℝ)) : Param := (p.1,k,p.2)
    have hLift : ContDiffAt ℝ 3 lift o := by unfold lift; fun_prop
    have hSmooth : ContDiffAt ℝ 3 (capMix rho) (lift o) :=
      moving_joint_mixed_smooth (w := k) (q := q) hRho hr
    exact (hSmooth.comp o hLift).differentiableAt (by simp)
  have hCombined := hP.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0:ℝ)).prodMk hz) (by simp [o,hz₀])
  have hTime := hP.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 (r,q)))
  have hFixed := (moving_anchor_mixed_time_jet (k := k) (r := r) (q := q) hRho).add
    (moving_outer_mixed_time_jet (k := k) (q := q) hRho hr)
  have hFix := hTime.unique hFixed
  have hZ (z : ℝ × ℝ) : P (0,z) = -(2*D)*z.1*(z.2-k) := by
    change movingJointMixed rho (movingCap rho (0,k,z.1,z.2)) k (0,z.1,z.2) = _
    rw [mixed_at_zero]
    have h := radial_mixed_identity hRoot hRho
    calc
      _ = -(-rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2))*z.1*(z.2-k) := by ring
      _ = _ := by rw [h]
  let lift (s : ℝ) : ℝ × (ℝ × ℝ) := (0,(r,q)+s • v)
  have hLift : HasDerivAt lift (0,v) 0 := by
    simpa only [lift,id_eq,one_smul] using
      ((hasDerivAt_const 0 (0:ℝ)).prodMk
        (((hasDerivAt_id (0:ℝ)).smul_const v).const_add (r,q)))
  have hAlong := hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLift (by simp [o,lift])
  have he : P ∘ lift = fun s => -(2*D)*(r+s*v.1)*(q+s*v.2-k) := by
    funext s
    change P (0,(r,q)+s • v) = _
    rw [hZ]
    rfl
  rw [he] at hAlong
  have hFirst : HasDerivAt (fun s => r+s*v.1) v.1 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add r)
  have hSecond : HasDerivAt (fun s => q+s*v.2-k) v.2 0 := by
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add q).sub_const k)
  have hDepth := hAlong.unique (((hFirst.const_mul (-(2*D))).mul hSecond))
  have hSplit : ((1,v) : ℝ × (ℝ × ℝ)) = (1,0)+(0,v) := by simp
  change HasDerivAt _ (fderiv ℝ P o (1,v)) 0 at hCombined
  rw [hSplit,map_add,hFix,hDepth] at hCombined
  convert hCombined using 1
  · rfl
  · simp only [mixedMovingTimeProfile,v,D,zero_mul,add_zero]
    ring

private theorem mixed_moving_time_profile_second_axis {rho k speed : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (hRho : rho ∈ Ioo 0 1) :
    HasDerivAt (fun q => mixedMovingTimeProfile rho k speed k q)
      (-(12*radialCoefficient rho rho 1*k^2)) k := by
  let D := radialCoefficient rho rho 1
  let n := -76+106*rho-72*rho^2
  let p := 24*rho^3-42*rho^2+20*rho-8
  let B := rho*n/(2*(1-rho)^2)
  let C := -(53-72*rho)*rho^2/(2*(1-rho)^2)-2*B*rho/(1-rho)
  let E := (fderiv ℝ (outerResidue rho) (1,1) (1,1))/(4*k^2)
  have hB : B = -(2*D) := by
    calc
      B = -(-rho*n/(2*(1-rho)^2)) := by dsimp [B]; ring
      _ = -(2*D) := congrArg Neg.neg (radial_mixed_identity hRoot hRho)
  have hDelta := (hasDerivAt_id k).sub_const k
  have hBump := ((hasDerivAt_id k).const_mul 6).const_add k
  have hProduct := ((hDelta.const_mul B).mul hBump).add ((hDelta.pow 2).const_mul C)
  have hAnchor := ((hProduct.add_const (k^2*p/(2*(1-rho)^2))).const_mul k).sub_const E
  have h := hAnchor.sub (((hDelta.const_mul (-k^2)).add_const (k*speed)).const_mul (2*D))
  convert h using 1
  · rfl
  · simp only [id_eq,sub_self,mul_zero,zero_mul,zero_add,add_zero,mul_one]
    rw [hB]
    ring

end

section

open Real

private theorem rotation_mixed_time_derivative
    {refMixed sampleMixed refGap sampleSep : ℝ → ℝ}
    {m' n' g' j' G : ℝ}
    (hG : 0 < G) (hm₀ : refMixed 0 = 0) (hg₀ : refGap 0 = G)
    (hj₀ : sampleSep 0 = G)
    (hm : HasDerivAt refMixed m' 0) (hn : HasDerivAt sampleMixed n' 0)
    (hg : HasDerivAt refGap g' 0) (hj : HasDerivAt sampleSep j' 0) :
    let norm (t : ℝ) := √((t^2*refMixed t)^2+(refGap t)^2)
    let u (t : ℝ) := -refMixed t/norm t
    let v (t : ℝ) := refGap t/norm t
    HasDerivAt (fun t => -sampleSep t*u t*v t+sampleMixed t*((t^2*u t)^2-(v t)^2))
      (m'-n') 0 := by
  intro N u v
  have hT₂ : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    convert (hasDerivAt_id (0:ℝ)).pow 2 using 1
    · rfl
    · norm_num
  have hnz : N 0 = G := by simp [N,hg₀,Real.sqrt_sq_eq_abs,abs_of_pos hG]
  have hp : HasDerivAt (fun t : ℝ => t^2*refMixed t) 0 0 := by
    have h := hT₂.mul hm
    change HasDerivAt (fun t : ℝ => t^2*refMixed t) _ 0 at h
    simpa using h
  have hArg : ((0:ℝ)^2*refMixed 0)^2+(refGap 0)^2 ≠ 0 := by
    simp [hg₀,hG.ne']
  have hSq : HasDerivAt (fun t : ℝ => (t^2*refMixed t)^2+(refGap t)^2)
      (2*G*g') 0 := by
    have hLeft : HasDerivAt (fun t : ℝ => (t^2*refMixed t)^2) 0 0 := by
      convert hp.pow 2 using 1
      simp
    have hRight : HasDerivAt (fun t : ℝ => (refGap t)^2) (2*G*g') 0 := by
      convert hg.pow 2 using 1
      simp [hg₀]
    convert hLeft.add hRight using 1
    simp
  have hRoot := hSq.sqrt hArg
  have hN : HasDerivAt N g' 0 := by
    convert hRoot using 1
    simp only [Pi.add_apply, Pi.pow_apply, zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_mul, zero_add, add_zero, hg₀, Real.sqrt_sq_eq_abs, abs_of_pos hG]
    norm_num
    field_simp [hG.ne']
  have hNe : N 0 ≠ 0 := hnz.symm ▸ hG.ne'
  have hU : HasDerivAt u (-m'/G) 0 := by
    have hNeg : HasDerivAt (fun t => -refMixed t) (-m') 0 := by
      simpa only [neg_one_mul] using hm.const_mul (-1)
    convert hNeg.div hN hNe using 1
    simp [hm₀,hnz,div_pow,hG.ne']
    field_simp [hG.ne']
  have hV : HasDerivAt v 0 0 := by
    convert HasDerivAt.div hg hN hNe using 1
    simp [hg₀,hnz,mul_comm]
  have hu₀ : u 0 = 0 := by simp [u,hm₀]
  have hv₀ : v 0 = 1 := by simp [v,hg₀,hnz,hG.ne']
  have hTU := (hT₂.mul hU)
  have hNeg : HasDerivAt (fun t => -sampleSep t) (-j') 0 := by
    simpa only [neg_one_mul] using hj.const_mul (-1)
  have h := ((hNeg.mul hU).mul hV).add (hn.mul ((hTU.pow 2).sub (hV.pow 2)))
  convert h using 1
  simp [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, hj₀, hu₀, hv₀, hG.ne']
  field_simp [hG.ne']
  exact sub_eq_add_neg _ _

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry (axis_coordinates_smooth)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement
  (mixed_at_zero separation_at_zero)

private theorem actual_rotated_mixed_time_at_offset
    {rho k r q speed : ℝ} {x z : ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0) (hRho : rho ∈ Ioo 0 1)
    (hk : k ≠ 0) (hr : r ≠ 0)
    (hx₀ : x 0 = (k,k)) (hz₀ : z 0 = (r,q))
    (hx : HasDerivAt x (-k^2,speed) 0) (hz : HasDerivAt z (-k^2,speed) 0) :
    HasDerivAt (fun t => scaledRotatedMixed rho k (t,x t,z t))
      (mixedMovingTimeProfile rho k speed k k-mixedMovingTimeProfile rho k speed r q) 0 := by
  let G := jointSeparation rho (0,k,k)
  let P (t : ℝ) : Param := (t,k,x t)
  let Q (t : ℝ) : Param := (t,k,z t)
  let o : Param := (0,k,k,k)
  let s : Param := (0,k,r,q)
  have hP : HasDerivAt P (1,0,(-k^2,speed)) 0 :=
    (hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 k).prodMk hx)
  have hQ : HasDerivAt Q (1,0,(-k^2,speed)) 0 :=
    (hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 k).prodMk hz)
  have hP₀ : P 0 = o := by simp [P,o,hx₀]
  have hQ₀ : Q 0 = s := by simp [Q,s,hz₀]
  have hG : 0 < G := by
    obtain ⟨_,_,h,_⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk
    simpa [G,movingCap] using h
  have hMix₀ : capMix rho (P 0) = 0 := by
    rw [hP₀]
    change movingJointMixed rho (movingCap rho (0,k,k,k)) k (0,k,k) = 0
    rw [mixed_at_zero]
    ring
  have hSep₀ : capSep rho (Q 0) = G := by
    rw [hQ₀]
    exact separation_at_zero hRho.2
  have hGap₀ : axisGap rho (P 0) = G := by
    rw [hP₀]
    have h : capSep rho o = G := separation_at_zero hRho.2
    simp only [axisGap,o,zero_pow (by decide : (4:ℕ) ≠ 0),zero_mul,add_zero]
    exact h
  have hMix := moving_cap_mixed_along_stationary_velocity hRoot hRho hk hx₀ hx
  have hSamp := moving_cap_mixed_along_stationary_velocity hRoot hRho hr hz₀ hz
  change HasDerivAt (capMix rho ∘ P) _ 0 at hMix
  change HasDerivAt (capMix rho ∘ Q) _ 0 at hSamp
  have hSepSmooth : ContDiffAt ℝ 3 (capSep rho) s :=
    (moving_joint_profile_smooth (w := k) (q := q) hRho hr).2.1
  have hSep := ((hSepSmooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hQ hQ₀.symm)
  have hGapSmooth : ContDiffAt ℝ 3 (axisGap rho) o := by
    obtain ⟨hSep,_,_,_⟩ := axis_coordinates_smooth hRho hk
    obtain ⟨_,_,_,hGain⟩ := moving_joint_profile_smooth (w := k) (q := k) hRho hk
    have hTime : ContDiffAt ℝ 3 (fun p : Param => p.1) o := by fun_prop
    unfold axisGap
    exact hSep.add ((hTime.pow 4).mul hGain)
  have hGap := ((hGapSmooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hP hP₀.symm)
  have h := rotation_mixed_time_derivative hG hMix₀ hGap₀ hSep₀ hMix hSamp hGap hSep
  exact h

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

private theorem actual_centered_mixed_time_jet
    {rho k : ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (q : ℝ × ℝ) :
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let α := 7*A-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
    let speed := -(k^2*α+γ/k^3)/(2*D)
    let C₁ := -deriv (fun r => mixedMovingTimeProfile rho k speed r k) k
    HasDerivAt (fun t => mixedAverage rho ((t,k,x (t,k)),0,q))
      (C₁*q.1+12*D*k^2*q.2) 0 := by
  intro A D α γ speed C₁
  obtain ⟨hRho,_,_,_,hkPos,_,_⟩ := moving_stationary_branch hRoot hk
  let chart (p : ℝ × ℝ) : ChartParameter := ((p.1,k,x (p.1,k)),p.2,q)
  let F := mixedAverage rho ∘ chart
  let o : ℝ × ℝ := (0,0)
  have hChart₀ : chart o = ((0,k,k,k),0,q) := by simp [chart,o,hx₀]
  have hChart : ContDiffAt ℝ 1 chart o := by
    have hLift : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.1,k)) o := by fun_prop
    have hX : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => x (p.1,k)) o :=
      (hx.of_le (by simp : (1 : WithTop ℕ∞) ≤ 2)).comp o hLift
    have hLeft : ContDiffAt ℝ 1 (Prod.fst : ℝ × ℝ → ℝ) o := by fun_prop
    have hRight : ContDiffAt ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) o := by fun_prop
    exact (hLeft.prodMk (contDiffAt_const.prodMk hX)).prodMk
      (hRight.prodMk contDiffAt_const)
  have hF : ContDiffAt ℝ 1 F o := by
    have hMix : ContDiffAt ℝ 1 (mixedAverage rho) (chart o) := by
      rw [hChart₀]
      exact actual_mixed_has_smooth_derivative_average hRho hkPos.ne' q
    exact hMix.comp o hChart
  let timeAt (d : ℝ) := fderiv ℝ F (0,d) (1,0)
  have hContinuous : ContinuousAt timeAt 0 := by
    have hFlip : Continuous fun d : ℝ => ((0:ℝ),d) := by fun_prop
    have h := (hF.continuousAt_fderiv (by simp)).comp_of_eq hFlip.continuousAt rfl
    exact h.clm_apply continuousAt_const
  have hQuot := hChart.continuousAt.tendsto.eventually (by
    rw [hChart₀]
    exact full_chart_quotients_match_averages hRho hkPos.ne' q)
  have hTP : Continuous fun p : ℝ × ℝ => (p.1,k) := by fun_prop
  have hExact : ∀ᶠ p in 𝓝 o, p.2 ≠ 0 → F p =
      scaledRotatedMixed rho k (p.1,x (p.1,k),x (p.1,k)+p.2 • q)/p.2 := by
    filter_upwards [hQuot,hTP.continuousAt.tendsto.eventually hStat] with p hp hS
    intro hd
    exact (hp hd hS).2.symm
  obtain ⟨U,hEq,hOpen,hU₀⟩ := mem_nhds_iff.mp hExact
  have hVel : HasDerivAt (fun t => x (t,k)) (-k^2,speed) 0 := by
    have h := (stationary_branch_time_jet hRoot hk hx₀ hx.continuousAt hStat).self_of_nhds
    convert h using 1
    simp only [speed,A,D,α,γ]
    congr 1
    ring
  let J (z : ℝ × ℝ) := mixedMovingTimeProfile rho k speed z.1 z.2
  let center : ℝ × ℝ := (k,k)
  have hLine : Tendsto (fun d : ℝ => ((0:ℝ),d)) (𝓝 0) (𝓝 o) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hR : ∀ᶠ d : ℝ in 𝓝 (0:ℝ), k+d*q.1 ≠ 0 := by
    exact (show ContinuousAt (fun d : ℝ => k+d*q.1) 0 by fun_prop).eventually_ne
      (by simpa using hkPos.ne')
  have hMatch : timeAt =ᶠ[𝓝[≠] 0]
      fun d => (J center-J (center+d • q))/d := by
    filter_upwards [
      (hLine.eventually (hOpen.mem_nhds hU₀)).filter_mono nhdsWithin_le_nhds,
      (hLine.eventually (hF.eventually (by simp))).filter_mono nhdsWithin_le_nhds,
      hR.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with d hdU hdDiff hr hd
    have hd0 : d ≠ 0 := hd
    let shift (t : ℝ) := x (t,k)+d • q
    have hShift₀ : shift 0 = (k+d*q.1,k+d*q.2) := by
      ext <;> simp [shift,hx₀,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    have hShift : HasDerivAt shift (-k^2,speed) 0 := hVel.add_const (d • q)
    have hRaw := (actual_rotated_mixed_time_at_offset hRoot hRho hkPos.ne' hr
      hx₀ hShift₀ hVel hShift).div_const d
    have hT : HasDerivAt (fun t : ℝ => (t,d)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 d)
    have hActual := (hdDiff.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hT
    have hMatched : HasDerivAt (fun t => F (t,d))
        ((J center-J (center+d • q))/d) 0 := by
      have h' := hRaw.congr_of_eventuallyEq (show (fun t => F (t,d)) =ᶠ[𝓝 0]
          fun t => scaledRotatedMixed rho k (t,x (t,k),shift t)/d by
        filter_upwards [hT.continuousAt.tendsto.eventually (hOpen.mem_nhds hdU)] with t ht
        exact hEq ht hd0)
      convert h' using 1
    exact hActual.unique hMatched
  have hJ : DifferentiableAt ℝ J center := by
    unfold J mixedMovingTimeProfile
    dsimp only
    fun_prop (disch := exact mul_ne_zero (by norm_num) (pow_ne_zero _ hkPos.ne'))
  have hPath : HasDerivAt (fun d : ℝ => center+d • q) q 0 := by
    simpa [id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const q).const_add center
  have hFun := hJ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPath (by simp)
  have hLim : Tendsto (fun d => (J center-J (center+d • q))/d)
      (𝓝[≠] 0) (𝓝 (-(fderiv ℝ J center q))) := by
    have h := hFun.tendsto_slope.neg
    convert h using 1
    funext d
    simp only [slope,Function.comp_apply,zero_smul,add_zero,sub_zero,smul_eq_mul,vsub_eq_sub]
    ring
  have hTimeZero : timeAt 0 = -(fderiv ℝ J center q) :=
    tendsto_nhds_unique hContinuous.continuousWithinAt (hLim.congr' hMatch.symm)
  have hE₁ : (fderiv ℝ J center) (1,0) = -C₁ := by
    have hAxis : HasDerivAt (fun r : ℝ => (r,k)) (1,0) k :=
      (hasDerivAt_id k).prodMk (hasDerivAt_const k k)
    have h := (hJ.hasFDerivAt.comp_hasDerivAt_of_eq k hAxis rfl).deriv
    change deriv (fun r => mixedMovingTimeProfile rho k speed r k) k = _ at h
    simpa [C₁] using h.symm
  have hE₂ : (fderiv ℝ J center) (0,1) = -(12*D*k^2) := by
    have hAxis : HasDerivAt (fun r : ℝ => (k,r)) (0,1) k :=
      (hasDerivAt_const k k).prodMk (hasDerivAt_id k)
    exact (hJ.hasFDerivAt.comp_hasDerivAt_of_eq k hAxis rfl).unique
      (mixed_moving_time_profile_second_axis (k := k) (speed := speed) hRoot hRho)
  have hBasis : q = q.1 • ((1,0) : ℝ × ℝ)+q.2 • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  have hValue : timeAt 0 = C₁*q.1+12*D*k^2*q.2 := by
    rw [hTimeZero]
    conv_lhs => arg 1; arg 2; rw [hBasis]
    rw [map_add,map_smul,map_smul,hE₁,hE₂]
    simp only [smul_eq_mul]
    ring
  have hAxis : HasDerivAt (fun t : ℝ => (t,(0:ℝ))) (1,0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
  have hResult := (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hAxis rfl
  change HasDerivAt _ (timeAt 0) 0 at hResult
  rw [hValue] at hResult
  exact hResult

end

section

open Set Filter Real
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchSmallExcess
open MovingCapWeakGap.ContactBranchJointGeometry
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TransverseData (zero_scale_rotation_data)

private theorem actual_mixed_offset_jet {rho k : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (q : ℝ × ℝ) :
    HasDerivAt (fun d => mixedAverage rho ((0,k,k,k),d,q))
      (2*radialCoefficient rho rho 1*q.1*q.2) 0 := by
  obtain ⟨hRho,_,_,_,hkPos,_,_,_,s,hs₀,_,hsg,_,_⟩ := moving_stationary_branch hRoot hk
  have hStationary : movingGradient rho ((0,k),(k,k)) = 0 := by
    simpa only [hs₀] using hsg.self_of_nhds
  let D := radialCoefficient rho rho 1
  let j (d : ℝ) : ChartParameter := ((0,k,k,k),d,q)
  let rat (d : ℝ) := 2*D*(k+d*q.1)*q.2
  have hRat : HasDerivAt rat (2*D*q.1*q.2) 0 := by
    have h := ((((hasDerivAt_id (0:ℝ)).mul_const q.1).const_add k).const_mul (2*D)).mul_const q.2
    simpa [rat] using h
  have hj : ContinuousAt j 0 := by unfold j; fun_prop
  have hGerm := hj.tendsto.eventually (full_chart_quotients_match_averages hRho hkPos.ne' q)
  apply hRat.congr_of_eventuallyEq
  filter_upwards [hGerm] with d hd
  by_cases hdn : d = 0
  · subst d
    exact (mixed_average_at_contact hRoot hk q).trans (by dsimp [rat,D]; ring)
  · change mixedAverage rho (j d) = rat d
    rw [show mixedAverage rho (j d) = scaledRotatedMixed rho k
      (0,(k,k),(k,k)+d • q)/d from (hd hdn hStationary).2.symm]
    have ht := (zero_scale_rotation_data (w := k) (u := (k,k)+d • q) hRho hkPos.ne').2
    change scaledRotatedMixed rho k (0,(k,k),(k,k)+d • q) = _ at ht
    have hB : -(rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2)) = 2*D := by
      calc
        _ = -rho*(-76+106*rho-72*rho^2)/(2*(1-rho)^2) := by ring
        _ = _ := radial_mixed_identity hRoot hRho
    rw [ht,hB]
    simp only [rat,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp [hdn]
    ring

private theorem actual_mixed_chart_time_jet
    {rho k s : ℝ} {x : ℝ × ℝ → ℝ × ℝ} {gap : ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hGap₀ : gap 0 = 0) (hGap : HasDerivAt gap s 0) (q : ℝ × ℝ) :
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let α := 7*A-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
    let speed := -(k^2*α+γ/k^3)/(2*D)
    let C₁ := -deriv (fun r => mixedMovingTimeProfile rho k speed r k) k
    HasDerivAt (fun t => mixedAverage rho ((t,k,x (t,k)),gap t,q))
      (C₁*q.1+12*D*k^2*q.2+s*(2*D*q.1*q.2)) 0 := by
  intro A D α γ speed C₁
  obtain ⟨hRho,_,_,_,hkPos,_,_⟩ := moving_stationary_branch hRoot hk
  let p₀ : ChartParameter := ((0,k,k,k),0,q)
  let L := fderiv ℝ (mixedAverage rho) p₀
  have hSmooth : ContDiffAt ℝ 1 (mixedAverage rho) p₀ :=
    actual_mixed_has_smooth_derivative_average hRho hkPos.ne' q
  have hL := (hSmooth.differentiableAt (by simp)).hasFDerivAt
  let base (t : ℝ) : ℝ × ℝ × ℝ × ℝ := (t,k,x (t,k))
  have hBase₀ : base 0 = (0,k,k,k) := by simp [base,hx₀]
  have hX : DifferentiableAt ℝ (fun t : ℝ => x (t,k)) 0 := by
    have hPath : HasDerivAt (fun t : ℝ => (t,k)) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 k)
    exact (hx.differentiableAt (by simp)).comp 0 hPath.differentiableAt
  have hBase : HasDerivAt base (deriv base 0) 0 := by
    have hkD : DifferentiableAt ℝ (fun _ : ℝ => k) 0 := differentiableAt_const k
    exact (differentiableAt_id.prodMk (hkD.prodMk hX)).hasDerivAt
  have hCombined : HasDerivAt (fun t => (base t,gap t,q)) (deriv base 0,s,0) 0 :=
    hBase.prodMk (hGap.prodMk (hasDerivAt_const 0 q))
  have hActual := hL.comp_hasDerivAt_of_eq 0 hCombined (by simp [p₀,hBase₀,hGap₀])
  have hT : L (deriv base 0,0,0) = C₁*q.1+12*D*k^2*q.2 := by
    have hPath : HasDerivAt (fun t => (base t,(0:ℝ),q)) (deriv base 0,0,0) 0 :=
      hBase.prodMk (hasDerivAt_const 0 ((0:ℝ),q))
    exact (hL.comp_hasDerivAt_of_eq 0 hPath (by simp [p₀,hBase₀])).unique
      (actual_centered_mixed_time_jet hRoot hk hx₀ hx hStat q)
  have hOffset : L (0,1,0) = 2*D*q.1*q.2 := by
    have hPath : HasDerivAt (fun d : ℝ => (((0,k,k,k) : ℝ × ℝ × ℝ × ℝ),d,q)) (0,1,0) 0 :=
      (hasDerivAt_const 0 ((0,k,k,k) : ℝ × ℝ × ℝ × ℝ)).prodMk
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 q))
    exact (hL.comp_hasDerivAt_of_eq 0 hPath rfl).unique (actual_mixed_offset_jet hRoot hk q)
  have hSum : ((deriv base 0,s,0) : ChartParameter) =
      (deriv base 0,0,0)+(s • ((0,1,0) : ChartParameter)) := by simp
  change HasDerivAt _ (L (deriv base 0,s,0)) 0 at hActual
  rw [hSum,map_add,map_smul,hT,hOffset] at hActual
  exact hActual

end

section

open Set Filter Real
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.ChartMass

theorem actual_moving_mixed_chart_time_jet
    {rho k s : ℝ} {x : ℝ × ℝ → ℝ × ℝ} {gap : ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hx₀ : x (0,k) = (k,k)) (hx : ContinuousAt x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hGap₀ : gap 0 = 0) (hGap : HasDerivAt gap s 0)
    {dir : ℝ → ℝ × ℝ} {q v : ℝ × ℝ} (hDir₀ : dir 0 = q) (hDir : HasDerivAt dir v 0) :
    let A := anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let α := 7*A-rho*deriv (fun y => anchorScaleCoefficient y 1) rho
    let γ := 2*leadingGap rho 1-rho*deriv (fun y => leadingGap y 1) rho
    let speed := -(k^2*α+γ/k^3)/(2*D)
    let C₁ := -deriv (fun r => mixedMovingTimeProfile rho k speed r k) k
    HasDerivAt (fun t => mixedAverage rho ((t,k,x (t,k)),gap t,dir t))
      (C₁*q.1+12*D*k^2*q.2+s*(2*D*q.1*q.2)+2*D*k*v.2) 0 := by
  intro A D α γ speed C₁
  have hx := (stationary_contact_germ hRoot hk hx₀ hx hStat).1
  obtain ⟨hRho,_,_,_,hk₀,_⟩ := moving_stationary_branch hRoot hk
  let p₀ : ChartParameter := ((0,k,k,k),0,q)
  let L := fderiv ℝ (mixedAverage rho) p₀
  have hL : HasFDerivAt (mixedAverage rho) L p₀ :=
    ((actual_mixed_has_smooth_derivative_average hRho hk₀.ne' q).differentiableAt
      (by norm_num)).hasFDerivAt
  let X (t : ℝ) := x (t,k)
  have hX : DifferentiableAt ℝ X 0 :=
    (hx.differentiableAt (by norm_num)).comp 0
      (show DifferentiableAt ℝ (fun t : ℝ => (t,k)) 0 by fun_prop)
  let V : ℝ × ℝ := deriv X 0
  have hLine : HasDerivAt (fun t => (t,k,X t)) (1,0,V) 0 :=
    (hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 k).prodMk hX.hasDerivAt)
  have hFix : HasDerivAt (fun t => ((t,k,X t),gap t,q)) ((1,0,V),s,(0,0)) 0 :=
    hLine.prodMk (hGap.prodMk (hasDerivAt_const 0 q))
  have hFix₀ : ((0,k,X 0),gap 0,q) = p₀ := by simp [p₀,X,hx₀,hGap₀]
  have hTime : L ((1,0,V),s,(0,0)) = C₁*q.1+12*D*k^2*q.2+s*(2*D*q.1*q.2) :=
    (hL.comp_hasDerivAt_of_eq 0 hFix hFix₀.symm).unique
      (actual_mixed_chart_time_jet hRoot hk hx₀ hx hStat hGap₀ hGap q)
  have hMove : HasDerivAt (fun t => (((0:ℝ),k,k,k),(0:ℝ),dir t)) (0,0,v) 0 :=
    (hasDerivAt_const 0 ((0,k,k,k) : ℝ × ℝ × ℝ × ℝ)).prodMk
      ((hasDerivAt_const 0 (0:ℝ)).prodMk hDir)
  have hMove₀ : ((0,k,k,k),0,dir 0) = p₀ := by simp [p₀,hDir₀]
  have hMotion : HasDerivAt (fun t => mixedAverage rho ((0,k,k,k),0,dir t))
      (2*D*k*v.2) 0 := by
    have hSnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hDir
    have h := hSnd.const_mul (2*D*k)
    apply h.congr_of_eventuallyEq
    filter_upwards with t
    rw [mixed_average_at_contact hRoot hk]
    rfl
  have hSpace : L (0,0,v) = 2*D*k*v.2 :=
    (hL.comp_hasDerivAt_of_eq 0 hMove hMove₀.symm).unique hMotion
  have hPath : HasDerivAt (fun t => ((t,k,X t),gap t,dir t)) ((1,0,V),s,v) 0 :=
    hLine.prodMk (hGap.prodMk hDir)
  have hPath₀ : ((0,k,X 0),gap 0,dir 0) = p₀ := by rw [hDir₀]; exact hFix₀
  have h := hL.comp_hasDerivAt_of_eq 0 hPath hPath₀.symm
  rw [show ((1,0,V),s,v) = (((1,0,V),s,(0,0)) : ChartParameter) + (0,0,v) by simp,
    map_add,hTime,hSpace] at h
  exact h

end

section

open Real Set Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit SignedDirectionGain
open MovingCapWeakGap.ContactProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity (moving_outer_diagonal_smooth)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial (meanEntry gapEntry)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap (meanDiagonal gapDiagonal D)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction (anchorSeparation outerScaledDiagonal)

private theorem cutoff_sample_separation_time_jet {rho k r : ℝ}
    (hRho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    HasDerivAt (fun t => jointSeparation (movingCap rho (t,k,r,k)) (t,r,k))
      (5*k*jointSeparation rho (0,r,k)) 0 := by
  let cap (t : ℝ) := movingCap rho (t,k,r,k)
  let m (t : ℝ) := 1-t*k
  let j (t : ℝ) := t*r/m t
  let N (x : ℝ) := meanEntry rho x - gapEntry rho x
  let V (x : ℝ) := 2*(1-rho)^3*(1-x^2)^4
  let AN (t : ℝ) := N (j t)/((m t)^5*V (j t))
  have hm : HasDerivAt m (-k) 0 := by
    simpa [m] using (((hasDerivAt_id (0:ℝ)).mul_const k).const_sub 1)
  have hm₀ : m 0 = 1 := by simp [m]
  have hmNear : ∀ᶠ t in 𝓝 (0:ℝ), m t ≠ 0 :=
    hm.continuousAt.eventually_ne (by simp [hm₀])
  have hj : HasDerivAt j r 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).mul_const r).div hm (by simp [hm₀])
    convert h using 1
    · rfl
    · simp [hm₀]
  have hj₀ : j 0 = 0 := by simp [j]
  have hN : HasDerivAt N 0 0 := by
    have hS : ContDiffAt ℝ 2 N 0 := by unfold N meanEntry gapEntry; fun_prop
    have he : (fun x : ℝ => N (-x)) = N := by
      funext x
      unfold N meanEntry gapEntry
      ring
    have hdiff := (hS.differentiableAt (by simp)).hasDerivAt
    have h := hdiff.comp_of_eq 0 (hasDerivAt_neg (0:ℝ)) (by simp)
    change HasDerivAt (fun x : ℝ => N (-x)) _ 0 at h
    rw [he] at h
    have hf := hdiff.unique h
    rw [show deriv N 0 = 0 by linarith] at hdiff
    exact hdiff
  have hV : HasDerivAt V 0 0 := by
    have hv := ((((hasDerivAt_id (0:ℝ)).pow 2).const_sub 1).pow 4).const_mul (2*(1-rho)^3)
    simpa [V] using hv
  have hv : V 0 ≠ 0 := by have := hRho.2; dsimp [V]; positivity
  have hAn : HasDerivAt AN (5*k*(N 0/V 0)) 0 := by
    have hNum := hN.comp_of_eq 0 hj hj₀.symm
    have hDen := (hm.pow 5).mul (hV.comp_of_eq 0 hj hj₀.symm)
    have h := hNum.div hDen (by simp [hm₀,hj₀,hv])
    convert h using 1
    · rfl
    · simp only [hm₀,hj₀,one_pow,one_mul,zero_mul,add_zero,sub_zero,zero_sub,mul_zero,mul_neg,
        neg_mul,neg_neg,Pi.pow_apply,Pi.mul_apply,Function.comp_apply]
      field_simp [hv]
      all_goals rw [hj₀]
      all_goals field_simp [hv] <;> ring
  have hAnEq : (fun t => anchorSeparation (cap t) (t,r,k)) =ᶠ[𝓝 (0:ℝ)] AN := by
    filter_upwards [hmNear] with t ht
    have hcap : cap t*m t = rho := by
      change rho / m t * m t = rho
      exact div_mul_cancel₀ rho ht
    unfold anchorSeparation meanDiagonal gapDiagonal D AN N V
    change meanEntry (cap t*m t) (j t)/(2*((m t)^5*(1-cap t*m t)^3*(1-(j t)^2)^4)) -
      gapEntry (cap t*m t) (j t)/(2*((m t)^5*(1-cap t*m t)^3*(1-(j t)^2)^4)) = _
    rw [hcap, ← sub_div]
    congr 1
    ring
  have hFact : N 0/V 0 = jointSeparation rho (0,r,k) := by
    have he := hAnEq.self_of_nhds
    change anchorSeparation (cap 0) (0,r,k) = AN 0 at he
    rw [show cap 0 = rho by simp [cap,movingCap]] at he
    have hZero : jointSeparation rho (0,r,k) = anchorSeparation rho (0,r,k) := by
      simp [jointSeparation]
    rw [hZero,he]
    dsimp [AN]
    rw [hm₀,hj₀]
    simp
  let L (t : ℝ) := outerScaledDiagonal (cap t) meanDirection (t,r,k) -
    outerScaledDiagonal (cap t) gapDirection (t,r,k)
  have hL : DifferentiableAt ℝ L 0 := by
    unfold L
    have hCapR := moving_outer_diagonal_smooth (rho := rho) (w := k) (r := r) (q := k) hRho hr
    have hPath : ContDiffAt ℝ 3 (fun t : ℝ => (t,k,r,k)) 0 := by fun_prop
    exact ((hCapR meanDirection).comp 0 hPath).differentiableAt (by simp) |>.sub
      (((hCapR gapDirection).comp 0 hPath).differentiableAt (by simp))
  have ht2 : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    convert (hasDerivAt_id (𝕜 := ℝ) 0).pow 2 using 1
    · rfl
    · norm_num
  rw [hFact] at hAn
  have hT : HasDerivAt (fun t => t^2 * L t) 0 0 := by
    convert ht2.mul hL.hasDerivAt using 1
    simp
  have hA : HasDerivAt (fun t => anchorSeparation (cap t) (t,r,k))
      (5*k*jointSeparation rho (0,r,k)) 0 := hAn.congr_of_eventuallyEq hAnEq
  have hsum := hA.add hT
  rw [add_zero] at hsum
  convert hsum using 1
  funext t
  rfl

end

section

open Set Filter Real
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactBranchDisagreement
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactBranchJointGeometry
open MovingCapWeakGap.ContactBranchVariableGeometry

theorem actual_rotated_separation_time_jet {rho k : ℝ}
    {ref sample : ℝ → ℝ × ℝ} {v w : ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k)
    (hr₀ : ref 0 = (k,k)) (hs₀ : sample 0 = (k,k))
    (href : HasDerivAt ref v 0) (hsample : HasDerivAt sample w 0) :
    HasDerivAt (fun t => capRotationSeparation rho (t,k,ref t,sample t))
      (5*k*jointSeparation rho (0,k,k)) 0 := by
  let o : Param := (0,k,k,k)
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hG,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hG
  let S (p : Param) := capSep rho p
  have hL : DifferentiableAt ℝ S o :=
    (axis_coordinates_smooth hRho hk.ne').1.differentiableAt (by norm_num)
  have htime : HasDerivAt (fun t : ℝ => (t,k,(k,k))) (1,0,(0,0)) 0 :=
    (hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 k).prodMk (hasDerivAt_const 0 (k,k)))
  have htimeval : fderiv ℝ S o (1,0,(0,0)) = 5*k*G :=
    (hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 htime rfl).unique
      (cutoff_sample_separation_time_jet hRho hk.ne')
  have hspace : HasDerivAt (fun t : ℝ => ((0:ℝ),k,sample t)) (0,0,w) 0 :=
    (hasDerivAt_const 0 (0:ℝ)).prodMk ((hasDerivAt_const 0 k).prodMk hsample)
  have hspace₀ : (0,k,sample 0) = o := by simp [hs₀,o]
  have hconstant : HasDerivAt (fun t : ℝ => S (0,k,sample t)) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) G).congr_of_eventuallyEq
    filter_upwards with t
    exact separation_at_zero hRho.2
  have hspaceval : fderiv ℝ S o (0,0,w) = 0 :=
    (hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hspace hspace₀.symm).unique hconstant
  have hSS : HasDerivAt (fun t : ℝ => S (t,k,sample t)) (5*k*G) 0 := by
    have hP : HasDerivAt (fun t : ℝ => (t,k,sample t)) (1,0,w) 0 :=
      (hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 k).prodMk hsample)
    have h := hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP hspace₀.symm
    rw [show (1,0,w) = ((1,0,(0,0)) : Param) + (0,0,w) by simp,
      map_add, htimeval,hspaceval,add_zero] at h
    exact h
  let refPath (t : ℝ) : Param := (t,k,ref t)
  let sampPath (t : ℝ) : Param := (t,k,sample t)
  have hRef : HasDerivAt refPath (1,0,v) 0 :=
    (hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 k).prodMk href)
  have hSamp : HasDerivAt sampPath (1,0,w) 0 :=
    (hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 k).prodMk hsample)
  have hRef₀ : refPath 0 = o := by simp [refPath,hr₀,o]
  have hSamp₀ : sampPath 0 = o := hspace₀
  have hGap : DifferentiableAt ℝ (axisGap rho) o := by
    have h := (axis_coordinates_smooth hRho hk.ne').1
    have hGain := (moving_joint_profile_smooth (w := k) (q := k) hRho hk.ne').2.2.2
    have hpow : ContDiffAt ℝ 3 (fun p : Param => p.1^4) o := by fun_prop
    exact (h.add (hpow.mul hGain)).differentiableAt (by norm_num)
  let gap (t : ℝ) := axisGap rho (refPath t)
  let m (t : ℝ) := capMix rho (refPath t)
  let n (t : ℝ) := capMix rho (sampPath t)
  have hMix : DifferentiableAt ℝ (capMix rho) o :=
    (axis_coordinates_smooth hRho hk.ne').2.1.differentiableAt (by norm_num)
  have hm : DifferentiableAt ℝ m 0 := by
    rw [← hRef₀] at hMix
    exact hMix.comp 0 hRef.differentiableAt
  have hn : DifferentiableAt ℝ n 0 := by
    rw [← hSamp₀] at hMix
    exact hMix.comp 0 hSamp.differentiableAt
  have hgap : DifferentiableAt ℝ gap 0 := by
    rw [← hRef₀] at hGap
    exact hGap.comp 0 hRef.differentiableAt
  have hgap₀ : gap 0 = G := by
    change axisGap rho (refPath 0) = G
    rw [hRef₀]
    have hSep : capSep rho o = G := separation_at_zero hRho.2
    simp [axisGap,o] at hSep ⊢
    exact hSep
  let sq (t : ℝ) := (t^2*m t)^2+(gap t)^2
  have htSq : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    have h := (hasDerivAt_id (0:ℝ)).pow 2
    convert h using 1
    · rfl
    · norm_num [id_eq]
  have htm : HasDerivAt (fun t : ℝ => t^2*m t) 0 0 := by
    have h := htSq.mul hm.hasDerivAt
    convert h using 1
    simp
  have htn : HasDerivAt (fun t : ℝ => t^2*n t) 0 0 := by
    have h := htSq.mul hn.hasDerivAt
    convert h using 1
    simp
  have hsq : HasDerivAt sq (2*G*deriv gap 0) 0 := by
    have hh := (htm.pow 2).add (hgap.hasDerivAt.pow 2)
    convert hh using 1
    simp [hgap₀]
  have hsq₀ : sq 0 = G^2 := by simp [sq,hgap₀]
  let len (t : ℝ) := √(sq t)
  have hlen₀ : len 0 = G := by rw [show len 0 = √(sq 0) from rfl,hsq₀,sqrt_sq hG.le]
  have hlen : HasDerivAt len (deriv gap 0) 0 := by
    have h := hsq.sqrt (by rw [hsq₀]; positivity)
    rw [hsq₀,sqrt_sq hG.le] at h
    convert h using 1
    field_simp [hG.ne']
  let U (t : ℝ) := -(t^2*m t)/len t
  let V (t : ℝ) := gap t/len t
  have hU₀ : U 0 = 0 := by simp [U]
  have hV₀ : V 0 = 1 := by simp [V,hgap₀,hlen₀,hG.ne']
  have hU : HasDerivAt U 0 0 := by
    have h := htm.neg.div hlen (by rw [hlen₀]; exact hG.ne')
    convert h using 1
    simp
  have hV : HasDerivAt V 0 0 := by
    have h := hgap.hasDerivAt.div hlen (by rw [hlen₀]; exact hG.ne')
    convert h using 1
    simp [hlen₀,hgap₀,mul_comm]
  have hAir := (hV.pow 2).sub (hU.pow 2)
  have hCorrection := ((htn.const_mul 4).mul hU).mul hV
  have h := (hSS.mul hAir).sub hCorrection
  convert h using 1
  · funext t
    change S (sampPath t)*((gap t/len t)^2-(t^2*(axisScaledMean rho (refPath t)))^2) -
        4*(t^2*n t)*(t^2*(axisScaledMean rho (refPath t)))*(gap t/len t) =
        S (sampPath t)*((V t)^2-(U t)^2)-4*(t^2*n t)*U t*V t
    unfold U V axisScaledMean m
    rw [show axisLength rho (refPath t) = len t from rfl]
    ring
  · simp [G,hU₀,hV₀,Pi.pow_apply,Pi.sub_apply]

end

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeMixed
