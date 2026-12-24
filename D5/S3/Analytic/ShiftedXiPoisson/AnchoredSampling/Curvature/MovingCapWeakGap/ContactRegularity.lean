/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactRegularity
   generality: I
   mirror-B: none(waiver:shared-proof-helper-documented-by-its-consumers)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Shared smoothness of the regularized outer Hessian and the scaled mixed entry. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapWeakGap QuarticDepthInfima
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction
  (outerScaledDiagonal outerScaledMixed)

noncomputable section

private def cap (rho : ℝ) (p : ℝ × ℝ × ℝ × ℝ) := rho / (1 - p.1 * p.2.1)

theorem regularized_hessian_smooth_in_cap_four {rho : ℝ} (hrho : rho ∈ Ioo 0 1)
    (d : ℝ × ℝ) :
    ContDiffAt ℝ 4 (fun p : ℝ × (ℝ × ℝ) => regularizedHessian (outerResidue p.1) p.2 d)
      (rho, (1, 1)) ∧
    ContDiffAt ℝ 6 (fun p : ℝ × (ℝ × ℝ) => outerResidue p.1 p.2) (rho, (1,1)) ∧
    ContDiffAt ℝ 5 (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (outerResidue p.1) p.2 d) (rho, (1,1)) ∧
    ContDiffAt ℝ 4 (fun p : ℝ × (ℝ × ℝ) =>
      iteratedFDeriv ℝ 2 (outerResidue p.1) p.2 (fun _ => d)) (rho, (1,1)) := by
  let p₀ : ℝ × (ℝ × ℝ) := (rho, (1,1))
  let pull (p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (p.1.1,p.2)
  let R (p : ℝ × (ℝ × ℝ)) := outerResidue p.1 p.2
  have h₂ : 2-rho ≠ 0 := by linarith [hrho.2]
  have h₃ : 2-rho-rho ≠ 0 := by linarith [hrho.2]
  have hR : ContDiffAt ℝ 6 R p₀ := by
    unfold R outerResidue
    fun_prop (disch := norm_num [p₀,h₂,h₃])
  let P (p : ℝ × (ℝ × ℝ)) := fderiv ℝ (outerResidue p.1) p.2 d
  have hPull : ContDiffAt ℝ 6 pull (p₀,p₀.2) := by unfold pull; fun_prop
  have hSlice : ContDiffAt ℝ 6
      (Function.uncurry (fun p : ℝ × (ℝ × ℝ) => outerResidue p.1)) (p₀,p₀.2) :=
    (show ContDiffAt ℝ 6 (R ∘ pull) (p₀,p₀.2) from hR.comp (p₀,p₀.2) hPull)
  have hP : ContDiffAt ℝ 5 P p₀ :=
    (hSlice.fderiv contDiffAt_snd (by norm_num)).clm_apply contDiffAt_const
  have hP' : ContDiffAt ℝ 5
      (Function.uncurry (fun (p : ℝ × (ℝ × ℝ)) z => P (p.1,z))) (p₀,p₀.2) :=
    hP.comp (p₀,p₀.2) (hPull.of_le (by norm_num))
  have hD2 : ContDiffAt ℝ 4
      (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (fun z => P (p.1,z)) p.2 d) p₀ :=
    (hP'.fderiv contDiffAt_snd (by norm_num)).clm_apply contDiffAt_const
  have hEq : (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (fun z => P (p.1,z)) p.2 d) =ᶠ[𝓝 p₀]
      (fun p => iteratedFDeriv ℝ 2 (outerResidue p.1) p.2 (fun _ => d)) := by
    filter_upwards [hR.eventually (by norm_num)] with p hp
    have hL : ContDiffAt ℝ 6 (fun z : ℝ × ℝ => (p.1,z)) p.2 := by fun_prop
    have hLocal : ContDiffAt ℝ 6 (outerResidue p.1) p.2 :=
      (show ContDiffAt ℝ 6 (R ∘ fun z : ℝ × ℝ => (p.1,z)) p.2 from
        (show ContDiffAt ℝ 6 R (p.1,p.2) from hp).comp p.2 hL)
    have hDiff := hLocal.fderiv_right (m := 5) (by norm_num)
    have hD := hDiff.differentiableAt (by norm_num)
    have hd := hD.hasFDerivAt.clm_apply (hasFDerivAt_const d p.2)
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fun z => fderiv ℝ (outerResidue p.1) z d) p.2 d = _
    rw [hd.fderiv]
    simp
  have h2 := hD2.congr_of_eventuallyEq hEq.symm
  have h1 := hP.of_le (m := 4) (by norm_num)
  have h0 := hR.of_le (m := 4) (by norm_num)
  refine ⟨?_,hR,hP,h2⟩
  change ContDiffAt ℝ 4 (fun p : ℝ × (ℝ × ℝ) => regularizedHessian (outerResidue p.1) p.2 d) p₀
  unfold regularizedHessian
  have hg : ContDiffAt ℝ 4 (fun p : ℝ × (ℝ × ℝ) => halfGap p.2) p₀ := by
    unfold halfGap
    fun_prop
  exact ((((hg.pow 2).div_const 2).mul h2).sub ((hg.mul contDiffAt_const).mul h1)).add
    (contDiffAt_const.mul h0)

private theorem regularized_hessian_smooth_in_cap {rho : ℝ} (hrho : rho ∈ Ioo 0 1)
    (d : ℝ × ℝ) :
    ContDiffAt ℝ 3 (fun p : ℝ × (ℝ × ℝ) => regularizedHessian (outerResidue p.1) p.2 d)
      (rho, (1, 1)) ∧
    ContDiffAt ℝ 5 (fun p : ℝ × (ℝ × ℝ) => outerResidue p.1 p.2) (rho, (1,1)) ∧
    ContDiffAt ℝ 4 (fun p : ℝ × (ℝ × ℝ) => fderiv ℝ (outerResidue p.1) p.2 d) (rho, (1,1)) ∧
    ContDiffAt ℝ 3 (fun p : ℝ × (ℝ × ℝ) =>
      iteratedFDeriv ℝ 2 (outerResidue p.1) p.2 (fun _ => d)) (rho, (1,1)) := by
  obtain ⟨hReg, hRes, hDer, hSecond⟩ := regularized_hessian_smooth_in_cap_four hrho d
  exact ⟨hReg.of_le (by norm_num), hRes.of_le (by norm_num),
    hDer.of_le (by norm_num), hSecond.of_le (by norm_num)⟩

scoped macro "moving_anchor_mixed%" rho:term:max c:term:max t:term:max w:term:max
    r:term:max q:term:max : term =>
  `( let u := $c * ($q - $w)
  let m := 1 - $t * $q
  let x := $c * m
  let j := $t * $r / m
  let a := -76 + 106 * $rho - 72 * $rho ^ 2 - (53 - 72 * $rho) * $t * u - 24 * ($t * u) ^ 2
  let k := 24 * x ^ 3 - 42 * x ^ 2 + 20 * x - 8
  $r * (u * a + $t * $r ^ 2 * k / m ^ 2 - $t ^ 3 * $r ^ 4 * x ^ 2 / m ^ 4) /
    (2 * m ^ 6 * (1 - x) ^ 2 * (1 - j ^ 2) ^ 4))

private def scaled_anchor_mixed (rho c t w r q : ℝ) : ℝ :=
  moving_anchor_mixed% rho c t w r q

theorem moving_cap_smooth_at_zero_four (rho w r q : ℝ) :
    ContDiffAt ℝ 4 (cap rho) (0,w,r,q) := by
  unfold cap
  fun_prop (disch := norm_num)

private theorem moving_cap_smooth_at_zero (rho w r q : ℝ) :
    ContDiffAt ℝ 3 (cap rho) (0,w,r,q) := by
  exact (moving_cap_smooth_at_zero_four rho w r q).of_le (by norm_num)

theorem moving_outer_diagonal_smooth_four {rho r w q : ℝ}
    (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) (d : ℝ × ℝ) :
    ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ × ℝ =>
      outerScaledDiagonal (cap rho p) d (p.1,p.2.2)) (0,w,r,q) := by
  let p₀ : ℝ × ℝ × ℝ × ℝ := (0,w,r,q)
  let c := cap rho
  let lift (p : ℝ × ℝ × ℝ × ℝ) := (p.1,p.2.2)
  have hc : ContDiffAt ℝ 4 c p₀ := moving_cap_smooth_at_zero_four rho w r q
  let x := depths ∘ lift
  have hx : ContDiffAt ℝ 4 x p₀ := by unfold x lift depths; fun_prop
  have hc₀ : c p₀ = rho := by simp [c,cap,p₀]
  have hx₀ : x p₀ = (1,1) := by simp [x,lift,depths,p₀]
  have hr₀ : p₀.2.2.1 ≠ 0 := hr
  let R (p : ℝ × (ℝ × ℝ)) := regularizedHessian (outerResidue p.1) p.2 d
  have hR : ContDiffAt ℝ 4 R (rho,(1,1)) := (regularized_hessian_smooth_in_cap_four hrho d).1
  have hR' : ContDiffAt ℝ 4 R (c p₀,x p₀) := by rwa [hc₀,hx₀]
  have hRC : ContDiffAt ℝ 4 (fun p => R (c p,x p)) p₀ :=
    (show ContDiffAt ℝ 4 (R ∘ fun p => (c p,x p)) p₀ from hR'.comp p₀ (hc.prodMk hx))
  exact hRC.div (by fun_prop) (pow_ne_zero _ hr₀)

theorem moving_outer_diagonal_smooth {rho r w q : ℝ}
    (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) (d : ℝ × ℝ) :
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ =>
      outerScaledDiagonal (cap rho p) d (p.1,p.2.2)) (0,w,r,q) := by
  exact (moving_outer_diagonal_smooth_four hrho hr d).of_le (by norm_num)

theorem moving_joint_mixed_smooth_four {rho r w q : ℝ}
    (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 4 (fun p : ℝ × ℝ × ℝ × ℝ =>
      scaled_anchor_mixed rho (cap rho p) p.1 p.2.1 p.2.2.1 p.2.2.2 +
        outerScaledMixed (cap rho p) (p.1,p.2.2)) (0,w,r,q) := by
  let p₀ : ℝ × ℝ × ℝ × ℝ := (0,w,r,q)
  let c := cap rho
  let lift (p : ℝ × ℝ × ℝ × ℝ) := (p.1,p.2.2)
  have hc : ContDiffAt ℝ 4 c p₀ := moving_cap_smooth_at_zero_four rho w r q
  have hc₀ : c p₀ = rho := by simp [c,cap,p₀]
  have hAnchorB : ContDiffAt ℝ 4 (fun p =>
      scaled_anchor_mixed rho (c p) p.1 p.2.1 p.2.2.1 p.2.2.2) p₀ := by
    unfold scaled_anchor_mixed
    fun_prop (disch := norm_num [p₀,
      hc₀, (sub_pos.mpr hrho.2).ne'])
  have hOB : ContDiffAt ℝ 4 (fun p => outerScaledMixed (c p) (lift p)) p₀ := by
    have hEq : (fun p => outerScaledMixed (c p) (lift p)) =
        (fun p => (outerScaledDiagonal (c p) (0,1) (lift p) -
          outerScaledDiagonal (c p) (1,0) (lift p))/2) := by
      funext p
      unfold outerScaledMixed outerScaledDiagonal
      ring
    rw [hEq]
    exact ((moving_outer_diagonal_smooth_four hrho hr (w := w) (q := q) (0,1)).sub
      (moving_outer_diagonal_smooth_four hrho hr (w := w) (q := q) (1,0))).div_const 2
  exact hAnchorB.add hOB

theorem moving_joint_mixed_smooth {rho r w q : ℝ}
    (hrho : rho ∈ Ioo 0 1) (hr : r ≠ 0) :
    ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ =>
      scaled_anchor_mixed rho (cap rho p) p.1 p.2.1 p.2.2.1 p.2.2.2 +
        outerScaledMixed (cap rho p) (p.1,p.2.2)) (0,w,r,q) := by
  exact (moving_joint_mixed_smooth_four hrho hr).of_le (by norm_num)

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactRegularity
