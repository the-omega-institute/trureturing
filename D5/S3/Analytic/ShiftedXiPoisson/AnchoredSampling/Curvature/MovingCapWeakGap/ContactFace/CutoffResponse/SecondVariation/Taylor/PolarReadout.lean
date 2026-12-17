/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/PolarReadout
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The implicit radius derivatives and quadratic weight readout from centered coefficients. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.FaceChart

open Filter Asymptotics
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

namespace NymanTaylor
noncomputable section

private theorem translated_derivatives {F : ℝ × ℝ → ℝ} (x : ℝ × ℝ)
    (hF : ContDiffAt ℝ 2 F x) :
    let G (z : ℝ × ℝ) := F (x+z)
    ContDiffAt ℝ 2 G 0 ∧ fderiv ℝ G 0 = fderiv ℝ F x ∧
      fderiv ℝ (fderiv ℝ G) 0 = fderiv ℝ (fderiv ℝ F) x := by
  intro G
  let shift (z : ℝ × ℝ) := x+z
  have hs₀ : shift 0 = x := by simp [shift]
  have hs : ContDiffAt ℝ 2 shift 0 := by unfold shift; fun_prop
  have hsF (z : ℝ × ℝ) : HasFDerivAt shift (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).const_add x
  have hG : ContDiffAt ℝ 2 G 0 := (hs₀.symm ▸ hF).comp 0 hs
  have hEq : fderiv ℝ G =ᶠ[𝓝 0] (fderiv ℝ F) ∘ shift := by
    have hNear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
      ((hF.of_le (m := 1) (by decide)).eventually (by simp)).mono fun _ h => h.differentiableAt_one
    filter_upwards [((hs₀ ▸ hs.continuousAt.tendsto).eventually hNear)] with z hz
    have h := (hz.hasFDerivAt.comp z (hsF z)).fderiv
    change fderiv ℝ (F ∘ shift) z = fderiv ℝ F (shift z)
    simpa only [ContinuousLinearMap.comp_id] using h
  refine ⟨hG,by simpa [hs₀,Function.comp_def] using hEq.self_of_nhds,?_⟩
  rw [hEq.fderiv_eq]
  have hL : DifferentiableAt ℝ (fderiv ℝ F) (shift 0) :=
    hs₀.symm ▸ (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  simpa only [ContinuousLinearMap.comp_id,hs₀] using
    (hL.hasFDerivAt.comp 0 (hsF 0)).fderiv

theorem quadratic_centered_slice_coefficients {F : ℝ × ℝ → ℝ} {r a00 a10 a01 a20 a11 a02 : ℝ}
    (hF : ContDiffAt ℝ 2 F (0,r))
    (h : (fun z => F (z.1,r+z.2)-quadraticForm a00 a10 a01 a20 a11 a02 z)
      =o[𝓝 0] (fun z => ‖z‖^(2:ℕ))) :
    F (0,r) = a00 ∧
    deriv (fun t => F (t,r)) 0 = a10 ∧
    deriv (fun s => F (0,s)) r = a01 ∧
    iteratedDeriv 2 (fun t => F (t,r)) 0 = 2*a20 ∧
    deriv (fun s => deriv (fun t => F (t,s)) 0) r = a11 ∧
    iteratedDeriv 2 (fun s => F (0,s)) r = 2*a02 := by
  let e₁ : ℝ × ℝ := (1,0)
  let e₂ : ℝ × ℝ := (0,1)
  let G (z : ℝ × ℝ) := F ((0,r)+z)
  let H := fderiv ℝ (fderiv ℝ G) 0
  obtain ⟨hG,hD,hTwo⟩ := translated_derivatives (0,r) hF
  have hTaylor : (fun z => G z-quadraticForm a00 a10 a01 a20 a11 a02 z)
      =o[𝓝 0] (fun z => ‖z‖^(2:ℕ)) := by
    refine h.congr_left fun z => ?_
    obtain ⟨u,v⟩ := z
    simp [G,Prod.mk_add_mk]
  have h₁ := quadratic_line_derivative_match e₁ hG hTaylor
  have h₂ := quadratic_line_derivative_match e₂ hG hTaylor
  have h₁₁ : H e₁ e₁ = 2*a20 := by simpa [H,e₁] using h₁.2.2
  have h₂₂ : H e₂ e₂ = 2*a02 := by simpa [H,e₂] using h₂.2.2
  have hBoth : H (e₁+e₂) (e₁+e₂) = 2*(a20+a11+a02) := by
    simpa [H,e₁,e₂] using (quadratic_line_derivative_match (e₁+e₂) hG hTaylor).2.2
  have hSymm : H e₁ e₂ = H e₂ e₁ :=
    (hG.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq e₁ e₂
  have h₂₁ : H e₂ e₁ = a11 := by
    simp only [map_add,add_apply] at hBoth
    linarith only [h₁₁,h₂₂,hBoth,hSymm]
  obtain ⟨hTT,hTR,hR,hRR⟩ := polar_coordinate_hessian_slices hF
  change fderiv ℝ G 0 = _ at hD
  change H = _ at hTwo
  have ht := partial_deriv_time (hF.differentiableAt (by norm_num))
  rw [← hD] at ht hR
  rw [← hTwo] at hTT hTR hRR
  refine ⟨?_,ht.trans ?_,hR.trans ?_,hTT.trans h₁₁,hTR.trans h₂₁,hRR.trans h₂₂⟩
  · simpa [G] using h₁.1
  · simpa [e₁] using h₁.2.1
  · simpa [e₂] using h₂.2.1

theorem polar_quadratic_readout {F A : ℝ × ℝ → ℝ}
    {r f00 f10 f01 f20 f11 f02 a00 a10 a01 a20 a11 a02 : ℝ}
    (hF : ContDiffAt ℝ 2 F (0,r)) (hA : ContDiffAt ℝ 2 A (0,r))
    (hCutoff : (fun z => F (z.1,r+z.2)-quadraticForm f00 f10 f01 f20 f11 f02 z)
      =o[𝓝 0] (fun z => ‖z‖^(2:ℕ)))
    (hWeight : (fun z => A (z.1,r+z.2)-quadraticForm a00 a10 a01 a20 a11 a02 z)
      =o[𝓝 0] (fun z => ‖z‖^(2:ℕ))) :
    let d₁ := -deriv (fun t => F (t,r)) 0/(2*r)
    let d₂ := -(iteratedDeriv 2 (fun t => F (t,r)) 0 +
      2*d₁*deriv (fun u => deriv (fun t => F (t,u)) 0) r+2*d₁^2)/(2*r)
    let b₁ := -f10/(2*r)
    let b₂ := -(f20+f11*b₁+b₁^2)/(2*r)
    d₁ = b₁ ∧ d₂ = 2*b₂ ∧
    (iteratedDeriv 2 (fun t => A (t,r)) 0+
      2*d₁*deriv (fun u => deriv (fun t => A (t,u)) 0) r+
      d₁^2*iteratedDeriv 2 (fun u => A (0,u)) r+d₂*deriv (fun u => A (0,u)) r)/2 =
      a20+a11*b₁+a02*b₁^2+a01*b₂ := by
  intro d₁ d₂ b₁ b₂
  obtain ⟨_,hFT,_,hFTT,hFTR,_⟩ := quadratic_centered_slice_coefficients hF hCutoff
  obtain ⟨_,_,hAR,hATT,hATR,hARR⟩ := quadratic_centered_slice_coefficients hA hWeight
  have h₁ : d₁ = b₁ := by simp [d₁,b₁,hFT]
  have h₂ : d₂ = 2*b₂ := by
    dsimp only [d₂,b₂]
    rw [hFTT,hFTR,h₁]
    ring
  refine ⟨h₁,h₂,?_⟩
  rw [hATT,hATR,hARR,hAR,h₁,h₂]
  ring


end
end NymanTaylor
