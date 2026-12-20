/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/FaceValue
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Stationary face minimization preserves an explicit second-order coefficient. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.FaceChart
import Mathlib.Analysis.Calculus.Deriv.Inverse
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.FaceLevel

open Filter Asymptotics
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactFace.UpperFaceMinimum
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.GapRegularity
open private contact_gap_eq_derivative_average from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.GapRegularity
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.FaceLevel

namespace NymanTaylor
noncomputable section

private theorem rayRatio_at_zero {rho k s slope : ℝ} {W : ℝ → ℝ}
    {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hx : ContinuousAt x (0,k)) (hx₀ : x (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hW : HasDerivAt W s 0) (hW₀ : W 0 = k) (hSlope : slope ≠ s)
    (hContact : ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1) :
    rayRatio k slope W x 0 = 1 := by
  have h := ((actual_contact_quotient_taylor hRoot hk hx hx₀ hStat hW hW₀ hSlope hContact).2.def
    (c := 1) zero_lt_one).self_of_nhds
  simpa [rayRatio, sub_eq_zero] using h

private theorem rayRatio_matches {k s slope : ℝ} {W : ℝ → ℝ}
    {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hW : HasDerivAt W s 0) (hW₀ : W 0 = k) (hSlope : slope ≠ s)
    (hΔ : ContDiffAt ℝ 2 (fun p => (x p).2-(x p).1) (0,k))
    (hContact : ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1)
    (hQuot : ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → ((x p).2-(x p).1)/(p.2-W p.1) = τ p)
    (hAt : rayRatio k slope W x 0 = τ (0,k)) :
    rayRatio k slope W x =ᶠ[𝓝 0] fun t => τ (t,k+slope*t) := by
  let d (t : ℝ) := k+slope*t-W t
  let p (t : ℝ) := (t,k+slope*t)
  have hD : HasDerivAt d (slope-s) 0 := by
    simpa [d, Pi.sub_def, id_def] using (((hasDerivAt_id (0:ℝ)).const_mul slope).const_add k).sub hW
  have hD₀ : d 0 = 0 := by simp [d,hW₀]
  have hNZ : ∀ᶠ t in 𝓝[≠] (0:ℝ), d t ≠ 0 := by
    simpa only [hD₀] using hD.eventually_ne (sub_ne_zero.mpr hSlope)
  have hp : Tendsto p (𝓝 0) (𝓝 (0,k)) := by
    have hp' : Continuous p := by unfold p; fun_prop
    simpa [p] using (hp'.continuousAt (x := 0)).tendsto
  have hAverage := contact_gap_eq_derivative_average hΔ hW.continuousAt hW₀
    (hContact.mono fun _ h => sub_eq_zero.mpr h)
  have hPunctured : rayRatio k slope W x =ᶠ[𝓝[≠] (0:ℝ)] fun t => τ (p t) := by
    filter_upwards [hNZ,(hp.eventually hQuot).filter_mono nhdsWithin_le_nhds,
      (hp.eventually hAverage).filter_mono nhdsWithin_le_nhds] with t ht hτ hA
    have hn : (p t).2 ≠ W (p t).1 := sub_ne_zero.mp ht
    have hh := (hA hn).symm.trans (hτ hn)
    simpa [p,rayRatio,Prod.smul_def,smul_eq_mul,mul_assoc] using hh
  have hFull : 𝓝[≠] (0:ℝ) ⊔ 𝓝[({0} : Set ℝ)] 0 = 𝓝 0 := by
    rw [← nhdsWithin_union,Set.compl_union_self,nhdsWithin_univ]
  change ∀ᶠ t in 𝓝 0, rayRatio k slope W x t = τ (p t)
  rw [← hFull,eventually_sup]
  exact ⟨hPunctured, by simpa [p] using hAt⟩

private theorem face_axis_value {rho k slope : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hx₀ : x (0,k) = (k,k)) (hW₀ : W 0 = k)
    (hτ : rayRatio k slope W x 0 = 1) (z : ℝ) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    centeredFace rho k slope W x (0,z) = H*D/(H+D)+(H+D)*z^2 := by
  intro H D
  have hAt : centeredFace rho k slope W x (0,z) =
      energyAverage rho ((0,k,k,k),0,(faceCenter rho+z,faceCenter rho+z-1)) := by
    simp [centeredFace,hx₀,hW₀,hτ]
  rw [hAt,energy_average_at_contact hRoot hk]
  obtain ⟨_,ha,_,hd,_,_⟩ := moving_stationary_branch hRoot hk
  have hHD : H+D ≠ 0 := (add_pos (mul_pos (by norm_num) ha) hd).ne'
  change H*(faceCenter rho+z)^2+D*(faceCenter rho+z-1)^2 = _
  change H*(D/(H+D)+z)^2+D*(D/(H+D)+z-1)^2 = _
  field_simp [hHD]
  ring

def faceCoefficient (rho k s slope : ℝ) (i j : ℕ) : ℝ :=
  (facePolynomial rho k s slope).coeff (exponent i j)

def faceValueQuadratic (rho k s slope : ℝ) : ℝ :=
  let a := faceCoefficient rho k s slope
  a 2 0 - (a 1 1)^2/(4*(5*anchorScaleCoefficient rho 1+radialCoefficient rho rho 1))

theorem actual_face_level_polynomial_on_ray
    {rho k R s slope : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hR : 0 < R) (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0) (hW' : HasDerivAt W s 0)
    (hSlope : slope ≠ s) (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hContact : ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1)
    (hτ₀ : τ (0,k) = 1) (hτ : ContDiffAt ℝ 2 τ (0,k))
    (hQuot : ∀ᶠ p in 𝓝 (0,k), p.2 ≠ W p.1 → ((x p).2-(x p).1)/(p.2-W p.1) = τ p) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let p (t : ℝ) := (t,k+slope*t)
    let d (t : ℝ) := (p t).2-W t
    let E (t r : ℝ) := normalizedReferenceExcess rho (p t).2 (t,x (p t),(r,r))
    let face (z : (ℝ × ℝ) × ℝ) :=
      energyAverage rho ((z.1.1,z.1.2,x z.1),z.1.2-W z.1.1,(z.2,z.2-τ z.1))
    ∃ B : ℝ → ℝ, B 0 = H*D/(H+D) ∧ ContDiffAt ℝ 2 B 0 ∧
      HasDerivAt B (fderiv ℝ face ((0,k),D/(H+D)) ((1,slope),0)) 0 ∧
      ((fun t => B t-(H*D/(H+D)+faceCoefficient rho k s slope 1 0*t+
        faceValueQuadratic rho k s slope*t^2)) =o[𝓝 0] (fun t => t^2)) ∧
      ∀ {I : Type} {l : Filter I} {t m : I → ℝ},
        Tendsto t l (𝓝 0) →
        Tendsto (fun i => (m i-(x (p (t i))).1)/d (t i)) l (𝓝 (D/(H+D))) →
        (∀ᶠ i in l, d (t i) ≠ 0 ∧ movingGradient rho (p (t i),x (p (t i))) = 0 ∧
          ((x (p (t i))).2-(x (p (t i))).1)/d (t i) = τ (p (t i)) ∧
          IsMinOn (E (t i)) (Set.Icc (k-R) (k+R)) (m i)) →
        ∀ᶠ i in l, E (t i) (m i)/(d (t i))^2 = B (t i) := by
  intro H D p d E face
  let a := faceCenter rho
  let F (z : ℝ × ℝ) := face (p z.1,z.2)
  let F₀ (z : ℝ × ℝ) := F ((0,a)+z)
  let G := centeredFace rho k slope W x
  let c := faceCoefficient rho k s slope
  obtain ⟨B,hB₀,hB,hB',⟨u,hu₀,hu,hF,hStatU,hValue⟩,hRule⟩ :=
    actual_face_level_smooth_on_ray_with_witness (slope := slope) hRoot hk hR hW₀ hW hx₀ hx hτ₀ hτ
  refine ⟨B,hB₀,hB,hB',?_,hRule⟩
  have hRatio₀ := rayRatio_at_zero hRoot hk hx.continuousAt hx₀ hStat hW' hW₀ hSlope hContact
  have hRatio := rayRatio_matches hW' hW₀ hSlope (hx.snd.sub hx.fst) hContact hQuot
    (hRatio₀.trans hτ₀.symm)
  have hG : G =ᶠ[𝓝 0] F₀ := by
    filter_upwards [continuous_fst.continuousAt.eventually hRatio] with z hz
    change rayRatio k slope W x z.1 = τ (p z.1) at hz
    simp only [G,F₀,F,centeredFace,face,Prod.fst_add,Prod.snd_add,zero_add,hz,a]
    rfl
  have hSmooth0 : ContDiffAt ℝ 2 F₀ 0 := by
    have ht : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (0,a)+z) 0 := by fun_prop
    have hof : ContDiffAt ℝ 2 F ((0,a)+(0 : ℝ × ℝ)) := by
      rw [add_zero]
      exact hF
    exact hof.comp 0 ht
  have hCoeff : (fun z => F₀ z-quadraticForm (c 0 0) (c 1 0) (c 0 1) (c 2 0) (c 1 1) (c 0 2) z)
      =o[𝓝 0] (fun z => ‖z‖^2) :=
    (polynomial_remainder_to_quadratic
      (actual_face_polynomial_remainder hRoot hk hx.continuousAt hx₀ hStat hW' hW₀ hSlope hContact)).congr'
      (hG.mono fun _ h => congrArg (·-_) h) .rfl
  have hAxis (z : ℝ) : F₀ (0,z) = H*D/(H+D)+(H+D)*z^2 := by
    have h := face_axis_value hRoot hk hx₀ hW₀ hRatio₀ z
    have he : F₀ (0,z) = G (0,z) := by
      simp [F₀,F,face,p,G,centeredFace,a,hRatio₀,hτ₀]
    exact he.trans h
  have hVert : (fun z : ℝ => ((0:ℝ),z)) =O[𝓝 0] (fun z : ℝ => z) :=
    (isBigO_zero _ _).prod_left (isBigO_refl _ _)
  have hVertT : Tendsto (fun z : ℝ => ((0:ℝ),z)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  let C := Polynomial.C (H*D/(H+D))+Polynomial.monomial 2 (H+D)
  let P := Polynomial.C (c 0 0)+Polynomial.monomial 1 (c 0 1)+Polynomial.monomial 2 (c 0 2)
  have hCmp : (fun z => C.eval z-P.eval z) =o[𝓝 0] (fun z => z^2) := by
    refine ((hCoeff.comp_tendsto hVertT).trans_isBigO ((hVert.norm_left).pow 2)).congr_left fun z => ?_
    simp [C,P,hAxis,quadraticForm,Polynomial.eval_monomial] <;> ring
  have hm := polynomial_coefficients_match hCmp
  have hc₀ : c 0 0 = H*D/(H+D) := by simpa [C,P,Polynomial.coeff_monomial] using (hm 0 (by decide)).symm
  have hc₂ : c 0 2 = H+D := by simpa [C,P,Polynomial.coeff_monomial] using (hm 2 (by decide)).symm
  obtain ⟨_,ha,_,hd,_,_⟩ := moving_stationary_branch hRoot hk
  have hHD : H+D ≠ 0 := (add_pos (mul_pos (by norm_num) ha) hd).ne'
  have hu₀' : u 0-a = 0 := by simpa [a,faceCenter,H,D] using sub_eq_zero.mpr hu₀
  let v (t : ℝ) := u t-a
  have hv' : HasDerivAt v (deriv u 0) 0 := hu.differentiableAt_one.hasDerivAt.sub_const a
  have he (t : ℝ) : (0,a)+(t,v t) = (t,u t) := by
    ext <;> simp [v]
  have hStationary : ∀ᶠ t in 𝓝 0, fderiv ℝ F₀ (t,v t) (0,1) = 0 := by
    have hPath : Tendsto (fun t => (t,u t)) (𝓝 0) (𝓝 (0,a)) :=
      tendsto_id.prodMk_nhds ((show u 0 = a from hu₀) ▸ hu.continuousAt.tendsto)
    have hDiff : ∀ᶠ z in 𝓝 (0,a), DifferentiableAt ℝ F z :=
      ((show ContDiffAt ℝ 2 F (0,a) from hF).of_le (m := 1) (by decide)).eventually (by simp)
        |>.mono fun _ hz => hz.differentiableAt_one
    filter_upwards [hStatU,hPath.eventually hDiff] with t ht hf
    have hShift := (hasFDerivAt_id (𝕜 := ℝ) (t,v t)).const_add (0,a)
    have hf' := (show DifferentiableAt ℝ F ((0,a)+(t,v t)) by simpa only [he] using hf)
    change fderiv ℝ (F ∘ fun z => (0,a)+z) (t,v t) (0,1) = 0
    have heq := (hf'.hasFDerivAt.comp (t,v t) hShift).fderiv
    change fderiv ℝ (F ∘ fun z => (0,a)+z) (t,v t) = _ at heq
    rw [heq,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,he]
    exact ht
  have hValueTaylor := (stationary_value_quadratic_remainder hSmooth0 hv' hu₀' hStationary hCoeff
    (hc₂ ▸ hHD)).2.2
  rw [show B = (fun t => F (t,u t)) from hValue]
  simpa only [F₀,he,hc₀,hc₂,faceValueQuadratic,c,H,D] using hValueTaylor


end
end NymanTaylor
