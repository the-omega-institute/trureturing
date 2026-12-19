/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/FaceLevel
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The normalized stationary face minimum is twice differentiable on each fixed ray. -/

import Mathlib.Analysis.Calculus.Deriv.Pow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.FaceLevel

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.PolarFactors

section
open Set Filter
open scoped Topology ContDiff

noncomputable section

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel

private theorem stationary_value_contDiffAt_two {F : ℝ × ℝ → ℝ} {t₀ u₀ : ℝ}
    (hF : ContDiffAt ℝ 2 F (t₀,u₀))
    (hStat : fderiv ℝ F (t₀,u₀) (0,1) = 0)
    (hNondeg :
      fderiv ℝ (fun z => fderiv ℝ F z (0,1)) (t₀,u₀) (0,1) ≠ 0) :
    ∃ u : ℝ → ℝ, u t₀ = u₀ ∧ ContDiffAt ℝ 1 u t₀ ∧
      ContDiffAt ℝ 2 (fun t => F (t,u t)) t₀ ∧
      ∀ᶠ z in 𝓝 (t₀,u₀), fderiv ℝ F z (0,1) = 0 ↔ u z.1 = z.2 := by
  let G (z : ℝ × ℝ) := fderiv ℝ F z (0,1)
  have hG : ContDiffAt ℝ 1 G (t₀,u₀) :=
    hF.fderiv_right (by decide) |>.clm_apply contDiffAt_const
  have hInv : (fderiv ℝ G (t₀,u₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    scalar_isInvertible_of_apply_one_ne_zero hNondeg
  let u := hG.implicitFunction (by simp) hInv
  have hAt : u t₀ = u₀ := hG.implicitFunction_apply_self _ _
  have hu : ContDiffAt ℝ 1 u t₀ := hG.contDiffAt_implicitFunction _ _
  have hStationary : ∀ᶠ t in 𝓝 t₀, G (t,u t) = 0 := by
    simpa only [G,hStat] using hG.eventually_apply_implicitFunction (by simp) hInv
  have hLocal : ∀ᶠ z in 𝓝 (t₀,u₀), G z = 0 ↔ u z.1 = z.2 := by
    simpa only [G,hStat] using hG.eventually_apply_eq_iff_implicitFunction (by simp) hInv
  refine ⟨u,hAt,hu,?_,hLocal⟩
  let p (t : ℝ) := (t,u t)
  have hp : ContDiffAt ℝ 1 p t₀ := contDiffAt_id.prodMk hu
  have hp₀ : p t₀ = (t₀,u₀) := Prod.ext rfl hAt
  let D (t : ℝ) := (fderiv ℝ F (p t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hD : ContDiffAt ℝ 1 D t₀ := by
    have hF' : ContDiffAt ℝ 1 (fderiv ℝ F) (p t₀) :=
      hp₀.symm ▸ hF.fderiv_right (by decide)
    have h := hF'.comp t₀ hp
    exact (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ) |>.contDiff.contDiffAt.comp t₀ h
  have hDiffF : ∀ᶠ z in 𝓝 (t₀,u₀), DifferentiableAt ℝ F z :=
    (hF.of_le (m := 1) (by decide)).eventually (by simp)
      |>.mono fun _ hz => hz.differentiableAt_one
  have hDiffU : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ u t :=
    ((hu.eventually (by simp))).mono fun _ ht => ht.differentiableAt_one
  have hDeriv : ∀ᶠ t in 𝓝 t₀, HasFDerivAt (fun t => F (t,u t)) (D t) t := by
    have hpTo : Tendsto p (𝓝 t₀) (𝓝 (t₀,u₀)) := hp₀ ▸ hp.continuousAt.tendsto
    filter_upwards [hpTo.eventually hDiffF,hDiffU,hStationary] with t hF' hu' hG'
    have hChain := hF'.hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk hu'.hasFDerivAt)
    refine hChain.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro y
    change fderiv ℝ F (t,u t) (y,fderiv ℝ u t y) = fderiv ℝ F (t,u t) (y,0)
    have he : (y, fderiv ℝ u t y) = (y,0) + (fderiv ℝ u t y) • (0,1) := by
      ext <;> simp
    rw [he,map_add,map_smul,show fderiv ℝ F (t,u t) (0,1) = 0 from hG',smul_zero,add_zero]
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨D,⟨_,hDeriv,fun _ h => h⟩,hD⟩
end
end

section
open Filter Set
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactFace.UpperFaceMinimum
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

noncomputable section

private theorem partial_derivative_on_face {F : ℝ × ℝ → ℝ} {t u c : ℝ}
    (hF : DifferentiableAt ℝ F (t,u))
    (hDeriv : HasDerivAt (fun v => F (t,v)) c u) :
    fderiv ℝ F (t,u) (0,1) = c := by
  have hMap := (hasFDerivAt_const (𝕜 := ℝ) t u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)
  exact (hF.hasFDerivAt.comp u hMap).hasDerivAt.unique hDeriv

private theorem smooth_contact_face_level
    {H D a : ℝ} {F : ℝ × ℝ → ℝ}
    (hHD : 0 < H+D)
    (hF : ContDiffAt ℝ 2 F (0,a))
    (hBase : ∀ u, F (0,u) = H*D/(H+D)+(H+D)*(u-a)^2) :
    ∃ u : ℝ → ℝ, u 0 = a ∧ ContDiffAt ℝ 1 u 0 ∧
      ContDiffAt ℝ 2 (fun t => F (t,u t)) 0 ∧
      ∀ᶠ z in 𝓝 (0,a), fderiv ℝ F z (0,1) = 0 ↔ u z.1 = z.2 := by
  let G (p : ℝ × ℝ) := fderiv ℝ F p (0,1)
  have hF' : ContDiffAt ℝ 1 F (0,a) := hF.of_le (by norm_num)
  have hGrad : ∀ᶠ u in 𝓝 a, G (0,u) = 2*(H+D)*(u-a) := by
    have hLine : ContinuousAt (fun u : ℝ => ((0:ℝ),u)) a := by fun_prop
    filter_upwards [hLine.eventually (hF'.eventually (by simp))] with u hu
    refine partial_derivative_on_face hu.differentiableAt_one ?_
    rw [funext hBase]
    convert ((((hasDerivAt_id u).sub_const a).pow 2).const_mul (H+D)).const_add (H*D/(H+D)) using 1
    · funext y
      simp
    · simp
      ring
  have hFirst : G (0,a) = 0 := by
    simpa using hGrad.self_of_nhds
  have hG : ContDiffAt ℝ 1 G (0,a) := hF.fderiv_right (by decide) |>.clm_apply contDiffAt_const
  have hLin : HasDerivAt (fun u : ℝ => 2*(H+D)*(u-a)) (2*(H+D)) a := by
    simpa using (((hasDerivAt_id a).sub_const a).const_mul (2*(H+D)))
  have hSecond : fderiv ℝ G (0,a) (0,1) = 2*(H+D) :=
    partial_derivative_on_face hG.differentiableAt_one (hLin.congr_of_eventuallyEq hGrad)
  exact stationary_value_contDiffAt_two hF hFirst (hSecond ▸ by positivity)

theorem actual_face_level_smooth_on_ray_with_witness
    {rho k R slope : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hR : 0 < R)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hτ₀ : τ (0,k) = 1) (hτ : ContDiffAt ℝ 2 τ (0,k)) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let p (t : ℝ) : ℝ × ℝ := (t,k+slope*t)
    let d (t : ℝ) := (p t).2-W t
    let E (t r : ℝ) := normalizedReferenceExcess rho (p t).2 (t,x (p t),(r,r))
    let face (z : (ℝ × ℝ) × ℝ) :=
      energyAverage rho ((z.1.1,z.1.2,x z.1),z.1.2-W z.1.1,(z.2,z.2-τ z.1))
    let F (z : ℝ × ℝ) := face (p z.1,z.2)
    ∃ B : ℝ → ℝ, B 0 = H*D/(H+D) ∧ ContDiffAt ℝ 2 B 0 ∧
      HasDerivAt B (fderiv ℝ face ((0,k),D/(H+D)) ((1,slope),0)) 0 ∧
      (∃ u : ℝ → ℝ, u 0 = D/(H+D) ∧ ContDiffAt ℝ 1 u 0 ∧
        ContDiffAt ℝ 2 F (0,D/(H+D)) ∧
        (∀ᶠ t in 𝓝 0, fderiv ℝ F (t,u t) (0,1) = 0) ∧
        B = fun t => F (t,u t)) ∧
      ∀ {I : Type} {l : Filter I} {t m : I → ℝ},
        Tendsto t l (𝓝 0) →
        Tendsto (fun i => (m i-(x (p (t i))).1)/d (t i)) l (𝓝 (D/(H+D))) →
        (∀ᶠ i in l, d (t i) ≠ 0 ∧ movingGradient rho (p (t i),x (p (t i))) = 0 ∧
          ((x (p (t i))).2-(x (p (t i))).1)/d (t i) = τ (p (t i)) ∧
          IsMinOn (E (t i)) (Icc (k-R) (k+R)) (m i)) →
        ∀ᶠ i in l, E (t i) (m i)/(d (t i))^2 = B (t i) := by
  intro H D p d E face Fr
  let a := D/(H+D)
  let chart (z : ℝ × ℝ) : ChartParameter :=
    ((z.1,(p z.1).2,x (p z.1)),d z.1,(z.2,z.2-τ (p z.1)))
  let F := energyAverage rho ∘ chart
  obtain ⟨hρ,hA,_,hD,hk₀,_⟩ := moving_stationary_branch hRoot hk
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hHD : 0 < H+D := add_pos hH hD
  have hp₀ : p 0 = (0,k) := by simp [p]
  have hChart₀ (v : ℝ) : chart (0,v) = ((0,k,k,k),0,(v,v-1)) := by
    simp [chart,d,hp₀,hW₀,hx₀,hτ₀]
  have hChart : ContDiffAt ℝ 2 chart (0,a) := by
    have hp : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => p z.1) (0,a) := by unfold p; fun_prop
    have hX : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => x (p z.1)) (0,a) := by
      apply ContDiffAt.comp (0,a) _ hp
      simpa [hp₀] using hx
    have hT : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => τ (p z.1)) (0,a) := by
      apply ContDiffAt.comp (0,a) _ hp
      simpa [hp₀] using hτ
    have hW' : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => W z.1) (0,a) :=
      hW.comp (0,a) contDiffAt_fst
    have hpSnd := (contDiff_snd.contDiffAt : ContDiffAt ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) (p 0)).comp (0,a) hp
    have hs : ContDiffAt ℝ 2 (Prod.snd : ℝ × ℝ → ℝ) (0,a) := contDiffAt_snd
    have ht : ContDiffAt ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) (0,a) := contDiffAt_fst
    exact (ht.prodMk (hpSnd.prodMk hX)).prodMk ((hpSnd.sub hW').prodMk (hs.prodMk (hs.sub hT)))
  have hF : ContDiffAt ℝ 2 F (0,a) := by
    have h : ContDiffAt ℝ 2 (energyAverage rho) (chart (0,a)) := by
      rw [hChart₀]
      exact actual_energy_has_second_order_hessian_average hρ hk₀.ne' _
    exact h.comp (0,a) hChart
  have hBase (v : ℝ) : F (0,v) = H*D/(H+D)+(H+D)*(v-a)^2 := by
    change energyAverage rho (chart (0,v)) = _
    rw [hChart₀,energy_average_at_contact hRoot hk]
    change H*v^2+D*(v-1)^2 = _
    dsimp [a]
    field_simp [hHD.ne']
    ring
  obtain ⟨u,hu₀,hu,hB,hUnique⟩ := smooth_contact_face_level hHD hF hBase
  refine ⟨fun t => F (t,u t),by simp [hu₀,hBase],hB,?_,?_,?_⟩
  · let j (z : ℝ × ℝ) : (ℝ × ℝ) × ℝ := (p z.1,z.2)
    have hj₀ : j (0,a) = ((0,k),a) := by simp [j,hp₀]
    have hj : ContDiffAt ℝ 1 j (0,a) := by unfold j p; fun_prop
    have hs : ContDiffAt ℝ 1 face ((0,k),a) := by
      let dir (z : (ℝ × ℝ) × ℝ) : ChartParameter :=
        ((z.1.1,z.1.2,x z.1),z.1.2-W z.1.1,(z.2,z.2-τ z.1))
      have hAt : dir ((0,k),a) = ((0,k,k,k),0,(a,a-1)) := by
        simp [dir,hW₀,hx₀,hτ₀]
      have hDir : ContDiffAt ℝ 1 dir ((0,k),a) := by
        have hX := (hx.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp ((0,k),a)
          (show ContDiffAt ℝ 1 (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) ((0,k),a) from contDiffAt_fst)
        have hT := (hτ.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp ((0,k),a)
          (show ContDiffAt ℝ 1 (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) ((0,k),a) from contDiffAt_fst)
        have hTime : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.1) ((0,k),a) := by fun_prop
        have hW' := (hW.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp ((0,k),a) hTime
        have hw : ContDiffAt ℝ 1 (fun z : (ℝ × ℝ) × ℝ => z.1.2) ((0,k),a) := by fun_prop
        have hv : ContDiffAt ℝ 1 (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) ((0,k),a) := contDiffAt_snd
        exact (hTime.prodMk (hw.prodMk hX)).prodMk ((hw.sub hW').prodMk (hv.prodMk (hv.sub hT)))
      have hEnergy : ContDiffAt ℝ 1 (energyAverage rho) (dir ((0,k),a)) := by
        rw [hAt]
        exact actual_energy_has_smooth_hessian_average hρ hk₀.ne' (a,a-1)
      exact hEnergy.comp ((0,k),a) hDir
    have hu' := hu.differentiableAt_one.hasDerivAt
    have hFacePath :
        HasDerivAt (fun t : ℝ => (p t,u t)) ((1,slope),deriv u 0) 0 := by
      have ht : HasDerivAt (fun t : ℝ => (t,k+slope*t)) (1,slope) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).prodMk
          (((hasDerivAt_id (0:ℝ)).const_mul slope).const_add k)
      exact ht.prodMk hu'
    have hpU : (p 0,u 0) = ((0,k),a) := by rw [hp₀,hu₀]
    have hDeriv := hs.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 hFacePath hpU.symm
    have hGrad := hUnique.self_of_nhds.mpr hu₀
    have hVertPath : HasDerivAt (fun v : ℝ => (((0:ℝ),k),v)) ((0,0),1) a :=
      (hasDerivAt_const a ((0:ℝ),k)).prodMk (hasDerivAt_id a)
    have hFaceVert := hs.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq a hVertPath rfl
    have hFVert : HasDerivAt (fun v : ℝ => F (0,v)) 0 a := by
      have hh := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq a
        ((hasDerivAt_const a (0:ℝ)).prodMk (hasDerivAt_id a)) rfl
      change HasDerivAt (fun v : ℝ => F (0,v)) (fderiv ℝ F (0,a) (0,1)) a at hh
      rwa [hGrad] at hh
    have hVal : (fun v : ℝ => F (0,v)) = face ∘ fun v : ℝ => (((0:ℝ),k),v) := by
      funext v
      change energyAverage rho ((0,(p 0).2,x (p 0)),(p 0).2-W 0,(v,v-τ (p 0))) = _
      rw [hp₀]
      rfl
    have hVert : fderiv ℝ face ((0,k),a) ((0,0),1) = 0 := hFaceVert.unique (hVal ▸ hFVert)
    have hLine : (((1,slope),deriv u 0) : (ℝ × ℝ) × ℝ) = ((1,slope),0)+(deriv u 0) • (((0,0),1) : (ℝ × ℝ) × ℝ) := by
      simp
    rw [hLine,map_add,map_smul,hVert,smul_zero,add_zero] at hDeriv
    exact hDeriv
  · have hPath : Tendsto (fun t => (t,u t)) (𝓝 0) (𝓝 (0,a)) :=
      tendsto_id.prodMk_nhds (hu₀ ▸ hu.continuousAt.tendsto)
    exact ⟨u,hu₀,hu,hF,(hPath.eventually hUnique).mono fun _ ht => ht.mpr rfl,rfl⟩
  intro I l t m ht hm hData
  let v (i : I) := (m i-(x (p (t i))).1)/d (t i)
  have hTV : Tendsto (fun i => (t i,v i)) l (𝓝 (0,a)) := ht.prodMk_nhds hm
  have hMinAt : Tendsto m l (𝓝 k) := by
    have hp : Continuous (fun t : ℝ => p t) := by unfold p; fun_prop
    have hx' : Tendsto (fun i => (x (p (t i))).1) l (𝓝 k) := by
      simpa [Function.comp_def,hp₀,hx₀] using
        (continuous_fst.continuousAt.tendsto.comp ((hx.continuousAt.tendsto.comp
          (show Tendsto p (𝓝 0) (𝓝 (0,k)) from hp₀ ▸ hp.continuousAt)).comp ht))
    have hd : Tendsto (fun i => d (t i)) l (𝓝 0) := by
      have hc : ContinuousAt d 0 := by unfold d; fun_prop (disch := exact hW.continuousAt)
      simpa [Function.comp_def,d,hp₀,hW₀] using hc.tendsto.comp ht
    have hApprox := hx'.add (hd.mul hm)
    apply (show Tendsto (fun i => (x (p (t i))).1+d (t i)*v i) l (𝓝 k) from by simpa using hApprox).congr'
    filter_upwards [hData] with i hi
    dsimp [v]
    rw [mul_div_cancel₀ _ hi.1]
    ring
  have hInterior := hMinAt.eventually (Ioo_mem_nhds (by linarith : k-R < k) (by linarith : k < k+R))
  let Q (z : ℝ × ℝ) :=
    (normalizedReferenceExcess rho (p z.1).2
      (z.1,x (p z.1),x (p z.1)+d z.1 • (z.2,z.2-τ (p z.1))))/(d z.1)^2
  have hChartEq : ∀ᶠ z in 𝓝 (0,a), d z.1 ≠ 0 →
      movingGradient rho (p z.1,x (p z.1)) = 0 → F z = Q z := by
    have h := (hChart.continuousAt.eventually
      (show _ ∈ 𝓝 (chart (0,a)) from by
        rw [hChart₀]
        exact full_chart_quotients_match_averages hρ hk₀.ne' (a,a-1)))
    filter_upwards [h] with z hz hd hs
    exact (hz hd hs).1.symm
  have hDiff : ∀ᶠ z in 𝓝 (0,a), DifferentiableAt ℝ F z :=
    ((hF.of_le (m := 1) (by norm_num)).eventually (by simp)).mono
      fun _ hz => hz.differentiableAt_one
  filter_upwards [hData,hInterior,hTV.eventually hUnique,
    hTV.eventually hChartEq.eventually_nhds,hTV.eventually hDiff] with i hi hInt hU hEqAt hDiffAt
  obtain ⟨hd,hs,hRatio,hMin⟩ := hi
  let r (y : ℝ) := (x (p (t i))).1+d (t i)*y
  have hr : r (v i) = m i := by
    dsimp [r,v]
    rw [mul_div_cancel₀ _ hd]
    ring
  have hAxis (y : ℝ) : x (p (t i))+d (t i) • (y,y-τ (p (t i))) = (r y,r y) := by
    have hδ := (div_eq_iff hd).mp hRatio
    apply Prod.ext
    · rfl
    · change (x (p (t i))).2+d (t i)*(y-τ (p (t i))) = r y
      dsimp [r]
      linarith only [hδ,mul_comm (d (t i)) (τ (p (t i)))]
  have hLocMin : IsLocalMin (E (t i)) (m i) := hMin.isLocalMin
    (Icc_mem_nhds hInt.1 hInt.2)
  have hLocMin' : IsLocalMin (fun y => E (t i) (r y)/(d (t i))^2) (v i) := by
    have hc : ContinuousAt r (v i) := by unfold r; fun_prop
    have hLocal : IsLocalMin (E (t i)) (r (v i)) := hr.symm ▸ hLocMin
    have hh := hLocal.comp_continuous hc
    simpa [Function.comp_def] using hh.comp_mono (fun _ _ h =>
      div_le_div_of_nonneg_right h (sq_nonneg (d (t i))))
  have hQ (y : ℝ) : Q (t i,y) = E (t i) (r y)/(d (t i))^2 := by
    change normalizedReferenceExcess rho (p (t i)).2
      (t i,x (p (t i)),x (p (t i))+d (t i) • (y,y-τ (p (t i))))/(d (t i))^2 = _
    rw [hAxis]
  have hEvEq : (fun y => F (t i,y)) =ᶠ[𝓝 (v i)]
      (fun y => E (t i) (r y)/(d (t i))^2) := by
    have hLine : ContinuousAt (fun y : ℝ => (t i,y)) (v i) := by fun_prop
    have hOpen : ∀ᶠ z in 𝓝 (t i,v i), d z.1 ≠ 0 →
        movingGradient rho (p z.1,x (p z.1)) = 0 → F z = Q z := by
      exact hEqAt
    filter_upwards [hLine.eventually hOpen] with y hy
    exact (hy hd hs).trans (hQ y)
  have hFMin := hLocMin'.congr hEvEq.symm
  have hDeriv : fderiv ℝ F (t i,v i) (0,1) = 0 := by
    have hSlice : DifferentiableAt ℝ (fun y : ℝ => F (t i,y)) (v i) :=
      hDiffAt.comp (v i) (by fun_prop)
    have hZero : deriv (fun y : ℝ => F (t i,y)) (v i) = 0 := hFMin.deriv_eq_zero
    exact partial_derivative_on_face hDiffAt (hZero ▸ hSlice.hasDerivAt)
  have hSame := hU.mp hDeriv
  rw [hSame]
  have hVal := hEvEq.self_of_nhds
  simpa [hr] using hVal.symm
theorem actual_face_level_smooth_on_ray
    {rho k R slope : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ} {τ : ℝ × ℝ → ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hR : 0 < R)
    (hW₀ : W 0 = k) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x (0,k) = (k,k)) (hx : ContDiffAt ℝ 2 x (0,k))
    (hτ₀ : τ (0,k) = 1) (hτ : ContDiffAt ℝ 2 τ (0,k)) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let p (t : ℝ) : ℝ × ℝ := (t,k+slope*t)
    let d (t : ℝ) := (p t).2-W t
    let E (t r : ℝ) := normalizedReferenceExcess rho (p t).2 (t,x (p t),(r,r))
    let face (z : (ℝ × ℝ) × ℝ) :=
      energyAverage rho ((z.1.1,z.1.2,x z.1),z.1.2-W z.1.1,(z.2,z.2-τ z.1))
    ∃ B : ℝ → ℝ, B 0 = H*D/(H+D) ∧ ContDiffAt ℝ 2 B 0 ∧
      HasDerivAt B (fderiv ℝ face ((0,k),D/(H+D)) ((1,slope),0)) 0 ∧
      ∀ {I : Type} {l : Filter I} {t m : I → ℝ},
        Tendsto t l (𝓝 0) →
        Tendsto (fun i => (m i-(x (p (t i))).1)/d (t i)) l (𝓝 (D/(H+D))) →
        (∀ᶠ i in l, d (t i) ≠ 0 ∧ movingGradient rho (p (t i),x (p (t i))) = 0 ∧
          ((x (p (t i))).2-(x (p (t i))).1)/d (t i) = τ (p (t i)) ∧
          IsMinOn (E (t i)) (Icc (k-R) (k+R)) (m i)) →
        ∀ᶠ i in l, E (t i) (m i)/(d (t i))^2 = B (t i) := by
  intro H D p d E face
  obtain ⟨B,hB₀,hB,hDeriv,_,hRule⟩ :=
    actual_face_level_smooth_on_ray_with_witness (slope := slope) hRoot hk hR hW₀ hW hx₀ hx hτ₀ hτ
  exact ⟨B,hB₀,hB,hDeriv,hRule⟩

end
end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.FaceLevel
