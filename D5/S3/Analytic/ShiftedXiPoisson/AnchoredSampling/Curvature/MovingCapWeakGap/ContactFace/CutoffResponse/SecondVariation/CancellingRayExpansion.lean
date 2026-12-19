/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellingRayExpansion
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellingRayExpansion
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform volume comparison and a cutoff threshold along the slope that cancels the linear term. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.QuadraticCutoff
open Filter Set Real MeasureTheory
open scoped Topology ContDiff symmDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap QuarticDepthInfima WeightedCappedLimit JointDirectionReduction
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactSignedDensity

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.CancellationRay (cutoff_coefficient_signs ray_above_contact)

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellingRayExpansion

noncomputable section

/-- The actual cutoff volume restricted to the cancelling ray has a uniform
quadratic expansion on bounded rescaled cutoff intervals. -/
theorem cancelling_ray_cutoff_threshold {rho : ℝ}
    (hr : anchorRadialNumerator rho = 0) :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (cap, weight, depth, direction) := input
      lineHessian (normalizeCost 1 0 weight cap) depth direction
    let A := anchorScaleCoefficient rho 1
    let g := leadingGap rho 1
    let k := (3*g/(2*A))^((5 : ℝ)⁻¹)
    let D := radialCoefficient rho rho 1
    let H := 5*A
    let a := H*D/(H+D)
    let G := jointSeparation rho (0,k,k)
    let C := 32*k*(√a)^3/(3*G*√H)
    let u := D/(H+D)
    let α := 7*A-rho*deriv (fun r => anchorScaleCoefficient r 1) rho
    let γ := 2*g-rho*deriv (fun r => leadingGap r 1) rho
    let s := (k^2*α+γ/k^3)/(2*D)-k^2
    let At := C*(4*k-3*(k*α-3*γ/(2*k^4))/(H+D)+2*s*u^2/k)
    let Aw := -2*C*u^2/k
    let criticalSlope := At/(-Aw)
    let response := 16*k*√a/(G*√H)
    ∃ (W b : ℝ → ℝ) (R b₀ : ℝ), W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ HasDerivAt W s 0 ∧
      0 < R ∧ criticalSlope > s ∧ 0 < response ∧
      b₀ = NymanTaylor.reducedQuadraticCoefficient rho k s criticalSlope ∧
      ∀ L ε η : ℝ, 0 < L → 0 < ε → 0 < η → ∀ᶠ t in 𝓝[>] (0:ℝ),
        let w := k+criticalSlope*t
        let e (y : (ℝ × ℝ) × (ℝ × ℝ)) := readH (capAt rho (t,w),t^5,y.1,y.2)
        let Q := sInf (e '' cappedUnitDirections)
        let d := w-W t
        0 < d ∧ (∃ y ∈ cappedUnitDirections, e y = Q ∧
          ∀ z ∈ cappedUnitDirections, e z = Q → z.1 = y.1 ∧ z.1.2 ≠ 1) ∧
        ∀ y ∈ cappedUnitDirections, e y = Q →
          let E (m : ℝ) := normalizedReferenceExcess rho w (t,scaledDepth t y.1,(m,m))
          ∃ m ∈ Ioo (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m ∧
            (∀ r ∈ Icc (k-R) (k+R), E r = E m → r = m) ∧
            ∀ m' ∈ Icc (k-R) (k+R), IsMinOn E (Icc (k-R) (k+R)) m' →
              E m'/d^2 = b t ∧
              ∀ ell ∈ Icc (-L) L,
              let S := contactSamples e y.2 (Q+t^2*E m'+t^4*d^2*ell)
              let V := volume.real (branchGate t (fun β => arcsin (t*β)) S ∆
                branchGate t (fun β => π-arcsin (t*β)) S)
              let threshold := -b₀/response
              |(V/(t*d^3)-C)/t^2-b₀-response*ell| ≤ ε ∧
                (ell ≤ threshold-η → V/(t*d^3) < C) ∧
                (threshold+η ≤ ell → C < V/(t*d^3)) := by
  intro readH A g k D H a G C u α γ s At Aw criticalSlope response
  obtain ⟨hρ,hA,_,hD,hk,_⟩ := moving_stationary_branch hr (k := k) rfl
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hG : 0 < G := by
    obtain ⟨_,_,hSep,_⟩ := moving_joint_profile_extension (w := k) (q := k) hρ hk.ne'
    simpa [G,movingCap] using hSep
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hResponse : 0 < response := by dsimp only [response]; positivity
  obtain ⟨_,_,hAdmissible,hCancel⟩ := cutoff_coefficient_signs hr (k := k) rfl hC
  have hAbove : s < criticalSlope := hAdmissible
  have hLinear : At+criticalSlope*Aw = 0 := (hCancel criticalSlope).2 rfl
  obtain ⟨W,R,T,hW₀,hWdiff,hR,hT,hWindow,hSlope,hApprox⟩ :=
    actual_cutoff_quadratic_expansion_with_series (rho := rho) hr
  obtain ⟨b₀,Wc,x,b,hApprox⟩ := hApprox criticalSlope
  rcases hApprox with ⟨_,_,_,_,_,_,_,_,_,_,hSeries,hBounds⟩
  have hSeriesEq := hSeries hAbove.ne'
  refine ⟨W,b,R,b₀,hW₀,hWdiff,hSlope,hR,hAbove,hResponse,hSeriesEq,?_⟩
  intro L ε η hL hε hη
  let precision := min ε (response*η/2)
  have hp : 0 < precision := lt_min hε (half_pos (mul_pos hResponse hη))
  obtain ⟨δ,hδ,hδT,hResult⟩ := hBounds L precision hL hp
  have hDen : 0 < 1+|criticalSlope| := by positivity
  have hNear : ∀ᶠ t in 𝓝[>] (0:ℝ), t < δ/(1+|criticalSlope|) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hδ hDen))
  have hAboveEventually : ∀ᶠ t in 𝓝[>] (0:ℝ), W t < k+criticalSlope*t :=
    ray_above_contact hW₀ hSlope hAbove
  filter_upwards [hNear,hAboveEventually,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht hWt htpos
  change 0 < t at htpos
  let w := k+criticalSlope*t
  have hδ' := (lt_div_iff₀ hDen).mp ht
  have hProd := mul_nonneg (abs_nonneg criticalSlope) htpos.le
  have htδ : t < δ := by nlinarith only [hδ',hProd]
  have hwδ : |w-k| < δ := by
    rw [show w-k = criticalSlope*t by dsimp [w]; ring,abs_mul,abs_of_pos htpos]
    nlinarith only [hδ',htpos]
  obtain ⟨⟨y,hy,hQ,hUnique⟩,hMin⟩ := hWindow t w htpos (htδ.trans_le hδT) (hwδ.trans_le hδT)
  refine ⟨sub_pos.mpr hWt,⟨y,hy,hQ,?_⟩,?_⟩
  · intro z hz hZ
    obtain ⟨heq, hface⟩ := hUnique z hz hZ
    exact ⟨heq, fun hz₁ => (not_le_of_gt hWt) (hface.mp hz₁)⟩
  intro y' hy' hQ' E
  obtain ⟨m,hm,hmMin,hmUnique⟩ := hMin y' hy' hQ' hWt
  refine ⟨m,hm,hmMin,hmUnique,?_⟩
  intro m' hm' hmMin'
  obtain ⟨hFace,hVolume⟩ := hResult t htpos htδ hWt y' hy' hQ' m' hm' hmMin'
  refine ⟨hFace,?_⟩
  intro ell hEll S V threshold
  have h := hVolume ell hEll
  change |V/(t*(w-W t)^3)-(C+(At+criticalSlope*Aw)*t+(b₀+(16*k*√a/(G*√H))*ell)*t^2)| ≤ precision*t^2 at h
  rw [hLinear,zero_mul,add_zero] at h
  have hEq : (V/(t*(w-W t)^3)-C)/t^2-b₀-16*k*√a/(G*√H)*ell =
      (V/(t*(w-W t)^3)-(C+(b₀+16*k*√a/(G*√H)*ell)*t^2))/t^2 := by
    field_simp [htpos.ne']
    ring
  have ht2 : 0 < t^2 := sq_pos_of_pos htpos
  have hPrecise : |(V/(t*(w-W t)^3)-C)/t^2-b₀-response*ell| ≤ precision := by
    dsimp only [response]
    rw [hEq,abs_div,abs_of_pos ht2]
    exact (div_le_iff₀ ht2).2 h
  have hMargin : precision ≤ response*η/2 := min_le_right _ _
  have hCenter : response*threshold = -b₀ := by
    change response * (-b₀/response) = -b₀
    field_simp [hResponse.ne'] <;> ring
  have hStrict : 0 < response*η := mul_pos hResponse hη
  obtain ⟨hlo,hhi⟩ := abs_le.mp hPrecise
  refine ⟨hPrecise.trans (min_le_left _ _),?_,?_⟩
  · intro hbelow
    have h := mul_le_mul_of_nonneg_left hbelow hResponse.le
    have hnegative : (V/(t*(w-W t)^3)-C)/t^2 < 0 := by
      rw [mul_sub] at h
      linarith only [h, hCenter, hhi, hMargin, hStrict]
    have hneg := (div_lt_iff₀ ht2).mp hnegative
    linarith only [hneg]
  · intro habove
    have h := mul_le_mul_of_nonneg_left habove hResponse.le
    have hpositive : 0 < (V/(t*(w-W t)^3)-C)/t^2 := by
      rw [mul_add] at h
      linarith only [h, hCenter, hlo, hMargin, hStrict]
    have hpos := (lt_div_iff₀ ht2).mp hpositive
    linarith only [hpos]

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CancellingRayExpansion
