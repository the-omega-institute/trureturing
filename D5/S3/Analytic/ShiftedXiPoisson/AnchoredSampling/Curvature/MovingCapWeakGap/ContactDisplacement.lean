/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDisplacement
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactDisplacement
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform displacement of minimizing depths and its critical-window limit at moving-cap contact. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactValueLoss

/-! Displacement of minimizing depths at moving-cap contact. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDisplacement

open Filter Set Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapWeakGap FixedCapAnchorRadial SignedDirectionGain WeightedCappedLimit QuarticDepthInfima
open JointDirectionReduction MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactSlope MovingCapWeakGap.ContactDeficit
open MovingCapWeakGap.ContactValueLoss

noncomputable section

private theorem projection_error_of_quadratic_comparison {a b ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : ε < 1)
    {s x : ℝ × ℝ} (hx : x.1 ≤ x.2) {f : ℝ × ℝ → ℝ}
    (hMin : f x ≤ f (s + (-b * max 0 (s.1 - s.2) / (a+b),
      a * max 0 (s.1 - s.2) / (a+b)))) :
    let d := max 0 (s.1 - s.2)
    let P := s + (-b*d/(a+b), a*d/(a+b))
    let F (z : ℝ × ℝ) := a*z.1^2 + b*z.2^2
    (1-ε)*F (x-s) ≤ f x-f s →
    f P-f s ≤ (1+ε)*F (P-s) →
    F (x-P) ≤ (2*ε/(1-ε))*F (P-s) := by
  intro d P F hLow hHigh
  have hExcess : F (P-s) + F (x-P) ≤ F (x-s) :=
    weighted_projection_excess ha.le hb.le hx
  have hPos : 0 < 1-ε := sub_pos.mpr hε
  have hCmp : (1-ε)*(F (P-s) + F (x-P)) ≤ (1+ε)*F (P-s) := by
    exact (mul_le_mul_of_nonneg_left hExcess hPos.le).trans
      (hLow.trans ((sub_le_sub_right hMin (f s)).trans hHigh))
  suffices F (x-P) ≤ (2*ε*F (P-s))/(1-ε) by
    rwa [div_mul_eq_mul_div]
  exact (le_div_iff₀ hPos).2 (by nlinarith only [hCmp])

private theorem projection_distance_of_quadratic_comparison {a b η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hη : 0 < η) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ {s x : ℝ × ℝ}, x.1 ≤ x.2 →
      ∀ {f : ℝ × ℝ → ℝ},
        let d := max 0 (s.1 - s.2)
        let P := s + (-b*d/(a+b), a*d/(a+b))
        let F (z : ℝ × ℝ) := a*z.1^2 + b*z.2^2
        f x ≤ f P →
        (1-ε)*F (x-s) ≤ f x-f s →
        f P-f s ≤ (1+ε)*F (P-s) →
        ‖x-P‖ ≤ η*d := by
  let m := min a b
  let C := a*b/(a+b)
  have hm : 0 < m := lt_min ha hb
  have hC : 0 < C := div_pos (mul_pos ha hb) (add_pos ha hb)
  let ε := min (1/2 : ℝ) (m*η^2/(4*C))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (by positivity) (by positivity))
  have hεHalf : ε ≤ 1/2 := min_le_left _ _
  have hεOne : ε < 1 := hεHalf.trans_lt (by norm_num)
  refine ⟨ε,⟨hε,hεOne⟩,?_⟩
  intro s x hx f d P F hMin hLo hHi
  have hd : 0 ≤ d := le_max_left _ _
  have hErr : F (x-P) ≤ (2*ε/(1-ε))*F (P-s) :=
    projection_error_of_quadratic_comparison ha hb hεOne hx hMin hLo hHi
  have hProjection : F (P-s) = C*d^2 := weighted_projection_cost a b s
  have hCoeff : 2*ε/(1-ε)*C ≤ m*η^2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sub_pos.mpr hεOne)).2
    have h₁ : ε * (4*C) ≤ m*η^2 :=
      (mul_le_mul_of_nonneg_right (min_le_right (1/2 : ℝ) (m*η^2/(4*C))) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have h₂ := mul_le_mul_of_nonneg_right
      (show (1/2 : ℝ) ≤ 1-ε by linarith only [hεHalf])
      (show 0 ≤ m*η^2 by positivity)
    nlinarith only [h₁,h₂]
  have hLower (z : ℝ × ℝ) : m*‖z‖^2 ≤ F z := by
    dsimp only [F]
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
      exact (mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg z.2)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]
      exact (mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg z.1)).trans
        (le_add_of_nonneg_right (by positivity))
  rw [hProjection, ← mul_assoc] at hErr
  have hN := (hLower (x-P)).trans (hErr.trans
    (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg d)))
  rw [mul_assoc, ← mul_pow] at hN
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη.le hd)).mp
    (le_of_mul_le_mul_left hN hm)

set_option maxHeartbeats 1000000 in
private theorem stationary_projection_distance {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hkDef : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    {s : ℝ × ℝ → ℝ × ℝ} (hs0 : s (0,k) = (k,k)) (hs : ContinuousAt s (0,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,s p) = 0) :
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (normalizeCost 1 0 (p.1^5) (capAt rho p)) y.1 y.2
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    let A := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    ∀ η > 0, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
      ∀ y ∈ cappedUnitDirections, H p y = Q p →
        let d := max 0 ((s p).1-(s p).2)
        let P := s p+(-D*d/(A+D), A*d/(A+D))
        ‖scaledDepth p.1 y.1-P‖ ≤ η*d := by
  intro H Q A D η hη
  obtain ⟨hρ,hA,_,hD,hk,hScale,_,_,_⟩ := moving_stationary_branch hRoot hkDef
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < D := hD
  obtain ⟨ε,hε,hProjection⟩ := projection_distance_of_quadratic_comparison ha hb hη
  have hCompare := attained_stationary_profile_comparison hRoot hkDef hs0 hs hStat ε hε.1
  filter_upwards [hCompare] with p hP
  intro ht y hy hAtt
  obtain ⟨hz,_,hMin,hLo,hHi⟩ := hP ht y hy hAtt
  exact hProjection hz (f := fun x => movingJointProfile rho (p.1,p.2,x)) hMin hLo hHi

private theorem displacement_of_relative_offset {z s b : ℝ × ℝ} {d e ε : ℝ}
    (hε : 0 < ε) (he : 0 ≤ e) (hb : ‖b‖ ≤ 1)
    (hGap : (1-min (ε/4) (1/4))*e ≤ d ∧ d ≤ (1+min (ε/4) (1/4))*e)
    (hProj : ‖z-(s+d • b)‖ ≤ min (ε/4) (1/4)*d) :
    ‖z-s-e • b‖ ≤ ε*e := by
  let δ := min (ε/4) (1/4)
  have hδ : 0 ≤ δ := le_min (by positivity) (by norm_num)
  have hδUp : δ ≤ 1/4 := min_le_right _ _
  have hδε : δ ≤ ε/4 := min_le_left _ _
  have hDiff : |d-e| ≤ δ*e := by
    apply abs_le.mpr
    constructor <;> nlinarith only [hGap.1,hGap.2]
  have hV : ‖(d-e) • b‖ ≤ δ*e := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (by simpa using hDiff)
  have hEq : z-s-e • b = z-(s+d • b)+(d-e) • b := by
    rw [sub_smul]
    abel
  have hD : d ≤ 2*e := hGap.2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hδUp]) he)
  calc
    ‖z-s-e • b‖ ≤ ‖z-(s+d • b)‖+‖(d-e) • b‖ := hEq ▸ norm_add_le _ _
    _ ≤ δ*(2*e)+δ*e := add_le_add
      (hProj.trans (mul_le_mul_of_nonneg_left hD hδ)) hV
    _ ≤ ε*e := by
      have h := mul_le_mul_of_nonneg_right hδε he
      have h' := mul_nonneg hε.le he
      linarith only [h,h']

private theorem projection_direction_norm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ‖((-b/(a+b),a/(a+b)) : ℝ × ℝ)‖ ≤ 1 := by
  have hp := add_pos ha hb
  rw [Prod.norm_def,max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hNeg : -b/(a+b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hp.le
  have hPos : 0 ≤ a/(a+b) := div_nonneg ha.le hp.le
  rw [abs_of_nonpos hNeg,abs_of_nonneg hPos,neg_div,neg_neg]
  constructor <;> apply (div_le_one₀ hp).2 <;> linarith only [ha,hb]

set_option maxHeartbeats 1000000 in
/-- Weighted projection controls the displacement of every attained minimizing depth pair. -/
theorem moving_cap_contact_displacement :
    let readH (input : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
      let (c, w, x, d) := input
      lineHessian (normalizeCost 1 0 w c) x d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := 5 * anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let b : ℝ × ℝ := (-D/(A+D),A/(A+D))
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let M := -k^2 - (k^2*deriv (anchorScaleCoefficient rho) 1 +
      deriv (leadingGap rho) 1/k^3)/(2*D)
    let H (p : ℝ × ℝ) (y : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readH (rho/(1-p.1*p.2),p.1^5,y.1,y.2)
    let Q (p : ℝ × ℝ) := sInf (H p '' cappedUnitDirections)
    ∃ s : ℝ × ℝ → ℝ × ℝ, s (0,k) = (k,k) ∧ ContDiffAt ℝ 2 s (0,k) ∧
      (∀ᶠ v in 𝓝 ((0,k),(k,k)), movingGradient rho v = 0 ↔ s v.1 = v.2) ∧
      ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧ HasDerivAt W M 0 ∧
        (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
          ∃ y ∈ cappedUnitDirections, H p y = Q p ∧
            ∀ z ∈ cappedUnitDirections, H p z = Q p → z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
        (∀ ε > 0, ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
          ∀ y ∈ cappedUnitDirections, H p y = Q p →
            let e := max 0 (W p.1-p.2)
            ‖scaledDepth p.1 y.1-s p-e • b‖ ≤ ε*e) ∧
        ∀ {w : ℝ → ℝ} {L : ℝ}, Tendsto (fun t => (w t-k)/t) (𝓝[>] 0) (𝓝 L) →
          ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
            (∀ᶠ t in 𝓝[>] 0, y t ∈ cappedUnitDirections ∧ H (t,w t) (y t) = Q (t,w t)) →
            Tendsto (fun t => t⁻¹ • (scaledDepth t (y t).1-s (t,w t))) (𝓝[>] 0)
              (𝓝 (max 0 (M-L) • b)) := by
  intro readH rho hRoot A D b k M H Q
  obtain ⟨_,hA,_,hD,hk,hBal,_,_,s,hs0,hs,hStat,hUnique,hZero⟩ :=
    moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨U,hU0,hU,hRootU,hUOpt⟩ :=
    moving_contact_curve hRoot hk hA hBal rfl hs0 hs hStat hUnique hZero
  obtain ⟨_,W,hW0,hW,hWM,hWOpt,_⟩ := moving_cap_contact_slope hRoot
  change W 0 = k at hW0
  change HasDerivAt W M 0 at hWM
  have hCut : ∀ᶠ p in 𝓝 (0,k), 0 < p.1 → (p.2 ≤ U p.1 ↔ p.2 ≤ W p.1) := by
    filter_upwards [hUOpt,hWOpt] with p hu hw
    intro ht
    obtain ⟨x,d,hxd,hValue,hActive,hClass⟩ := hu ht
    obtain ⟨x',d',hx'd',hValue',hActive',_⟩ := hw ht
    have he : x' = x := ((hClass (x',d') hx'd').mp hValue').1
    rw [he] at hActive'
    exact hActive.symm.trans hActive'
  have hUeq := nearby_lower_cuts_eq
    (hU0 ▸ hU.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hW0 ▸ hW.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hCut
  have hUeqOn : ∀ᶠ t : ℝ in 𝓝 0, 0 < t → U t = W t := eventually_nhdsWithin_iff.mp hUeq
  have hBound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∀ y ∈ cappedUnitDirections, H p y = Q p →
          let e := max 0 (W p.1-p.2)
          ‖scaledDepth p.1 y.1-s p-e • b‖ ≤ ε*e := by
    let δ := min (ε/4) (1/4)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have ha : 0 < A := by dsimp [A]; positivity
    have hb : ‖b‖ ≤ 1 := projection_direction_norm ha hD
    have hGap := reflected_depth_gap hδ hδ₁ hs hZero hU.continuousAt hU0 hRootU
    have hProj := stationary_projection_distance hRoot rfl hs0 hs.continuousAt hStat δ hδ
    filter_upwards [hGap,hProj,(continuous_fst.continuousAt.tendsto (x := (0,k))).eventually hUeqOn]
      with p hGap hProj hEq
    intro ht y hy hY e
    let d := max 0 ((s p).1-(s p).2)
    rw [hEq ht] at hGap
    have hRes := hProj ht y hy hY
    have hShift : (-D*d/(A+D), A*d/(A+D)) = d • b := by
      apply Prod.ext <;> simp only [b,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
    change ‖scaledDepth p.1 y.1-(s p+(-D*d/(A+D),A*d/(A+D)))‖ ≤ δ*d at hRes
    rw [hShift] at hRes
    exact displacement_of_relative_offset hε (le_max_left _ _) hb hGap hRes

  refine ⟨s,hs0,hs,hUnique,W,hW0,hW,hWM,?_,hBound,?_⟩
  · filter_upwards [hWOpt] with p hOpt
    intro ht
    obtain ⟨x,d,hxd,hValue,hActive,hAll⟩ := hOpt ht
    refine ⟨(x,d),hxd,hValue,?_⟩
    intro z hz hZ
    exact ⟨((hAll z hz).mp hZ).1, ((hAll z hz).mp hZ).1 ▸ hActive⟩
  intro w L hw y hy
  let e (t : ℝ) := max 0 (W t-w t)
  let Z (t : ℝ) := scaledDepth t (y t).1-s (t,w t)
  let u := max 0 (M-L)
  have hPositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hW : Tendsto w (𝓝[>] 0) (𝓝 k) := by
    have hz := (hw.mul hId).add tendsto_const_nhds (b := k)
    rw [mul_zero, zero_add] at hz
    apply hz.congr'
    filter_upwards [hPositive] with t ht
    rw [div_mul_cancel₀ _ ht.ne']
    ring
  have hSlope := (hasDerivAt_iff_tendsto_slope_left_right.mp hWM).2
  have hSlopeEq : slope W 0 = (fun t => (W t-k)/t) := by
    funext t
    rw [slope_def_field, sub_zero, hW0]
  rw [hSlopeEq] at hSlope
  have hGap : Tendsto (fun t => max 0 ((W t-w t)/t)) (𝓝[>] 0) (𝓝 u) := by
    convert tendsto_const_nhds (x := (0 : ℝ)) |>.max (hSlope.sub hw) using 1
    ext t
    rw [← sub_div]
    congr 2
    ring
  have hOffset : Tendsto (fun t => e t/t) (𝓝[>] 0) (𝓝 u) := by
    apply hGap.congr'
    filter_upwards [hPositive] with t ht
    unfold e
    rw [← zero_div t, max_div_div_right ht.le, zero_div]
  have hResidual : Tendsto (fun t => t⁻¹ • (Z t-e t • b)) (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let C := u+1
    have hC : 0 < C := add_pos_of_nonneg_of_pos (le_max_left _ _) zero_lt_one
    have hNear := hOffset.eventually (Iio_mem_nhds (lt_add_one u))
    have hB := (hId.prodMk_nhds hW).eventually (hBound (ε/C) (div_pos hε hC))
    filter_upwards [hPositive, hNear, hB, hy] with t ht hNear hB hy
    have hEstimate := hB ht (y t) hy.1 hy.2
    change ‖Z t-e t • b‖ ≤ (ε/C)*e t at hEstimate
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    calc
      t⁻¹ * ‖Z t-e t • b‖ ≤ t⁻¹*((ε/C)*e t) :=
        mul_le_mul_of_nonneg_left hEstimate (inv_nonneg.mpr ht.le)
      _ = (ε/C)*(e t/t) := by rw [div_eq_inv_mul]; ring
      _ < (ε/C)*C := mul_lt_mul_of_pos_left hNear (div_pos hε hC)
      _ = ε := div_mul_cancel₀ _ hC.ne'
  have hModel := hOffset.smul (tendsto_const_nhds (x := b))
  have hSum := hResidual.add hModel
  rw [zero_add] at hSum
  apply hSum.congr'
  filter_upwards with t
  change t⁻¹ • (Z t-e t • b) + (e t/t) • b = t⁻¹ • Z t
  rw [smul_sub, smul_smul, div_eq_inv_mul, sub_add_cancel]

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactDisplacement
