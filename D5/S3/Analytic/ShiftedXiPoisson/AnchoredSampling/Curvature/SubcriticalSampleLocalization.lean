/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalSampleLocalization
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalSampleLocalization
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Localization of near-minimizing Hessian samples below the radial threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalSampleLocalization

open Set Filter Topology
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap MovingCapWeakGap SubcriticalJointWeakGap

private theorem scalar_gap {A b k y : ℝ} (hA : 0 < A) (hk : 0 < k) (hy : 0 < y)
    (hBalance : 3*b=A*k^4) :
    A*(y-k)^2 ≤ y*(A*y+b/y^3-(4/3)*A*k) := by
  have hfactor :
      y*(A*y+b/y^3-(4/3)*A*k)-A*(y-k)^2 =
        A*k*(y-k)^2*(2*y+k)/(3*y^2) := by
    field_simp [hy.ne']
    linear_combination hBalance
  apply sub_nonneg.mp
  rw [hfactor]
  positivity

private theorem model_convergence {ι : Type*} {l : Filter ι} {F E : ι → ℝ} {L : ℝ}
    (hL : 0 < L) (hLower : ∀ᶠ i in l, L ≤ F i) (hE : Tendsto E l (𝓝 L))
    (hUpper : ∀ η ∈ Ioo (0 : ℝ) 1, ∀ᶠ i in l, (1-η)*F i ≤ E i) :
    Tendsto F l (𝓝 L) := by
  apply tendsto_order.2
  refine ⟨fun a ha => hLower.mono (fun i hi => ha.trans_le hi), ?_⟩
  intro a ha
  have hPos : 0 < a := hL.trans ha
  let η := (a-L)/(2*a)
  have hη : η ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (sub_pos.mpr ha) (by positivity)
    · apply (div_lt_one (by positivity : 0 < 2*a)).2
      linarith
  have hA : L < (1-η)*a := by
    dsimp [η]
    have hEq : (1-(a-L)/(2*a))*a = (a+L)/2 := by field_simp; ring
    rw [hEq]
    linarith
  filter_upwards [hUpper η hη, hE.eventually (Iio_mem_nhds hA)] with i h₁ h₂
  exact (mul_lt_mul_iff_of_pos_left (sub_pos.mpr hη.2)).1 (h₁.trans_lt h₂)

private theorem linear_model_localization {ι : Type*} {l : Filter ι} {y r E : ι → ℝ} {A b k : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hk : 0 < k) (hBalance : 3*b=A*k^4)
    (hFeas : ∀ᶠ i in l, 0 < y i ∧ y i ≤ r i)
    (hE : Tendsto E l (𝓝 ((4/3)*A*k)))
    (hUpper : ∀ η ∈ Ioo (0 : ℝ) 1, ∀ᶠ i in l,
      (1-η)*(A*r i+b/(y i)^3) ≤ E i) :
    Tendsto y l (𝓝 k) ∧ Tendsto r l (𝓝 k) := by
  let L : ℝ := (4/3)*A*k
  let F (i : ι) := A*r i+b/(y i)^3
  have hL : 0 < L := by dsimp [L]; positivity
  have hScalar (s : ℝ) (hs : 0 < s) : L ≤ A*s+b/s^3 := by
    have h := (mul_nonneg hA.le (sq_nonneg (s-k))).trans
      (scalar_gap hA hk hs hBalance)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hs)
  have hLower : ∀ᶠ i in l, L ≤ F i := by
    filter_upwards [hFeas] with i hi
    exact (hScalar _ hi.1).trans (add_le_add (mul_le_mul_of_nonneg_left hi.2 hA.le) le_rfl)
  have hF : Tendsto F l (𝓝 L) := model_convergence hL hLower hE hUpper
  let excess (i : ι) := F i-L
  have hExcess : Tendsto excess l (𝓝 0) := by simpa [excess] using hF.sub_const L
  have hExcessPos : ∀ᶠ i in l, 0 ≤ excess i := hLower.mono fun _ hi => sub_nonneg.mpr hi
  have hRadial : ∀ᶠ i in l, 0 ≤ r i-y i ∧ r i-y i ≤ excess i/A := by
    filter_upwards [hFeas] with i hi
    have hn := hScalar _ hi.1
    exact ⟨sub_nonneg.mpr hi.2, (le_div_iff₀ hA).2 (by dsimp [excess, F]; linarith)⟩
  have hRdiff : Tendsto (fun i => r i-y i) l (𝓝 0) := by
    have hLim : Tendsto (fun i => excess i/A) l (𝓝 0) := by simpa using hExcess.div_const A
    exact tendsto_const_nhds.squeeze' hLim (hRadial.mono fun _ h => h.1) (hRadial.mono fun _ h => h.2)
  let M := (L+1)/A
  have hYBound : ∀ᶠ i in l, y i ≤ M := by
    filter_upwards [hFeas, hF.eventually (Iio_mem_nhds (lt_add_one L))] with i hi he
    have hnext : A*y i ≤ F i := by
      have hP : 0 ≤ b/(y i)^3 := div_nonneg hb.le (pow_nonneg hi.1.le _)
      exact (mul_le_mul_of_nonneg_left hi.2 hA.le).trans (le_add_of_nonneg_right hP)
    exact (le_div_iff₀ hA).2 (by rw [mul_comm]; exact hnext.trans he.le)
  have hYcontrol : ∀ᶠ i in l, A*(y i-k)^2 ≤ M*excess i := by
    filter_upwards [hFeas, hYBound, hExcessPos] with i hi hB hP
    have hExpand : A*y i+b/(y i)^3-L ≤ excess i := by
      exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left hi.2 hA.le) le_rfl) _
    exact (scalar_gap hA hk hi.1 hBalance).trans <|
      (mul_le_mul_of_nonneg_left hExpand hi.1.le).trans (mul_le_mul_of_nonneg_right hB hP)
  have hError : Tendsto (fun i => M*excess i) l (𝓝 0) := by
    simpa using hExcess.const_mul M
  have hY : Tendsto y l (𝓝 k) := by
    apply Metric.tendsto_nhds.2
    intro η hη
    have hη2 : 0 < A*η^2 := by positivity
    filter_upwards [hYcontrol, hError.eventually (Iio_mem_nhds hη2)] with i hi hUpper'
    rw [Real.dist_eq]
    by_contra! hBad
    have hSq := pow_le_pow_left₀ hη.le hBad 2
    rw [sq_abs] at hSq
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hSq hA.le).trans hi)) hUpper'
  exact ⟨hY, by simpa using hRdiff.add hY⟩

set_option maxHeartbeats 1200000 in
/-- Below-threshold Hessian near-minimizers approach the optimum boundary half-gap. -/
theorem subcritical_near_minimizers_localize :
    let readHessian (input : ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      lineHessian (normalizeCost 1 input.1 input.2.1 input.2.2.1) input.2.2.2.1 input.2.2.2.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    (∀ᶠ e in 𝓝[>] 0, cap e < rho) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ e in 𝓝[>] 0, share e ∈ Icc 0 1) →
    let delta (e : ℝ) := rho/cap e-1
    Tendsto (fun e => e/(delta e)^5) (𝓝[>] 0) (𝓝 0) →
    let ell (e : ℝ) := quarterRoot (e/delta e)
    let k := (3*leadingGap rho 1/limitSlope rho)^((4 : ℝ)⁻¹)
    ∀ {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}, (∀ᶠ e in 𝓝[>] 0, p e ∈ cappedUnitDirections) →
    let G (e : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :=
      readHessian (e*share e,e*(1-share e),cap e,q)
    let Q (e : ℝ) := sInf (G e '' cappedUnitDirections)
    Tendsto (fun e => (G e (p e)-Q e)/(delta e*ell e)) (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun e => capGap (p e)/ell e) (𝓝[>] 0) (𝓝 k) ∧
    Tendsto (fun e => (1-capMean (p e))/ell e) (𝓝[>] 0) (𝓝 k) := by
  intro readHessian rho hRoot cap hc hSub share hShare delta hSmall ell k p hp G Q hNear
  let A := limitSlope rho
  have hr : rho ∈ Ioo 0 1 := by
    obtain ⟨r, hBracket, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
    rw [hUnique rho hRoot]
    exact ⟨(by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
      hBracket.2.trans (by norm_num)⟩
  have hCap : ∀ᶠ e in 𝓝[>] 0, cap e ∈ Ioo 0 rho := by
    filter_upwards [hc.eventually (Ioi_mem_nhds hr.1),hSub] with e hPos hLess
    exact ⟨hPos,hLess⟩
  let X := (ℝ × ℝ) × (ℝ × ℝ)
  let H (e : ℝ) (p : X) := lineHessian (normalizeCost 1 0 0 (cap e)) p.1 p.2
  let b := leadingGap rho 1
  let L := (4/3)*A*k
  let R (e : ℝ) := delta e*ell e
  have hT : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hDelta : Tendsto delta (𝓝[>] 0) (𝓝 0) := by
    simpa [delta,hr.1.ne'] using ((tendsto_const_nhds (x := rho)).div hc hr.1.ne').sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hPos : ∀ᶠ e in 𝓝[>] 0, 0 < e ∧ 0 < delta e := by
    filter_upwards [hT,hCap] with e he hce
    exact ⟨he,sub_pos.mpr ((one_lt_div hce.1).2 hce.2)⟩
  have hR : Tendsto R (𝓝[>] 0) (𝓝 0) :=
    (subcritical_scale_limits hPos hDelta hSmall).2.2
  have hRPos : ∀ᶠ e in 𝓝[>] 0, 0 < R e :=
    hPos.mono fun _ h => mul_pos h.2 (Real.rpow_pos_of_pos (div_pos h.1 h.2) _)
  have hmBase : ∀ᶠ e in 𝓝[>] (0 : ℝ), min 1 (rho/cap e) = 1 :=
    hCap.mono fun _ he => min_eq_left ((one_le_div he.1).2 he.2.le)
  have hQ : Tendsto (fun e => diagonalCurvature (cap e) 1) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
    refine (cap_baseline_limit hr hc).congr' ?_
    filter_upwards [hmBase] with e hm
    simp only [capBaseline,hm]
  have hBounds : ∀ᶠ e in 𝓝[>] 0, ∀ p ∈ cappedUnitDirections,
      diagonalCurvature (cap e) 1 ≤ H e p ∧ H e p ≤ G e p := by
    filter_upwards [hT,hCap,hShare,hmBase] with e he hce hs hm p hp
    have hce0 : cap e ∈ Ioo 0 1 := ⟨hce.1,hce.2.trans hr.2⟩
    have hce' : cap e ∈ Ioc 0 1 := ⟨hce.1,hce0.2.le⟩
    have h := (pure_anchor_glb_image hce0 hRoot).1 ⟨p,hp,rfl⟩
    rw [hm] at h
    refine ⟨h,?_⟩
    change H e p ≤ lineHessian (normalizeCost 1 (e*share e) (e*(1-share e)) (cap e)) p.1 p.2
    rw [hessian_add_weights hce' hp]
    have hI := fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hce' hp
    have hO := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hce' hp
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg he.le hs.1) hI)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr hs.2)) hO))
  have hA : 0 < A := limitSlope_pos hr
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hRatioPos : 0 < 3*b/A := by positivity
  have hk : 0 < k := Real.rpow_pos_of_pos hRatioPos _
  have hBalance : 3*b = A*k^4 := by
    rw [show k^4 = 3*b/A from quarter_root_pow_four hRatioPos.le, ← mul_div_assoc,
      mul_comm A, mul_div_cancel_right₀ _ hA.ne']
  have hValue := subcritical_joint_weak_gap_asymptotic hRoot hc hSub hShare hSmall
  change Tendsto (fun e => (Q e-diagonalCurvature (cap e) 1)/
    ((delta e)^(3/4 : ℝ)*e^(1/4 : ℝ))) (𝓝[>] 0) (𝓝 L) at hValue
  have hValueScaled : Tendsto (fun e => (Q e-diagonalCurvature (cap e) 1)/R e)
      (𝓝[>] 0) (𝓝 L) := by
    refine hValue.congr' ?_
    filter_upwards [hPos] with e he
    rw [show R e = (delta e)^(3/4 : ℝ)*e^(1/4 : ℝ) from (subcritical_scale_exact he.1 he.2).2.2]
  let E (e : ℝ) := (G e (p e)-diagonalCurvature (cap e) 1)/R e
  have hEnergy : Tendsto E (𝓝[>] 0) (𝓝 L) := by
    have hSum := hNear.add hValueScaled
    rw [zero_add] at hSum
    refine hSum.congr ?_
    intro e
    change (G e (p e)-Q e)/R e + (Q e-diagonalCurvature (cap e) 1)/R e = E e
    rw [← add_div]
    simp [E]
  have hUnscaled : Tendsto (fun e => G e (p e)-diagonalCurvature (cap e) 1) (𝓝[>] 0) (𝓝 0) := by
    have hProd := hEnergy.mul hR
    rw [mul_zero] at hProd
    refine hProd.congr' ?_
    filter_upwards [hRPos] with e he
    exact div_mul_cancel₀ _ he.ne'
  have hG : Tendsto (fun e => G e (p e)) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
    simpa only [zero_add, sub_add_cancel] using hUnscaled.add hQ
  have hH : Tendsto (fun e => H e (p e)) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
    refine hQ.squeeze' hG ?_ ?_
    · filter_upwards [hp,hBounds] with e he hB
      exact (hB (p e) he).1
    · filter_upwards [hp,hBounds] with e he hB
      exact (hB (p e) he).2
  have hLoc := moving_anchor_localization hr hRoot hc hp hH
  have hFeas : ∀ᶠ e in 𝓝[>] 0, 0 < capGap (p e)/ell e ∧
      capGap (p e)/ell e ≤ (1-capMean (p e))/ell e := by
    filter_upwards [hp,hPos] with e he h
    have hEll : 0 < ell e := Real.rpow_pos_of_pos (div_pos h.1 h.2) _
    have hOrder := he.1.2.1
    have hCapTop := he.1.2.2
    refine ⟨div_pos ?_ hEll, div_le_div_of_nonneg_right ?_ hEll.le⟩
    · dsimp [capGap, halfGap]
      linarith only [hOrder]
    · dsimp [capGap, capMean, halfGap]
      linarith only [hCapTop]
  exact linear_model_localization hA hb hk hBalance hFeas hEnergy
    (fun η hη => subcritical_joint_pointwise hr hRoot hη hc hCap hShare hT hp hLoc)

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalSampleLocalization
