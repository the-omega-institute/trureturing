/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalJointWeakGap
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalJointWeakGap
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Weak-gap curvature as the cap approaches the radial threshold from below. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

/-! Joint weak-gap asymptotics below the radial threshold. -/

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open private diagonalCurvature_deriv from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

private noncomputable def radialSlopeFactor (rho c x : ℝ) :=
  c*(76-53*(rho+c*x)+24*(rho^2+rho*(c*x)+(c*x)^2))/(2*(1-c*x)^2*x^6)

private theorem diagonalCurvature_secant {rho c m : ℝ} (hc : c ∈ Ioo 0 1)
    (hm : m ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) :
    ∃ x ∈ Ioo m 1,
      (diagonalCurvature c m-diagonalCurvature c 1)/(1-m) =
        radialSlopeFactor rho c x * (rho/c-1+(1-x)) := by
  have hDeriv {x : ℝ} (hx : x ∈ Icc m 1) :=
    diagonalCurvature_deriv (c := c) (hm.1.trans_le hx.1)
      ((mul_le_of_le_one_right hc.1.le hx.2).trans_lt hc.2)
  have hCont : ContinuousOn (diagonalCurvature c) (Icc m 1) :=
    fun x hx => (hDeriv hx).continuousAt.continuousWithinAt
  have hStrip (x : ℝ) (hx : x ∈ Ioo m 1) := hDeriv (show x ∈ Icc m 1 from ⟨hx.1.le,hx.2.le⟩)
  obtain ⟨x,hx,hEq⟩ := exists_hasDerivAt_eq_slope (diagonalCurvature c)
    (fun x => -anchorRadialNumerator (c*x)/(2*(1-c*x)^2*x^6)) hm.2 hCont hStrip
  refine ⟨x,hx,?_⟩
  have hSplit : anchorRadialNumerator (c*x) = (rho-c*x)*
      (76-53*(rho+c*x)+24*(rho^2+rho*(c*x)+(c*x)^2)) := by
    unfold anchorRadialNumerator at *
    linear_combination hRoot
  have hDiff : c*(rho/c-1+(1-x)) = rho-c*x := by
    field_simp [hc.1.ne']
    ring
  calc
    _ = -((diagonalCurvature c 1-diagonalCurvature c m)/(1-m)) := by rw [← neg_div,neg_sub]
    _ = anchorRadialNumerator (c*x)/(2*(1-c*x)^2*x^6) := by rw [← hEq,← neg_div,neg_neg]
    _ = _ := by
      unfold radialSlopeFactor
      rw [hSplit,div_mul_eq_mul_div]
      congr 1
      rw [← hDiff]
      ring

private theorem radial_slope_factor_limit {rho : ℝ} (hr : rho ∈ Ioo 0 1) :
    Tendsto (fun a : ℝ × ℝ => radialSlopeFactor rho a.1 a.2) (𝓝 (rho,1))
      (𝓝 (rho*(76-106*rho+72*rho^2)/(2*(1-rho)^2))) := by
  have h : ContinuousAt (fun a : ℝ × ℝ => radialSlopeFactor rho a.1 a.2) (rho,1) := by
    unfold radialSlopeFactor
    fun_prop (disch := first | positivity | simp [(sub_pos.mpr hr.2).ne'])
  convert h.tendsto using 2
  simp only [radialSlopeFactor,mul_one,one_pow]
  ring

private theorem radial_secant_witness {ι : Type*} {l : Filter ι}
    {rho : ℝ} (hr : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    {cap m : ι → ℝ} (hm : Tendsto m l (𝓝 1))
    (hCap : ∀ᶠ i in l, cap i ∈ Ioo 0 rho) (hMean : ∀ᶠ i in l, m i ∈ Ioo 0 1) :
    ∃ x : ι → ℝ, Tendsto x l (𝓝 1) ∧ ∀ᶠ i in l, x i ∈ Ioo (m i) 1 ∧
      (diagonalCurvature (cap i) (m i)-diagonalCurvature (cap i) 1)/(1-m i) =
        radialSlopeFactor rho (cap i) (x i)*(rho/cap i-1+(1-x i)) := by
  classical
  let x (i : ι) := if hi : cap i ∈ Ioo 0 rho ∧ m i ∈ Ioo 0 1 then
    Classical.choose (diagonalCurvature_secant ⟨hi.1.1,hi.1.2.trans hr.2⟩ hi.2 hRoot)
    else 1
  have hx : ∀ᶠ i in l, x i ∈ Ioo (m i) 1 ∧
      (diagonalCurvature (cap i) (m i)-diagonalCurvature (cap i) 1)/(1-m i) =
        radialSlopeFactor rho (cap i) (x i)*(rho/cap i-1+(1-x i)) := by
    filter_upwards [hCap,hMean] with i hci hmi
    have hi : cap i ∈ Ioo 0 rho ∧ m i ∈ Ioo 0 1 := ⟨hci,hmi⟩
    simp only [x,dite_eq_left hi]
    exact Classical.choose_spec (diagonalCurvature_secant ⟨hi.1.1,hi.1.2.trans hr.2⟩ hi.2 hRoot)
  have hxT : Tendsto x l (𝓝 1) :=
    hm.squeeze' tendsto_const_nhds (hx.mono fun _ h => h.1.1.le) (hx.mono fun _ h => h.1.2.le)
  exact ⟨x,hxT,hx⟩

private theorem subcritical_radial_lower {ι : Type*} {l : Filter ι}
    {rho K : ℝ} (hr : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    {cap m : ι → ℝ} (hc : Tendsto cap l (𝓝 rho)) (hm : Tendsto m l (𝓝 1))
    (hCap : ∀ᶠ i in l, cap i ∈ Ioo 0 rho) (hMean : ∀ᶠ i in l, m i ∈ Ioo 0 1)
    (hK : 0 ≤ K) (hKlt : K < rho*(76-106*rho+72*rho^2)/(2*(1-rho)^2)) :
    ∀ᶠ i in l, K*(rho/cap i-1)*(1-m i) ≤
      diagonalCurvature (cap i) (m i)-diagonalCurvature (cap i) 1 := by
  obtain ⟨x,hxT,hx⟩ := radial_secant_witness hr hRoot hm hCap hMean
  have hPair : Tendsto (fun i => (cap i,x i)) l (𝓝 (rho,1)) := hc.prodMk_nhds hxT
  have hSlope := (radial_slope_factor_limit hr).comp hPair
  filter_upwards [hx,hSlope.eventually (Ioi_mem_nhds hKlt),hCap,hMean] with i hi hKi hci hmi
  change K < radialSlopeFactor rho (cap i) (x i) at hKi
  have hd : 0 < rho/cap i-1 := sub_pos.mpr ((one_lt_div hci.1).2 hci.2)
  have hInner : K*(rho/cap i-1) ≤ K*(rho/cap i-1+(1-x i)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sub_nonneg.mpr hi.1.2.le)) hK
  have hFactor := mul_le_mul_of_nonneg_right hKi.le
    (add_nonneg hd.le (sub_nonneg.mpr hi.1.2.le))
  apply (le_div_iff₀ (sub_pos.mpr hmi.2)).1
  rw [hi.2]
  exact hInner.trans hFactor

private theorem subcritical_radial_recovery {ι : Type*} {l : Filter ι}
    {rho : ℝ} (hr : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    {cap m : ι → ℝ} (hc : Tendsto cap l (𝓝 rho)) (hm : Tendsto m l (𝓝 1))
    (hCap : ∀ᶠ i in l, cap i ∈ Ioo 0 rho) (hMean : ∀ᶠ i in l, m i ∈ Ioo 0 1)
    (hScale : Tendsto (fun i => (1-m i)/(rho/cap i-1)) l (𝓝 0)) :
    Tendsto (fun i => (diagonalCurvature (cap i) (m i)-diagonalCurvature (cap i) 1)/
      ((rho/cap i-1)*(1-m i))) l
      (𝓝 (rho*(76-106*rho+72*rho^2)/(2*(1-rho)^2))) := by
  obtain ⟨x,hxT,hx⟩ := radial_secant_witness hr hRoot hm hCap hMean
  have hPair : Tendsto (fun i => (cap i,x i)) l (𝓝 (rho,1)) := hc.prodMk_nhds hxT
  have hSlope := (radial_slope_factor_limit hr).comp hPair
  have hOffset : Tendsto (fun i => (1-x i)/(rho/cap i-1)) l (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hScale ?_ ?_
    · filter_upwards [hx,hCap] with i hi hci
      exact div_nonneg (sub_nonneg.mpr hi.1.2.le) (sub_nonneg.mpr ((one_le_div hci.1).2 hci.2.le))
    · filter_upwards [hx,hCap] with i hi hci
      exact div_le_div_of_nonneg_right (sub_le_sub_left hi.1.1.le 1)
        (sub_nonneg.mpr ((one_le_div hci.1).2 hci.2.le))
  have hUnit : Tendsto (fun i => 1+(1-x i)/(rho/cap i-1)) l (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hOffset
  have hProduct := hSlope.mul hUnit
  rw [mul_one] at hProduct
  refine hProduct.congr' ?_
  filter_upwards [hx,hCap] with i hi hci
  have hδ : rho/cap i-1 ≠ 0 := (sub_pos.mpr ((one_lt_div hci.1).2 hci.2)).ne'
  rw [mul_comm (rho/cap i-1), ← div_div, hi.2]
  change radialSlopeFactor rho (cap i) (x i)*(1+(1-x i)/(rho/cap i-1)) =
    radialSlopeFactor rho (cap i) (x i)*(rho/cap i-1+(1-x i))/(rho/cap i-1)
  rw [mul_div_assoc, add_div, div_self hδ]

noncomputable def quarterRoot (x : ℝ) : ℝ := x ^ ((4 : ℝ)⁻¹)

theorem quarter_root_pow_four {x : ℝ} (hx : 0 ≤ x) : quarterRoot x ^ 4 = x := by
  exact Real.rpow_inv_natCast_pow hx (by decide : (4 : ℕ) ≠ 0)

theorem subcritical_scale_exact {eps delta : ℝ} (he : 0 < eps) (hd : 0 < delta) :
    let ell := quarterRoot (eps/delta)
    eps = delta*ell^4 ∧ ell/delta = quarterRoot (eps/delta^5) ∧
      delta*ell = delta^(3/4 : ℝ)*eps^(1/4 : ℝ) := by
  intro ell
  have hPow : ell^4 = eps/delta := quarter_root_pow_four (div_nonneg he.le hd.le)
  refine ⟨?_,?_,?_⟩
  · rw [hPow, ← mul_div_assoc, mul_comm delta, mul_div_cancel_right₀ _ hd.ne']
  · have hPow' : (ell/delta)^4 = eps/delta^5 := by
      rw [div_pow,hPow,div_div,← pow_succ']
    have hPos : 0 ≤ ell/delta := div_nonneg (Real.rpow_nonneg (div_nonneg he.le hd.le) _) hd.le
    rw [← hPow']
    exact (Real.pow_rpow_inv_natCast hPos (by decide : (4 : ℕ) ≠ 0)).symm
  · have hDelta : delta/delta^((4 : ℝ)⁻¹) = delta^(3/4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one delta]
      rw [← Real.rpow_sub hd]
      norm_num
    have hRewrite : delta*(eps^((4 : ℝ)⁻¹)/delta^((4 : ℝ)⁻¹)) =
        (delta/delta^((4 : ℝ)⁻¹))*eps^((4 : ℝ)⁻¹) := by ring
    simp only [ell,quarterRoot,Real.div_rpow he.le hd.le,hRewrite,hDelta,one_div]

theorem subcritical_scale_limits {ι : Type*} {l : Filter ι} {eps delta : ι → ℝ}
    (hPos : ∀ᶠ i in l, 0 < eps i ∧ 0 < delta i)
    (hDelta : Tendsto delta l (𝓝 0))
    (hSmall : Tendsto (fun i => eps i/(delta i)^5) l (𝓝 0)) :
    let ell (i : ι) := quarterRoot (eps i/delta i)
    Tendsto (fun i => ell i/delta i) l (𝓝 0) ∧ Tendsto ell l (𝓝 0) ∧
      Tendsto (fun i => delta i*ell i) l (𝓝 0) := by
  intro ell
  have hCont : ContinuousAt quarterRoot 0 :=
    Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))
  have hRatio : Tendsto (fun i => ell i/delta i) l (𝓝 0) := by
    have hTarget : quarterRoot 0 = 0 := by norm_num [quarterRoot]
    rw [← hTarget]
    refine (hCont.tendsto.comp hSmall).congr' ?_
    filter_upwards [hPos] with i hi
    exact (subcritical_scale_exact hi.1 hi.2).2.1.symm
  have hEll : Tendsto ell l (𝓝 0) := by
    have hP := hRatio.mul hDelta
    rw [mul_zero] at hP
    refine hP.congr' ?_
    filter_upwards [hPos] with i hi
    exact div_mul_cancel₀ _ hi.2.ne'
  exact ⟨hRatio,hEll,by simpa using hDelta.mul hEll⟩

open private exists_mem_lt_csInf_add from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Profile

private theorem scaled_infimum_of_local_estimates {ι X : Type*} {l : Filter ι} {S : Set X}
    (hS : S.Nonempty) (F : ι → X → ℝ) (q L : ℝ) {scale : ι → ℝ}
    (hPos : ∀ᶠ i in l, 0 < scale i) (hScale : Tendsto scale l (𝓝 0))
    (hBdd : ∀ᶠ i in l, BddBelow (F i '' S))
    (hInf : Tendsto (fun i => sInf (F i '' S)) l (𝓝 q))
    (hUpper : ∀ a > L, ∀ᶠ i in l, ∃ x ∈ S, (F i x-q)/scale i < a)
    (hLower : ∀ path : ι → X,
      (∀ᶠ i in l, path i ∈ S) → Tendsto (fun i => F i (path i)) l (𝓝 q) →
      ∀ a < L, ∀ᶠ i in l, a < (F i (path i)-q)/scale i) :
    Tendsto (fun i => (sInf (F i '' S)-q)/scale i) l (𝓝 L) := by
  classical
  obtain ⟨x0,hx0⟩ := hS
  let p (i : ι) := if h : 0 < scale i ∧ BddBelow (F i '' S) then
    Classical.choose (exists_mem_lt_csInf_add ⟨x0,hx0⟩ h.2 (pow_pos h.1 2))
    else x0
  have hp : ∀ᶠ i in l, p i ∈ S ∧ F i (p i) < sInf (F i '' S)+(scale i)^2 := by
    filter_upwards [hPos,hBdd] with i hsi hbi
    simp only [p,dite_eq_left (And.intro hsi hbi)]
    exact Classical.choose_spec (exists_mem_lt_csInf_add ⟨x0,hx0⟩ hbi (pow_pos hsi 2))
  have hUpper0 : Tendsto (fun i => sInf (F i '' S)+(scale i)^2) l (𝓝 q) := by
    simpa using hInf.add (hScale.pow 2)
  have hPath : Tendsto (fun i => F i (p i)) l (𝓝 q) := by
    refine hInf.squeeze' hUpper0 ?_ (hp.mono fun _ h => h.2.le)
    filter_upwards [hBdd,hp] with i hb h
    exact csInf_le hb ⟨p i,h.1,rfl⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,hab,hbL⟩ := exists_between ha
    have hLower' := hLower p (hp.mono fun _ h => h.1) hPath b hbL
    filter_upwards [hLower',hp,hPos,hScale.eventually (Iio_mem_nhds (sub_pos.mpr hab))]
      with i hb h hsi hg
    have hh := mul_lt_mul_of_pos_right hg hsi
    have hb' := (lt_div_iff₀ hsi).1 hb
    exact (lt_div_iff₀ hsi).2 (by nlinarith only [hb',h.2,hh])
  · intro a ha
    filter_upwards [hUpper a ha,hBdd,hPos] with i h hb hsi
    obtain ⟨x,hx,hVal⟩ := h
    exact (div_le_div_of_nonneg_right (sub_le_sub_right (csInf_le hb ⟨x,hx,rfl⟩) _) hsi.le).trans_lt hVal

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapWeakGap WeightedCappedLimit _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

open private feasible_nonempty from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Localization

open private linear_profile_minimum from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Profile

noncomputable def limitSlope (rho : ℝ) :=
  rho*(76-106*rho+72*rho^2)/(2*(1-rho)^2)

theorem limitSlope_pos {rho : ℝ} (hr : rho ∈ Ioo 0 1) : 0 < limitSlope rho := by
  have hn : 0 < 76-106*rho+72*rho^2 := by nlinarith only [sq_nonneg (rho-53/72)]
  have hd := sub_pos.mpr hr.2
  exact div_pos (mul_pos hr.1 hn) (by positivity)

set_option maxHeartbeats 1200000 in
/-- The rescaled Hessian lower bound retains the mean deficit and the inverse-cube gap term. -/
theorem subcritical_joint_pointwise {ι : Type*} {l : Filter ι} {rho η : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hη : η ∈ Ioo 0 1)
    {cap share eps : ι → ℝ} (hc : Tendsto cap l (𝓝 rho))
    (hSub : ∀ᶠ i in l, cap i < rho) (hShare : ∀ᶠ i in l, share i ∈ Icc 0 1)
    (hEps : ∀ᶠ i in l, 0 < eps i) {p : ι → (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : ∀ᶠ i in l, p i ∈ cappedUnitDirections)
    (hLoc : Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 (((1 : ℝ),1),0))) :
    let delta (i : ι) := rho/cap i-1
    let ell (i : ι) := quarterRoot (eps i/delta i)
    ∀ᶠ i in l,
      (1-η)*(limitSlope rho*((1-capMean (p i))/ell i)
        +leadingGap rho 1/(capGap (p i)/ell i)^3) ≤
      (lineHessian (normalizeCost 1 (eps i*share i) (eps i*(1-share i)) (cap i)) (p i).1 (p i).2 -
        diagonalCurvature (cap i) 1)/(delta i*ell i) := by
  have hr : rho ∈ Ioo 0 1 := by
    obtain ⟨r, hBracket, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
    rw [hUnique rho hRoot]
    exact ⟨(by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
      hBracket.2.trans (by norm_num)⟩
  have hCap : ∀ᶠ i in l, cap i ∈ Ioo 0 rho := by
    filter_upwards [hc.eventually (Ioi_mem_nhds hr.1), hSub] with i hPos hLess
    exact ⟨hPos, hLess⟩
  let A := limitSlope rho
  let b := leadingGap rho 1
  let delta (i : ι) := rho/cap i-1
  let ell (i : ι) := quarterRoot (eps i/delta i)
  let g (i : ι) := capGap (p i)
  let m (i : ι) := capMean (p i)
  let H (i : ι) := lineHessian (normalizeCost 1 0 0 (cap i)) (p i).1 (p i).2
  let penalty (i : ι) :=
    share i*lineHessian (normalizeCost 0 1 0 (cap i)) (p i).1 (p i).2 +
    (1-share i)*lineHessian (normalizeCost 0 0 1 (cap i)) (p i).1 (p i).2
  have hA : 0 < A := limitSlope_pos hr
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hChart := chart_limit hc hLoc.fst_nhds
  have hm : Tendsto m l (𝓝 1) := hChart.snd_nhds.fst_nhds
  have hMean : ∀ᶠ i in l, m i ∈ Ioo 0 1 := by
    filter_upwards [hp] with i hi
    have hu := hi.1.1
    have huv := hi.1.2.1
    have hv := hi.1.2.2
    exact ⟨by dsimp [m,capMean]; linarith only [hu,huv],by dsimp [m,capMean]; linarith only [huv,hv]⟩
  have hK : 0 ≤ (1-η)*A := mul_nonneg (sub_nonneg.mpr hη.2.le) hA.le
  have hKA : (1-η)*A < A := by nlinarith only [mul_pos hη.1 hA]
  have hRadial := subcritical_radial_lower hr hRoot hc hm hCap hMean hK hKA
  have hSchur := hChart.eventually (moving_anchor_schur (K := 0) hr hRoot
    (by simpa [anchorScaleCoefficient] using anchorScaleCoefficient_pos zero_lt_one (by simpa using hr.2)))
  have hPenalty : Tendsto (fun i => (g i)^3*penalty i) l (𝓝 b) :=
    moving_cap_regularized_gap_mixtures hr hc hp hLoc share hShare
  have hηb : (1-η)*b < b := by nlinarith only [mul_pos hη.1 hb]
  filter_upwards [hCap,hp,hEps,hRadial,hSchur,hPenalty.eventually (Ioi_mem_nhds hηb)] with i hci hpi hei hRi hSi hPi
  have hδ : 0 < delta i := sub_pos.mpr ((one_lt_div hci.1).2 hci.2)
  have he : 0 < ell i := Real.rpow_pos_of_pos (div_pos hei hδ) _
  have huv := hpi.1.2.1
  have hg : 0 < g i := by dsimp [g,capGap,halfGap]; linarith only [huv]
  have hAineq := hSi (p i).2 hpi.2
  rw [show (m i-g i,m i+g i) = (p i).1 from chart_of_two_depths _] at hAineq
  have hAe : diagonalCurvature (cap i) (m i) ≤ H i := by simpa [H] using hAineq
  have hR : (1-η)*A*delta i*(1-m i) ≤ H i-diagonalCurvature (cap i) 1 := by
    linarith only [hRi,hAe]
  change (1-η)*b < (g i)^3*penalty i at hPi
  have hP := (div_le_iff₀ (pow_pos hg 3)).2 (by simpa only [mul_comm] using hPi.le :
    (1-η)*b ≤ penalty i*(g i)^3)
  have hPS := mul_le_mul_of_nonneg_left hP hei.le
  have hF := hessian_add_weights (α := 1) (β := eps i*share i) (γ := eps i*(1-share i))
    (show cap i ∈ Ioc 0 1 from ⟨hci.1,(hci.2.trans hr.2).le⟩) hpi
  have hSplit : lineHessian (normalizeCost 1 (eps i*share i) (eps i*(1-share i)) (cap i)) (p i).1 (p i).2 =
      H i+eps i*penalty i := by
    rw [hF]
    dsimp only [H,penalty]
    ring
  rw [hSplit]
  have hRescale : (1-η)*(A*((1-m i)/ell i)+b/(g i/ell i)^3)*(delta i*ell i) =
      (1-η)*A*delta i*(1-m i)+eps i*(((1-η)*b)/(g i)^3) := by
    rw [div_pow,(subcritical_scale_exact hei hδ).1]
    field_simp [hg.ne',he.ne']
    ring
  apply (le_div_iff₀ (mul_pos hδ he)).2
  rw [hRescale]
  linarith only [hR,hPS]

set_option maxHeartbeats 1200000 in
-- The lower bound rescales the singular and radial terms on the same path.
private theorem subcritical_joint_lower {ι : Type*} {l : Filter ι} {rho k a : ℝ}
    (hr : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (hk : 0 < k) (hBalance : 3*leadingGap rho 1 = limitSlope rho*k^4)
    {cap share eps : ι → ℝ} (hc : Tendsto cap l (𝓝 rho))
    (hCap : ∀ᶠ i in l, cap i ∈ Ioo 0 rho) (hShare : ∀ᶠ i in l, share i ∈ Icc 0 1)
    (hEps : ∀ᶠ i in l, 0 < eps i) {p : ι → (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : ∀ᶠ i in l, p i ∈ cappedUnitDirections)
    (hLoc : Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 (((1 : ℝ),1),0)))
    (ha : a < (4/3)*limitSlope rho*k) :
    ∀ᶠ i in l, a <
      (lineHessian (normalizeCost 1 (eps i*share i) (eps i*(1-share i)) (cap i)) (p i).1 (p i).2 -
        diagonalCurvature (cap i) 1)/((rho/cap i-1)*quarterRoot (eps i/(rho/cap i-1))) := by
  let A := limitSlope rho
  let L := (4/3)*A*k
  let η : ℝ := min (1/2) ((L-a)/(2*L))
  let delta (i : ι) := rho/cap i-1
  let ell (i : ι) := quarterRoot (eps i/delta i)
  let g (i : ι) := capGap (p i)
  let m (i : ι) := capMean (p i)
  have hA : 0 < A := limitSlope_pos hr
  have hL : 0 < L := by dsimp [L]; positivity
  have hη : η ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨lt_min (by norm_num) (div_pos (sub_pos.mpr ha) (by positivity)),
      (min_le_left _ _).trans_lt (by norm_num)⟩
  have hEta : a < (1-η)*L := by
    have hBound := (le_div_iff₀ (show 0 < 2*L by positivity)).1
      (min_le_right (1/2) ((L-a)/(2*L)))
    change η*(2*L) ≤ L-a at hBound
    change a < L at ha
    nlinarith only [ha,hBound]
  filter_upwards [subcritical_joint_pointwise hRoot hη hc (hCap.mono fun _ hi => hi.2)
      hShare hEps hp hLoc,
    hCap,hEps,hp] with i hC hci hei hpi
  have hδ : 0 < delta i := sub_pos.mpr ((one_lt_div hci.1).2 hci.2)
  have he : 0 < ell i := Real.rpow_pos_of_pos (div_pos hei hδ) _
  have huv := hpi.1.2.1
  have hv := hpi.1.2.2
  have hg : 0 < g i := by dsimp [g,capGap,halfGap]; linarith only [huv]
  have hmg : g i ≤ 1-m i := by dsimp [g,m,capGap,capMean,halfGap]; linarith only [hv]
  refine hEta.trans_le ((mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hη.2.le)).trans hC)
  exact (linear_profile_minimum hA hk hBalance (g i/ell i) (div_pos hg he)).1.trans
    (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmg he.le) hA.le) le_rfl)

open private weakGapTrial weakGapTrial_geometry weakGapTrial_loc from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
open private antiDirection anchor_trial_exact gapCoefficient from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor

set_option maxHeartbeats 1500000 in
-- The trial comparison expands three rational Hessian contributions.
private theorem subcritical_joint_trial {ι : Type*} {l : Filter ι} {rho k : ℝ}
    (hr : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (hk : 0 < k) (hBalance : 3*leadingGap rho 1 = limitSlope rho*k^4)
    {cap share eps : ι → ℝ} (hc : Tendsto cap l (𝓝 rho))
    (hCap : ∀ᶠ i in l, cap i ∈ Ioo 0 rho) (hShare : ∀ᶠ i in l, share i ∈ Icc 0 1)
    (hEps : ∀ᶠ i in l, 0 < eps i)
    (hSmall : Tendsto (fun i => eps i/(rho/cap i-1)^5) l (𝓝 0)) :
    let delta (i : ι) := rho/cap i-1
    let ell (i : ι) := quarterRoot (eps i/delta i)
    let p (i : ι) := weakGapTrial 1 k k (ell i)
    (∀ᶠ i in l, p i ∈ cappedUnitDirections) ∧
    Tendsto (fun i =>
      (lineHessian (normalizeCost 1 (eps i*share i) (eps i*(1-share i)) (cap i)) (p i).1 (p i).2 -
        diagonalCurvature (cap i) 1)/(delta i*ell i))
      l (𝓝 ((4/3)*limitSlope rho*k)) := by
  intro delta ell p
  have hDelta : Tendsto delta l (𝓝 0) := by
    simpa [delta,hr.1.ne'] using ((tendsto_const_nhds (x := rho)).div hc hr.1.ne').sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hPos : ∀ᶠ i in l, 0 < eps i ∧ 0 < delta i := by
    filter_upwards [hEps,hCap] with i he hci
    exact ⟨he,sub_pos.mpr ((one_lt_div hci.1).2 hci.2)⟩
  obtain ⟨hRatio,hEll,_⟩ := subcritical_scale_limits hPos hDelta hSmall
  have hEllPos : ∀ᶠ i in l, 0 < ell i :=
    hPos.mono fun _ h => Real.rpow_pos_of_pos (div_pos h.1 h.2) _
  have he : Tendsto ell l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hEll,hEllPos⟩
  have hp : ∀ᶠ i in l, p i ∈ cappedUnitDirections :=
    (he.eventually (weakGapTrial_geometry ⟨zero_lt_one,le_rfl⟩ hk (Or.inr le_rfl))).mono
      fun _ h => h.1
  refine ⟨hp,?_⟩
  have hLoc : Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 (((1 : ℝ),1),0)) :=
    (weakGapTrial_loc (m := 1) (drift := k) (k := k)).comp he
  let m (i : ι) := capMean (p i)
  let g (i : ι) := capGap (p i)
  let B (i : ι) := (g i)^3 *
    (share i*lineHessian (normalizeCost 0 1 0 (cap i)) (p i).1 (p i).2 +
    (1-share i)*lineHessian (normalizeCost 0 0 1 (cap i)) (p i).1 (p i).2)
  have hM (i : ι) : m i = 1-ell i*k := by dsimp [m,capMean,p,weakGapTrial]; ring
  have hG (i : ι) : g i = ell i*k := by dsimp [g,capGap,halfGap,p,weakGapTrial]; ring
  have hChart := chart_limit hc hLoc.fst_nhds
  have hm : Tendsto m l (𝓝 1) := hChart.snd_nhds.fst_nhds
  have hMean : ∀ᶠ i in l, m i ∈ Ioo 0 1 := by
    filter_upwards [hm.eventually (Ioi_mem_nhds zero_lt_one),hEllPos] with i hmi hei
    refine ⟨hmi,?_⟩
    rw [hM]
    linarith only [mul_pos hei hk]
  have hMR : Tendsto (fun i => (1-m i)/delta i) l (𝓝 0) := by
    refine (show Tendsto (fun i => k*(ell i/delta i)) l (𝓝 0) from by
      simpa using hRatio.const_mul k).congr fun i => ?_
    rw [hM, ← mul_div_assoc]
    congr 1
    ring
  have hR : Tendsto (fun i => (diagonalCurvature (cap i) (m i) - diagonalCurvature (cap i) 1) /
      (delta i*(1-m i))) l (𝓝 (limitSlope rho)) :=
    subcritical_radial_recovery hr hRoot hc hm hCap hMean hMR
  have hB : Tendsto B l (𝓝 (leadingGap rho 1)) :=
    moving_cap_regularized_gap_mixtures hr hc hp hLoc share hShare
  have hAcont : ContinuousAt (fun q : ℝ × ℝ × ℝ => gapCoefficient q.1 q.2.1 q.2.2)
      (rho,1,0) := by
    have hX : 1-rho ≠ 0 := (sub_pos.mpr hr.2).ne'
    unfold gapCoefficient
    fun_prop (disch := first | positivity | simp [hX])
  have hChart' : Tendsto (fun i => (cap i,m i,g i)) l (𝓝 (rho,1,0)) := hChart
  have hAT : Tendsto (fun i => gapCoefficient (cap i) (m i) (g i))
      l (𝓝 (gapCoefficient rho 1 0)) := by
    simpa only [Function.comp_def] using hAcont.tendsto.comp hChart'
  have hModel := ((hR.mul_const k).add (hB.div_const (k^3))).add
    ((hAT.mul hRatio).mul_const (k^2))
  have hLimit : limitSlope rho*k+leadingGap rho 1/k^3 =
      (4/3)*limitSlope rho*k := by
    field_simp [hk.ne']
    linear_combination hBalance
  rw [mul_zero,zero_mul,add_zero,hLimit] at hModel
  refine hModel.congr' ?_
  filter_upwards [hp,hCap,hPos,hMean,hEllPos] with i hpi hci hi hmi hei
  have hg : 0 < g i := hG i ▸ mul_pos hei hk
  have hmg : |g i| < m i := by
    rw [abs_of_pos hg]
    have hu := hpi.1.1
    dsimp only [g,m,capGap,capMean,halfGap]
    linarith only [hu]
  have hx := (mul_le_of_le_one_right hci.1.le hmi.2.le).trans_lt (hci.2.trans hr.2)
  have hA := anchor_trial_exact hmi.1 hx hmg
  rw [show (m i-g i,m i+g i) = (p i).1 from chart_of_two_depths _] at hA
  have hd : (p i).2 = antiDirection := rfl
  rw [←hd] at hA
  have hSplit := hessian_add_weights (α := 1) (β := eps i*share i) (γ := eps i*(1-share i))
    (show cap i ∈ Ioc 0 1 from ⟨hci.1,(hci.2.trans hr.2).le⟩) hpi
  change ((diagonalCurvature (cap i) (m i)-diagonalCurvature (cap i) 1)/(delta i*(1-m i)))*k+
    B i/k^3+gapCoefficient (cap i) (m i) (g i)*(ell i/delta i)*k^2 = _
  rw [hSplit,hA]
  set q := gapCoefficient (cap i) (m i) (g i) with hq
  simp only [B,hM,hG]
  have heps := (subcritical_scale_exact hi.1 hi.2).1
  change eps i = delta i*(ell i)^4 at heps
  rw [heps,show 1-(1-ell i*k) = ell i*k by ring]
  field_simp [hi.2.ne',hei.ne',hk.ne']
  ring

open private sInf_sub_const from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

set_option maxHeartbeats 1700000 in
-- The scaled infimum argument composes the localization and the matching trial.
theorem subcritical_joint_weak_gap_asymptotic :
    let readCurvature := fun weights : ℝ × ℝ × ℝ =>
      sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        lineHessian (normalizeCost 1 weights.1 weights.2.1 weights.2.2) p.1 p.2)
        '' cappedUnitDirections)
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
      (∀ᶠ e in 𝓝[>] 0, cap e < rho) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ e in 𝓝[>] 0, share e ∈ Icc 0 1) →
    let delta (e : ℝ) := rho/cap e-1
    Tendsto (fun e => e/(delta e)^5) (𝓝[>] 0) (𝓝 0) →
    let A := rho*(76-106*rho+72*rho^2)/(2*(1-rho)^2)
    let k := (3*leadingGap rho 1/A) ^ ((4 : ℝ)⁻¹)
    Tendsto (fun e => (readCurvature (e*share e,e*(1-share e),cap e) -
      diagonalCurvature (cap e) 1)/((delta e)^(3/4 : ℝ)*e^(1/4 : ℝ)))
      (𝓝[>] 0) (𝓝 ((4/3)*A*k)) := by
  intro readCurvature rho hRoot cap hc hSub share hShare delta hSmall A k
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
  let G (e : ℝ) (p : X) :=
    lineHessian (normalizeCost 1 (e*share e) (e*(1-share e)) (cap e)) p.1 p.2
  let F (e : ℝ) (p : X) := G e p-diagonalCurvature (cap e) 1
  let b := leadingGap rho 1
  let L := (4/3)*A*k
  let ell (e : ℝ) := quarterRoot (e/delta e)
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
  have hBelow : ∀ᶠ e in 𝓝[>] 0, 0 ∈ lowerBounds (F e '' cappedUnitDirections) := by
    filter_upwards [hBounds] with e he
    rintro _ ⟨p,hp,rfl⟩
    exact sub_nonneg.mpr ((he p hp).1.trans (he p hp).2)
  have hBdd : ∀ᶠ e in 𝓝[>] 0, BddBelow (F e '' cappedUnitDirections) :=
    hBelow.mono fun _ he => ⟨0,he⟩
  have hA : 0 < A := limitSlope_pos hr
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hRatioPos : 0 < 3*b/A := by positivity
  have hk : 0 < k := Real.rpow_pos_of_pos hRatioPos _
  have hBalance : 3*b = A*k^4 := by
    rw [show k^4 = 3*b/A from quarter_root_pow_four hRatioPos.le, ← mul_div_assoc,
      mul_comm A, mul_div_cancel_right₀ _ hA.ne']
  let trial (e : ℝ) := weakGapTrial 1 k k (ell e)
  have ht : (∀ᶠ e in 𝓝[>] 0, trial e ∈ cappedUnitDirections) ∧
      Tendsto (fun e => F e (trial e)/R e) (𝓝[>] 0) (𝓝 L) :=
    subcritical_joint_trial hr hRoot hk hBalance hc hCap hShare hT hSmall
  have hInf : Tendsto (fun e => sInf (F e '' cappedUnitDirections)) (𝓝[>] 0) (𝓝 0) := by
    have hSmallF : Tendsto (fun e => F e (trial e)) (𝓝[>] 0) (𝓝 0) := by
      have hMul := ht.2.mul hR
      rw [mul_zero] at hMul
      refine hMul.congr' ?_
      filter_upwards [hRPos] with e he
      exact div_mul_cancel₀ _ he.ne'
    refine tendsto_const_nhds.squeeze' hSmallF (hBelow.mono
      (fun e he => le_csInf (feasible_nonempty.image (F e)) he)) ?_
    filter_upwards [ht.1,hBdd] with e he hb
    exact csInf_le hb ⟨_,he,rfl⟩
  have hLimit : Tendsto (fun e => (sInf (F e '' cappedUnitDirections)-0)/R e)
      (𝓝[>] 0) (𝓝 L) := by
    apply scaled_infimum_of_local_estimates feasible_nonempty F 0 L hRPos hR hBdd hInf
    · intro a ha
      filter_upwards [ht.1,ht.2.eventually (Iio_mem_nhds ha)] with e he hv
      exact ⟨_,he,by simpa only [sub_zero] using hv⟩
    · intro path hp hPath a ha
      have hTot : Tendsto (fun e => G e (path e)) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
        have hSum := hPath.add hQ
        rw [zero_add] at hSum
        exact hSum.congr fun e => sub_add_cancel (G e (path e)) (diagonalCurvature (cap e) 1)
      have hH : Tendsto (fun e => H e (path e)) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
        refine hQ.squeeze' hTot ?_ ?_
        · filter_upwards [hp,hBounds] with e he hB
          exact (hB (path e) he).1
        · filter_upwards [hp,hBounds] with e he hB
          exact (hB (path e) he).2
      have hLoc := moving_anchor_localization hr hRoot hc hp hH
      simpa only [sub_zero] using subcritical_joint_lower hr hRoot hk hBalance hc hCap hShare hT hp hLoc ha
  refine hLimit.congr' ?_
  filter_upwards [hBounds,hPos] with e hB he
  have hBG : BddBelow (G e '' cappedUnitDirections) := by
    refine ⟨diagonalCurvature (cap e) 1,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact (hB p hp).1.trans (hB p hp).2
  have hExact : R e = (delta e)^(3/4 : ℝ)*e^(1/4 : ℝ) :=
    (subcritical_scale_exact he.1 he.2).2.2
  change (sInf (F e '' cappedUnitDirections)-0)/R e =
    (sInf (G e '' cappedUnitDirections)-diagonalCurvature (cap e) 1)/
      ((delta e)^(3/4 : ℝ)*e^(1/4 : ℝ))
  rw [sub_zero,sInf_sub_const feasible_nonempty hBG,hExact]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
