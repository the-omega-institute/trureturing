/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteOffsetLocalization
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteOffsetLocalization
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Scaled depth localization of near-minimizing actual Hessian samples at finite cap offsets. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap

/-! Localization of near-minimizers of the actual moving-cap Hessian. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization

open Set Filter Topology
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap MovingCapWeakGap

private theorem radial_projection_gap {w y r : ℝ} (hr : y ≤ r) :
    (r-max w y)^2 ≤ (r-w)^2-(max 0 (y-w))^2 := by
  rcases le_total w y with hwy | hyw
  · rw [max_eq_right hwy, max_eq_right (sub_nonneg.mpr hwy)]
    have hCross := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hwy)
    nlinarith only [hCross]
  · rw [max_eq_left hyw, max_eq_left (sub_nonpos.mpr hyw),zero_pow (by decide : (2 : ℕ) ≠ 0),
      sub_zero]

private theorem tendsto_from_quadratic_control {ι : Type*} {l : Filter ι}
    {K a : ℝ} (hK : 0 < K) {f e : ι → ℝ} (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, K*(f i-a)^2 ≤ e i) : Tendsto f l (𝓝 a) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hε2 : 0 < K*ε^2 := by positivity
  filter_upwards [h, he.eventually (Iio_mem_nhds hε2)] with i hi hUpper
  rw [Real.dist_eq]
  by_contra! hBad
  have hSq := pow_le_pow_left₀ hε.le hBad 2
  rw [sq_abs] at hSq
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hSq hK.le).trans hi)) hUpper

private theorem profile_localization {ι : Type*} {l : Filter ι}
    {A b D w z : ℝ} (hA : 0 < A) (hD : 0 < D)
    {y r : ι → ℝ} (hy : ∀ᶠ i in l, 0 < y i) (hr : ∀ᶠ i in l, y i ≤ r i)
    (hMin : ∀ v > 0, A*(v-z)^2 ≤
      (A*v^2+b/v^3+D*(max 0 (v-w))^2) -
      (A*z^2+b/z^3+D*(max 0 (z-w))^2))
    (hValue : Tendsto (fun i => A*(y i)^2+b/(y i)^3+D*(r i-w)^2)
      l (𝓝 (A*z^2+b/z^3+D*(max 0 (z-w))^2))) :
    Tendsto y l (𝓝 z) ∧ Tendsto r l (𝓝 (max w z)) := by
  let e (i : ι) :=
    A*(y i)^2+b/(y i)^3+D*(r i-w)^2 - (A*z^2+b/z^3+D*(max 0 (z-w))^2)
  have hE : Tendsto e l (𝓝 0) := by
    have hE' := hValue.sub_const (A*z^2+b/z^3+D*(max 0 (z-w))^2)
    rw [sub_self] at hE'
    exact hE'
  have hBoth : ∀ᶠ i in l,
      A*(y i-z)^2+D*(r i-max w (y i))^2 ≤ e i := by
    filter_upwards [hy,hr] with i hPositive hFeasible
    have hY := hMin (y i) hPositive
    have hR := mul_le_mul_of_nonneg_left (radial_projection_gap (w := w) hFeasible) hD.le
    unfold e
    linarith only [hY,hR]
  have hY : Tendsto y l (𝓝 z) := tendsto_from_quadratic_control hA hE <|
    hBoth.mono fun i hi => (le_add_of_nonneg_right (by positivity)).trans hi
  have hR : Tendsto (fun i => r i-max w (y i)) l (𝓝 0) :=
    tendsto_from_quadratic_control hD hE <| hBoth.mono fun i hi => by
      rw [sub_zero]
      exact (le_add_of_nonneg_left (by positivity)).trans hi
  refine ⟨hY, ?_⟩
  simpa only [zero_add, sub_add_cancel] using
    hR.add ((tendsto_const_nhds (x := w)).max hY)

private theorem profile_energy_sublevel {K B D M y r w : ℝ}
    (hK : 0 < K) (hB : 0 < B) (hD : 0 < D) (hM : 0 < M) (hy : 0 < y)
    (h : K*y^2+B/y^3+D*(r-w)^2 ≤ M) :
    min 1 (B/M) ≤ y ∧ y ≤ 1+M/K ∧ |r-w| ≤ 1+M/D := by
  have hQuad : 0 ≤ K*y^2 := by positivity
  have hPole : 0 ≤ B/y^3 := by positivity
  have hRad : 0 ≤ D*(r-w)^2 := by positivity
  have hBoundPole : B/y^3 ≤ M := by linarith only [h,hQuad,hRad]
  have hBoundQuad : K*y^2 ≤ M := by linarith only [h,hPole,hRad]
  have hBoundRad : D*(r-w)^2 ≤ M := by linarith only [h,hQuad,hPole]
  have hUnit {x : ℝ} (hx : 0 ≤ x) (hOne : 1 ≤ x) : x ≤ x^2 := by
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hOne)]
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total 1 y with hBig | hSmall
    · exact (min_le_left _ _).trans hBig
    · have hCube : y^3 ≤ y := by
        have hSquare : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ hy.le hSmall 2
        calc
          y^3 = y^2*y := by ring
          _ ≤ 1*y := mul_le_mul_of_nonneg_right hSquare hy.le
          _ = y := one_mul _
      have hBy := (div_le_iff₀ (pow_pos hy 3)).1 hBoundPole
      exact (min_le_right _ _).trans ((div_le_iff₀ hM).2
        (by simpa only [mul_comm y M] using hBy.trans (mul_le_mul_of_nonneg_left hCube hM.le)))
  · rcases le_total y 1 with hSmall | hBig
    · linarith only [hSmall, div_nonneg hM.le hK.le]
    · have hScaled : y^2 ≤ M/K := (le_div_iff₀ hK).2 (by linarith only [hBoundQuad])
      linarith only [(hUnit hy.le hBig).trans hScaled]
  · rcases le_total |r-w| 1 with hSmall | hBig
    · linarith only [hSmall, div_nonneg hM.le hD.le]
    · have hScaled : |r-w|^2 ≤ M/D := (le_div_iff₀ hD).2 (by rw [sq_abs]; linarith only [hBoundRad])
      linarith only [(hUnit (abs_nonneg _) hBig).trans hScaled]

set_option maxHeartbeats 600000 in
private theorem model_value_from_local_comparison {ι : Type*} {l : Filter ι}
    {A b D w z : ℝ} (hA : 0 < A) (hb : 0 < b) (hD : 0 < D)
    {y r B R W E : ι → ℝ} (hy : ∀ᶠ i in l, 0 < y i) (hr : ∀ᶠ i in l, y i ≤ r i)
    (hB : Tendsto B l (𝓝 b)) (hR : Tendsto R l (𝓝 D)) (hW : Tendsto W l (𝓝 w))
    (hMin : ∀ v > 0, A*(v-z)^2 ≤
      (A*v^2+b/v^3+D*(max 0 (v-w))^2) -
      (A*z^2+b/z^3+D*(max 0 (z-w))^2))
    (hE : Tendsto E l (𝓝 (A*z^2+b/z^3+D*(max 0 (z-w))^2)))
    (hLower : ∀ K < A, ∀ᶠ i in l, K*(y i)^2+B i/(y i)^3+R i*(r i-W i)^2 ≤ E i) :
    Tendsto (fun i => A*(y i)^2+b/(y i)^3+D*(r i-w)^2)
      l (𝓝 (A*z^2+b/z^3+D*(max 0 (z-w))^2)) := by
  let Q := A*z^2+b/z^3+D*(max 0 (z-w))^2
  let M := |Q|+1
  let K₀ := A/2
  let Y := 1+M/K₀
  let Z := 1+M/(D/2)
  let m := min 1 ((b/2)/M)
  have hM : 0 < M := by unfold M; positivity
  have hm : 0 < m := by unfold m; positivity
  have hY : 0 < Y := by unfold Y K₀; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  have hUpper := hE.eventually (Iio_mem_nhds (show Q < M by
    unfold M
    linarith only [le_abs_self Q]))
  have hBounds : ∀ᶠ i in l, m ≤ y i ∧ y i ≤ Y ∧ |r i-W i| ≤ Z := by
    have hB' := hB.eventually (Ioi_mem_nhds (show b/2 < b by linarith only [hb]))
    have hR' := hR.eventually (Ioi_mem_nhds (show D/2 < D by linarith only [hD]))
    filter_upwards [hy,hB',hR',hUpper,hLower K₀ (show K₀ < A by unfold K₀; linarith only [hA])]
      with i hi hBi hRi hEi he
    have hPole := div_le_div_of_nonneg_right hBi.le (pow_nonneg hi.le 3)
    have hRad := mul_le_mul_of_nonneg_right hRi.le (sq_nonneg (r i-W i))
    apply profile_energy_sublevel (show 0 < K₀ by unfold K₀; positivity)
      (show 0 < b/2 by positivity) (show 0 < D/2 by positivity) hM hi
    linarith only [hEi,he,hPole,hRad]
  have hWB : ∀ᶠ i in l, |W i-w| < 1 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 hW 1 zero_lt_one
  have hInvBound : IsBoundedUnder (· ≤ ·) l (fun i => ‖(1 : ℝ)/(y i)^3‖) := by
    refine ⟨1/m^3, ?_⟩
    change ∀ᶠ i in l, ‖(1 : ℝ)/(y i)^3‖ ≤ 1/m^3
    filter_upwards [hBounds] with i hi
    have hYi := hm.trans_le hi.1
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1/(y i)^3 by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hm 3) (pow_le_pow_left₀ hm.le hi.1 3)
  have hRadBound : IsBoundedUnder (· ≤ ·) l (fun i => ‖(r i-W i)^2‖) := by
    refine ⟨Z^2, ?_⟩
    change ∀ᶠ i in l, ‖(r i-W i)^2‖ ≤ Z^2
    filter_upwards [hBounds] with i hi
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (r i-W i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hi.2.2 2
  have hSumBound : IsBoundedUnder (· ≤ ·) l (fun i => ‖(r i-w)+(r i-W i)‖) := by
    refine ⟨2*Z+1, ?_⟩
    change ∀ᶠ i in l, ‖(r i-w)+(r i-W i)‖ ≤ 2*Z+1
    filter_upwards [hBounds,hWB] with i hi hWi
    rw [Real.norm_eq_abs, show r i-w = (r i-W i)+(W i-w) by ring]
    have h₁ := abs_add_le (r i-W i) (W i-w)
    have h₂ := abs_add_le ((r i-W i)+(W i-w)) (r i-W i)
    linarith only [hi.2.2,hWi,h₁,h₂]
  have hb0 : Tendsto (fun i => b-B i) l (𝓝 0) := by
    have p := hB.const_sub b
    rw [sub_self] at p
    exact p
  have hD0 : Tendsto (fun i => D-R i) l (𝓝 0) := by
    have p := hR.const_sub D
    rw [sub_self] at p
    exact p
  have hw0 : Tendsto (fun i => W i-w) l (𝓝 0) := by
    have p := hW.sub_const w
    rw [sub_self] at p
    exact p
  let err (i : ι) :=
    (b-B i)*(1/(y i)^3) + (D-R i)*(r i-W i)^2 +
      (D*(W i-w))*((r i-w)+(r i-W i))
  have hErr : Tendsto err l (𝓝 0) := by
    have p := (hb0.zero_mul_isBoundedUnder_le hInvBound).add
      ((hD0.zero_mul_isBoundedUnder_le hRadBound).add
        ((show Tendsto (fun i => D*(W i-w)) l (𝓝 0) from by
          simpa only [mul_zero] using hw0.const_mul D).zero_mul_isBoundedUnder_le hSumBound))
    simpa only [err, add_assoc, zero_add] using p
  apply tendsto_order.2
  constructor
  · intro q hq
    filter_upwards [hy,hr] with i hyi hri
    have hRad := mul_le_mul_of_nonneg_left (radial_projection_gap (w := w) hri) hD.le
    have hGap := hMin (y i) hyi
    have hSq : 0 ≤ A*(y i-z)^2 := by positivity
    have hSq' : 0 ≤ D*(r i-max w (y i))^2 := by positivity
    linarith only [hRad,hGap,hq,hSq,hSq']
  · intro q hq
    let δ := (q-Q)/2
    let K := A-δ/Y^2
    have hδ : 0 < δ := by unfold δ; linarith only [hq]
    have hK : K < A := sub_lt_self _ (div_pos hδ (by positivity))
    have hL : Q < q-δ := by unfold δ; linarith only [hq]
    have hPlus : Tendsto (fun i => E i+err i) l (𝓝 Q) := by
      simpa only [add_zero] using hE.add hErr
    filter_upwards [hy,hBounds,hLower K hK,hPlus.eventually (Iio_mem_nhds hL)]
      with i hyi hBoundsI hEi hPlusI
    have hY2 : (y i)^2 ≤ Y^2 := pow_le_pow_left₀ hyi.le hBoundsI.2.1 2
    have hLoss : (A-K)*(y i)^2 ≤ δ := by
      dsimp only [K]
      rw [sub_sub_cancel]
      have h := mul_le_mul_of_nonneg_left hY2 (show 0 ≤ δ/Y^2 by positivity)
      rwa [div_mul_cancel₀ _ (pow_ne_zero _ hY.ne')] at h
    have hIdentity : A*(y i)^2+b/(y i)^3+D*(r i-w)^2 =
        K*(y i)^2+B i/(y i)^3+R i*(r i-W i)^2 + err i + (A-K)*(y i)^2 := by
      unfold err
      ring
    rw [hIdentity]
    linarith only [hEi,hPlusI,hLoss]

set_option maxHeartbeats 800000 in
/-- The scaled depths of every finite-offset near-minimizer converge to the profile optimizer. -/
theorem finite_offset_near_minimizers_localize :
    let readCost (input : ℝ × ℝ × ℝ × (ℝ × ℝ)) :=
      normalizeCost 1 input.1 input.2.1 input.2.2.1 input.2.2.2
    ∀ {rho w : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap share : ℝ → ℝ},
    Tendsto (fun t : ℝ => (1-rho/cap t)/t) (𝓝[>] 0) (𝓝 w) →
    (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    ∀ {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}, (∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections) →
    let H (t : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :=
      lineHessian (fun x => readCost (t^5*share t,t^5*(1-share t),cap t,x)) p.1 p.2
    let Q (t : ℝ) := sInf (H t '' cappedUnitDirections)
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialScaleCoefficient rho 1
    Tendsto (fun t => (H t (p t)-Q t)/t^2) (𝓝[>] 0) (𝓝 0) →
    ∃ z > 0,
      AllPathWeakGap.centeredProfile A b D w z =
        sInf (AllPathWeakGap.centeredProfile A b D w '' Ioi 0) ∧
      Tendsto (fun t => capGap (p t)/t) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (fun t => (1-capMean (p t))/t) (𝓝[>] 0) (𝓝 (max w z)) := by
  intro readCost rho w hRoot cap share hw hs p hp H Q A b D hNear
  have hr : rho ∈ Ioo 0 1 := by
    obtain ⟨r, hBracket, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
    rw [hUnique rho hRoot]
    exact ⟨(by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
      hBracket.2.trans (by norm_num)⟩
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hOffset : Tendsto (fun t => 1-rho/cap t) (𝓝[>] 0) (𝓝 0) := by
    have h := hT.mul hw
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hPos] with t ht
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ ht.ne']
  have hRatio : Tendsto (fun t => rho/cap t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hOffset
  have hc : Tendsto cap (𝓝[>] 0) (𝓝 rho) := by
    have h := (tendsto_const_nhds (x := rho)).div hRatio one_ne_zero
    rw [div_one] at h
    exact h.congr (fun t => div_div_cancel₀ hr.1.ne')
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hD : 0 < D := by
    have hn : 0 < 76-106*rho+72*rho^2 := by nlinarith only [sq_nonneg (rho-53/72)]
    have hd := sub_pos.mpr hr.2
    simpa [D,radialScaleCoefficient] using
      (div_pos (mul_pos hr.1 hn) (mul_pos (by norm_num) (pow_pos hd 2)))
  obtain ⟨zCurve,hOpt,-,-⟩ := ProfileHalfGap.centered_profile_optimizer hA hb hD
  let z := zCurve w
  let F := AllPathWeakGap.centeredProfile A b D w
  let v := F z
  let C0 := D*(max 0 (-w))^2
  let H0 (t : ℝ) := lineHessian (normalizeCost 1 0 0 (cap t)) (p t).1 (p t).2
  let E (t : ℝ) := (H t (p t)-capBaseline rho (cap t))/t^2
  have hz : 0 < z := (hOpt w).1.1
  have hMin : v = sInf (F '' Ioi 0) := (hOpt w).2.2.1
  have hGap (y : ℝ) (hy : 0 < y) : A*(y-z)^2 ≤ F y - F z :=
    (hOpt w).2.2.2.1 y hy
  have hScaledQ : Tendsto (fun t => (Q t-capBaseline rho (cap t))/t^2) (𝓝[>] 0) (𝓝 v) := by
    rw [hMin]
    simpa only [H, Q, F, A, b, D, capBaseline, AllPathWeakGap.centeredProfile,
      anchorScaleCoefficient, radialScaleCoefficient, mul_one, one_pow] using
      moving_cap_weak_gap_asymptotic hRoot hw hs
  have hScaled : Tendsto E (𝓝[>] 0) (𝓝 v) := by
    have h0 := hNear.add hScaledQ
    rw [zero_add] at h0
    apply h0.congr
    intro t
    simp only [E]
    ring
  have hUnscaled : Tendsto (fun t => H t (p t)-capBaseline rho (cap t)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := hScaled.mul (hT.pow 2)
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hPos] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero 2 ht.ne')
  have hBase := cap_baseline_limit hr hc
  have hH : Tendsto (fun t => H t (p t)) (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) := by
    simpa only [zero_add, sub_add_cancel] using hUnscaled.add hBase
  have hBound : ∀ᶠ t in 𝓝[>] 0, capBaseline rho (cap t) ≤ H0 t ∧ H0 t ≤ H t (p t) := by
    filter_upwards [hPos,hc.eventually (Ioo_mem_nhds hr.1 hr.2),hp,hs] with t ht hct hpt hst
    have hct' : cap t ∈ Ioc 0 1 := ⟨hct.1,hct.2.le⟩
    refine ⟨(pure_anchor_glb_image hct hRoot).1 ⟨_,hpt,rfl⟩,?_⟩
    change H0 t ≤ lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) (p t).1 (p t).2
    rw [hessian_add_weights hct' hpt]
    have hI := fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hct' hpt
    have hO := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hct' hpt
    exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg ht.le _) hst.1) hI)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg ht.le _)
        (sub_nonneg.mpr hst.2)) hO))
  have hH0 : Tendsto H0 (𝓝[>] 0) (𝓝 (diagonalCurvature rho 1)) :=
    hBase.squeeze' hH (hBound.mono fun _ h => h.1) (hBound.mono fun _ h => h.2)
  have hLoc := moving_anchor_localization hr hRoot hc hp hH0
  obtain ⟨B,R,C,hB,hR,hC,hFeas,hCompare⟩ :=
    moving_cap_pointwise_lower hr hRoot hc hw hp hLoc hs
  have hModelGap (y : ℝ) (hy : 0 < y) : A*(y-z)^2 ≤
      (A*y^2+b/y^3+D*(max 0 (y-w))^2) - (A*z^2+b/z^3+D*(max 0 (z-w))^2) := by
    have h := hGap y hy
    dsimp [F, AllPathWeakGap.centeredProfile] at h
    linarith only [h]
  have hTarget : Tendsto (fun t => E t+C t) (𝓝[>] 0)
      (𝓝 (A*z^2+b/z^3+D*(max 0 (z-w))^2)) := by
    have h0 := hScaled.add hC
    change Tendsto (fun t => E t+C t) (𝓝[>] 0) (𝓝 (v+C0)) at h0
    have heq : v+C0 = A*z^2+b/z^3+D*(max 0 (z-w))^2 := by
      unfold v F C0 AllPathWeakGap.centeredProfile
      ring
    rw [heq] at h0
    exact h0
  have hCompare' (K : ℝ) (hK : K < A) : ∀ᶠ t in 𝓝[>] 0,
      K*(capGap (p t)/t)^2+B t/(capGap (p t)/t)^3+
      R t*((1-capMean (p t))/t-(1-rho/cap t)/t)^2 ≤ E t+C t := by
    filter_upwards [hCompare K hK] with t ht
    exact (sub_le_iff_le_add).1 ht
  have hY := hFeas.mono fun _ ht => ht.1
  have hYR := hFeas.mono fun _ ht => ht.2
  have hValue := model_value_from_local_comparison hA hb hD hY hYR hB hR hw hModelGap hTarget hCompare'
  exact ⟨z,hz,hMin,profile_localization hA hD hY hYR hModelGap hValue⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization
