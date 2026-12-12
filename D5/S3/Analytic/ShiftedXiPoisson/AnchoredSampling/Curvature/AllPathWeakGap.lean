/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathWeakGap
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathWeakGap
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Relative weak-gap curvature for arbitrary caps tending to the radial threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences

/-! The centered scalar profile gives a relative asymptotic along any cap path to the threshold. -/

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap

open Set Filter Topology
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit
open private linear_profile_minimum quadratic_profile_minimum from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Profile
open private crossoverProfile crossoverProfile_bddBelow crossover_lower from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Profile
open private sInf_sub_const from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
open private anchorScaleCoefficient anchorScaleCoefficient_pos leadingGap_pos from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
open SaturatedMovingCapWeakGap (fifth_root_balance)
open private offset_cap_eventually_supercritical from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap

noncomputable def centeredProfile (A b D w y : ℝ) :=
  A * y^2 + b / y^3 + D * ((max 0 (y-w))^2 - (max 0 (-w))^2)

private theorem centered_radial_nonnegative {D w y : ℝ} (hD : 0 ≤ D) (hy : 0 ≤ y) :
    0 ≤ D * ((max 0 (y-w))^2 - (max 0 (-w))^2) := by
  apply mul_nonneg hD
  apply sub_nonneg.mpr
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max (le_refl _)
    (by linarith only [hy])) _

private theorem negative_offset_scalar_bounds {A D b k s : ℝ} (hA : 0 < A)
    (hD : 0 < D) (hk : 0 < k) (hs : 0 < s)
    (hBalance : 3 * b = (2 * D) * k^4) :
    let L := (8/3) * D * k
    let P := sInf (centeredProfile A b D (-s^4) '' Ioi 0)
    s^3 * L ≤ P ∧ P ≤ s^3 * L + (A + D) * k^2 / s^2 := by
  intro L P
  have hForm (y : ℝ) (hy : 0 < y) : centeredProfile A b D (-s^4) y =
      (A+D)*y^2 + s^3*((2*D)*(s*y) + b/(s*y)^3) := by
    have hY : 0 ≤ y - -s^4 := by rw [sub_neg_eq_add]; positivity
    have hs4 : 0 ≤ -(-s^4) := by rw [neg_neg]; positivity
    unfold centeredProfile
    rw [max_eq_right hY, max_eq_right hs4]
    field_simp [hs.ne',hy.ne']
    ring
  have hN : (centeredProfile A b D (-s^4) '' Ioi 0).Nonempty := by
    exact (show (Ioi (0 : ℝ)).Nonempty from ⟨1,Set.mem_Ioi.mpr zero_lt_one⟩).image _
  have hLow (y : ℝ) (hy : 0 < y) : s^3 * L ≤ centeredProfile A b D (-s^4) y := by
    have hMin := (linear_profile_minimum (show 0 < 2*D by positivity) hk hBalance
      (s*y) (mul_pos hs hy)).1
    have hStep := mul_le_mul_of_nonneg_left hMin (pow_nonneg hs.le 3)
    rw [hForm y hy]
    have ha : 0 ≤ (A+D)*y^2 := by positivity
    dsimp only [L]
    linarith only [ha,hStep]
  have hLB : s^3 * L ∈ lowerBounds (centeredProfile A b D (-s^4) '' Ioi 0) := by
    rintro _ ⟨y,hy,rfl⟩
    exact hLow y hy
  refine ⟨le_csInf hN hLB, ?_⟩
  have hY : 0 < k/s := div_pos hk hs
  have hTrial := csInf_le ⟨s^3*L,hLB⟩
    (show centeredProfile A b D (-s^4) (k/s) ∈ centeredProfile A b D (-s^4) '' Ioi 0 from
      ⟨k/s,hY,rfl⟩)
  rw [hForm (k/s) hY, mul_div_left_comm, div_self hs.ne', mul_one] at hTrial
  have hMin := (linear_profile_minimum (show 0 < 2*D by positivity) hk hBalance k hk).2.mpr rfl
  rw [← hMin] at hTrial
  apply hTrial.trans
  unfold L
  rw [div_pow, ← mul_div_assoc]
  ring_nf
  exact le_rfl

private theorem centered_profile_bddBelow {A b D w : ℝ}
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hD : 0 ≤ D) :
    BddBelow (centeredProfile A b D w '' Ioi 0) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  unfold centeredProfile
  have hy' : 0 < y := hy
  exact add_nonneg (by positivity) (centered_radial_nonnegative hD hy'.le)

private noncomputable def centeredMinimum (A b D w : ℝ) :=
  sInf (centeredProfile A b D w '' Ioi 0)

private theorem centered_minimum_lower {A b D k w : ℝ} (hA : 0 < A)
    (hD : 0 ≤ D) (hk : 0 < k) (hBalance : 3*b = 2*A*k^5) :
    (5/3)*A*k^2 ≤ centeredMinimum A b D w := by
  refine le_csInf ?_ ?_
  · exact (show (Ioi (0 : ℝ)).Nonempty from ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩).image _
  · rintro _ ⟨y,hy,rfl⟩
    exact ((quadratic_profile_minimum hA hk hBalance y hy).1).trans
      (le_add_of_nonneg_right (centered_radial_nonnegative hD (Set.mem_Ioi.mp hy).le))

private theorem centered_minimum_interior {A b D k w : ℝ} (hA : 0 < A)
    (hb : 0 < b) (hD : 0 ≤ D) (hk : 0 < k) (hBalance : 3*b = 2*A*k^5)
    (hw : k ≤ w) : centeredMinimum A b D w = (5/3)*A*k^2 := by
  refine le_antisymm ?_ (centered_minimum_lower hA hD hk hBalance)
  have hTrial := csInf_le (centered_profile_bddBelow (w := w) hA.le hb.le hD)
    (show centeredProfile A b D w k ∈ centeredProfile A b D w '' Ioi 0 from ⟨k,hk,rfl⟩)
  have hw' : 0 ≤ w := hk.le.trans hw
  apply hTrial.trans_eq
  unfold centeredProfile
  rw [max_eq_left (sub_nonpos.mpr hw), max_eq_left (neg_nonpos.mpr hw'),
    sub_self, mul_zero, add_zero]
  exact ((quadratic_profile_minimum hA hk hBalance k hk).2.mpr rfl).symm

private theorem centered_minimum_continuous {A b D : ℝ}
    (hA : 0 < A) (hb : 0 < b) (hD : 0 < D) : Continuous (centeredMinimum A b D) := by
  apply continuous_iff_continuousAt.2
  intro w
  apply tendsto_order.2
  let C (u : ℝ) := D*(max 0 (-u))^2
  have hC : Continuous C := by unfold C; fun_prop
  have hN : (Ioi (0 : ℝ)).Nonempty := ⟨1, by norm_num⟩
  have hShift : centeredMinimum A b D w = sInf (crossoverProfile A b D w '' Ioi 0)-C w := by
    unfold centeredMinimum
    rw [show centeredProfile A b D w = fun y => crossoverProfile A b D w y-C w by
      funext y
      simp only [centeredProfile,crossoverProfile,C]
      ring]
    exact sInf_sub_const hN (crossoverProfile_bddBelow hA.le hb.le hD.le) _
  constructor
  · intro a ha
    obtain ⟨d,had,hd⟩ := exists_between ha
    have hd' : d+C w < sInf (crossoverProfile A b D w '' Ioi 0) := by
      rw [hShift] at hd
      linarith only [hd]
    have hBound := crossover_lower hA hb hD (tendsto_const_nhds (x := A))
      (tendsto_const_nhds (x := b)) (tendsto_const_nhds (x := D))
      (tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 w) (𝓝 w)) hd'
    have hCnear := hC.continuousAt.eventually (Iio_mem_nhds
      (show C w < d+C w-a by linarith only [had]))
    filter_upwards [hBound,hCnear] with u hU hCu
    have hR : d+C w-C u ≤ centeredMinimum A b D u := by
      refine le_csInf (hN.image _) ?_
      rintro _ ⟨y,hy,rfl⟩
      have h := hU y hy (max y u) (le_max_left _ _)
      have hMax : max y u-u = max 0 (y-u) := by
        rcases le_total y u with h | h
        · simp [max_eq_right h,max_eq_left (sub_nonpos.mpr h)]
        · simp [max_eq_left h,max_eq_right (sub_nonneg.mpr h)]
      rw [id_eq, hMax] at h
      unfold centeredProfile
      dsimp only [C]
      change d + D*(max 0 (-w))^2 < A*y^2+b/y^3+D*(max 0 (y-u))^2 at h
      linarith only [h]
    linarith only [hR,hCu]
  · intro a ha
    obtain ⟨v,⟨y,hy,rfl⟩,hValue⟩ := exists_lt_of_csInf_lt
      (hN.image (centeredProfile A b D w)) ha
    have hPoint : Continuous (fun u => centeredProfile A b D u y) := by
      unfold centeredProfile
      fun_prop
    filter_upwards [hPoint.continuousAt.eventually (Iio_mem_nhds hValue)] with u hu
    exact (csInf_le (centered_profile_bddBelow hA.le hb.le hD.le) ⟨y,hy,rfl⟩).trans_lt hu

-- The finite prefixes stay a positive distance from zero.
private theorem tendsto_nhdsWithin_range_of_pos_seq {β : Type*} {l : Filter β}
    {f : ℝ → β} {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hf : Tendsto (f ∘ x) atTop l) :
    Tendsto f (𝓝[range x] (0 : ℝ)) l := by
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hf hs)
  let F := x '' Iio N
  have hFin : F.Finite := (finite_Iio N).image x
  have h0 : (0 : ℝ) ∈ Fᶜ := by
    intro h
    obtain ⟨n,hn,heq⟩ := h
    exact (hx n).ne' heq
  have hC : Fᶜ ∈ 𝓝[range x] (0 : ℝ) :=
    nhdsWithin_le_nhds (hFin.isClosed.isOpen_compl.mem_nhds h0)
  filter_upwards [hC,self_mem_nhdsWithin (s := range x)] with t hnot ht
  obtain ⟨n,rfl⟩ := ht
  exact hN n (not_lt.mp fun hn => hnot ⟨n,hn,rfl⟩)

private noncomputable def normalizedOffset (rho : ℝ) (cap : ℝ → ℝ) (t : ℝ) :=
  (1-rho/cap t)/t

private noncomputable def capForOffset (rho : ℝ) (w : ℝ → ℝ) (t : ℝ) :=
  rho/(1-t*w t)

private theorem offset_capForOffset {rho : ℝ} (hr : rho ≠ 0) {w : ℝ → ℝ}
    {t : ℝ} (ht : t ≠ 0) :
    normalizedOffset rho (capForOffset rho w) t = w t := by
  unfold normalizedOffset capForOffset
  rw [div_div_cancel₀ hr, sub_sub_cancel, mul_div_cancel_left₀ _ ht]

private theorem glue_sequence_limit {β : Type*} {l : Filter β}
    {f g : ℝ → β} {x : ℕ → ℝ} [DecidablePred (· ∈ range x)] (hx : ∀ n, 0 < x n)
    (hf : Tendsto (f ∘ x) atTop l) (hg : Tendsto g (𝓝[>] (0 : ℝ)) l) :
    Tendsto ((range x).piecewise f g) (𝓝[>] (0 : ℝ)) l := by
  exact (tendsto_nhdsWithin_range_of_pos_seq hx hf).mono_left
    (nhdsWithin_mono _ inter_subset_right) |>.piecewise_nhdsWithin
    (hg.mono_left (nhdsWithin_mono _ inter_subset_left))

private theorem cap_offset_piecewise (rho : ℝ) (s : Set ℝ) [DecidablePred (· ∈ s)]
    (f g : ℝ → ℝ) :
    normalizedOffset rho (s.piecewise f g) =
      s.piecewise (normalizedOffset rho f) (normalizedOffset rho g) := by
  funext t
  by_cases ht : t ∈ s <;> simp [normalizedOffset,ht]

private theorem positive_time_sequence {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] (0 : ℝ))) :
    ∀ᶠ n in atTop, 0 < x n :=
  hx.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))

private noncomputable def curvatureExcess (rho : ℝ) (cap share : ℝ → ℝ) (t : ℝ) :=
  sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    lineHessian (normalizeCost 1 (t^5*share t) (t^5*(1-share t)) (cap t)) p.1 p.2)
    '' cappedUnitDirections) - diagonalCurvature (cap t) (min 1 (rho/cap t))

private theorem finite_offset_on_sequence
    {rho w : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hr : rho ≠ 0) {cap share : ℝ → ℝ}
    (hShare : ∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] (0 : ℝ))) (hxPos : ∀ n, 0 < x n)
    (hW : Tendsto (normalizedOffset rho cap ∘ x) atTop (𝓝 w)) :
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let b := leadingGap rho 1
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    Tendsto (fun n => curvatureExcess rho cap share (x n)/(x n)^2)
      atTop (𝓝 (centeredMinimum A b D w)) := by
  classical
  intro A b D
  let fallback := capForOffset rho (fun _ => w)
  let glued := (range x).piecewise cap fallback
  have hW0 : Tendsto (normalizedOffset rho fallback) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact (offset_capForOffset hr (w := fun _ => w) (show 0 < t from ht).ne').symm
  have hG : Tendsto (normalizedOffset rho glued) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    rw [show normalizedOffset rho glued =
      (range x).piecewise (normalizedOffset rho cap) (normalizedOffset rho fallback) from
      cap_offset_piecewise _ _ _ _]
    exact glue_sequence_limit hxPos hW hW0
  have hC := (MovingCapWeakGap.moving_cap_weak_gap_asymptotic hRoot hG hShare).comp hx
  refine hC.congr fun n => ?_
  have hEq : glued (x n) = cap (x n) := Set.piecewise_eq_of_mem _ _ _ (mem_range_self n)
  simp only [Function.comp_def,curvatureExcess,hEq]

private theorem capForOffset_limit {rho : ℝ} {w : ℝ → ℝ}
    (hNear : Tendsto (fun t => t*w t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (capForOffset rho w) (𝓝[>] 0) (𝓝 rho) := by
  have hDen := (tendsto_const_nhds (x := (1 : ℝ))).sub hNear
  rw [sub_zero] at hDen
  have hC := (tendsto_const_nhds (x := rho)).div hDen one_ne_zero
  rw [div_one] at hC
  exact hC

private theorem offset_capForOffset_eventuallyEq {rho : ℝ} (hr : rho ≠ 0)
    {w : ℝ → ℝ} : normalizedOffset rho (capForOffset rho w) =ᶠ[𝓝[>] 0] w := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  exact offset_capForOffset hr (show 0 < t from ht).ne'

private theorem positive_offset_on_sequence
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) (hr : rho ∈ Ioo 0 1)
    {cap share : ℝ → ℝ} (hc : Tendsto cap (𝓝[>] 0) (𝓝 rho))
    (hShare : ∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] (0 : ℝ))) (hxPos : ∀ n, 0 < x n)
    (hW : Tendsto (normalizedOffset rho cap ∘ x) atTop atTop) :
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let b := leadingGap rho 1
    let k := (3*b/(2*A)) ^ ((5 : ℝ)⁻¹)
    Tendsto (fun n => curvatureExcess rho cap share (x n)/(x n)^2)
      atTop (𝓝 ((5/3)*A*k^2)) := by
  classical
  intro A b k
  have hA : 0 < A := by
    simpa [A,anchorScaleCoefficient] using anchorScaleCoefficient_pos (c := rho)
      (m := 1) zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  obtain ⟨hk,hBalance⟩ := fifth_root_balance hA hb
  change 0 < k at hk
  let fallback := capForOffset rho (fun _ => k)
  let glued := (range x).piecewise cap fallback
  have hFallback : Tendsto fallback (𝓝[>] (0 : ℝ)) (𝓝 rho) := by
    apply capForOffset_limit
    have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hT.mul_const k
  have hGlue : Tendsto glued (𝓝[>] (0 : ℝ)) (𝓝 rho) :=
    glue_sequence_limit hxPos (hc.comp hx) hFallback
  have hOffset : ∀ r < k, ∀ᶠ t in 𝓝[>] 0, r < normalizedOffset rho glued t := by
    intro r hR
    have hSeq : Tendsto (normalizedOffset rho cap ∘ x) atTop (𝓟 (Ioi r)) :=
      tendsto_principal.2 (hW.eventually_gt_atTop r)
    have hRest : Tendsto (normalizedOffset rho fallback) (𝓝[>] 0) (𝓟 (Ioi r)) := by
      apply tendsto_principal.2
      filter_upwards [offset_capForOffset_eventuallyEq hr.1.ne'
        (w := fun _ => k)] with t hEq
      change r < normalizedOffset rho fallback t
      rw [hEq]
      exact hR
    have hs := glue_sequence_limit hxPos hSeq hRest
    rw [← cap_offset_piecewise] at hs
    exact tendsto_principal.1 hs
  have hG := SaturatedMovingCapWeakGap.saturated_moving_cap_weak_gap_asymptotic
    hRoot hGlue hOffset hShare
  have hNonBoundary := offset_cap_eventually_supercritical hr hk hGlue hOffset
  have hCaps := hGlue.eventually (Ioi_mem_nhds hr.1)
  refine (hG.comp hx).congr' ?_
  filter_upwards [hx.eventually hNonBoundary, hx.eventually hCaps] with n hs hpos
  have hCapPos : 0 < glued (x n) := hpos
  have hSuper : rho < glued (x n) := hs
  have hEq : glued (x n) = cap (x n) := Set.piecewise_eq_of_mem _ _ _ (mem_range_self n)
  have hMin : min 1 (rho/cap (x n)) = rho/cap (x n) := by
    rw [← hEq, min_eq_right ((div_lt_one hCapPos).mpr hSuper).le]
  simp only [Function.comp_def,curvatureExcess,hEq,hMin]

private theorem positive_rpow_right_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t^a) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [nhdsWithin, tendsto_inf]
  refine ⟨?_, tendsto_principal.2 ?_⟩
  · change Tendsto (fun t : ℝ => t ^ a) (𝓝[>] 0) (𝓝 0)
    simpa only [Real.zero_rpow ha.ne'] using
      (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact Real.rpow_pos_of_pos ht a

private theorem power_five_right_zero :
    Tendsto (fun t : ℝ => t^5) (𝓝[>] 0) (𝓝[>] 0) := by
  refine (positive_rpow_right_zero (a := (5 : ℝ)) (by norm_num)).congr fun t => ?_
  exact Real.rpow_natCast t 5

private noncomputable def negativeFallbackOffset (t : ℝ) := -(Real.sqrt t)⁻¹

private theorem negativeFallbackOffset_limit :
    Tendsto negativeFallbackOffset (𝓝[>] 0) atBot := by
  have hSqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    exact (positive_rpow_right_zero (a := (1/2 : ℝ)) (by norm_num)).congr
      fun t => (Real.sqrt_eq_rpow t).symm
  exact tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hSqrt)

private theorem negativeFallbackCap_limit (rho : ℝ) :
    Tendsto (capForOffset rho negativeFallbackOffset) (𝓝[>] 0) (𝓝 rho) := by
  apply capForOffset_limit
  have h : Tendsto (fun t : ℝ => -Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.neg.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have ht' : 0 < t := ht
  unfold negativeFallbackOffset
  rw [mul_neg]
  apply congrArg Neg.neg
  calc Real.sqrt t = (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 ht').ne', mul_one]
    _ = t * (Real.sqrt t)⁻¹ := by rw [Real.mul_self_sqrt ht'.le]

private theorem power_fifth_root_cancel {t : ℝ} (ht : 0 ≤ t) :
    (t^5)^((5 : ℝ)⁻¹) = t := by
  rw [← Real.rpow_natCast t 5, ← Real.rpow_mul ht]
  norm_num

private theorem quarter_root_four {v : ℝ} (hv : 0 ≤ v) :
    (v^((4 : ℝ)⁻¹))^4 = v := by
  rw [← Real.rpow_mul_natCast hv]
  norm_num

private theorem subcritical_scale_power_factor {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    (t*q^4)^(3/4 : ℝ)*(t^5)^(1/4 : ℝ) = t^2*q^3 := by
  rw [Real.mul_rpow ht.le (pow_nonneg hq.le _), ← Real.rpow_natCast q 4,
    ← Real.rpow_natCast t 5, ← Real.rpow_mul hq.le, ← Real.rpow_mul ht.le]
  norm_num
  rw [mul_comm (t^(3/4 : ℝ)) (q^3), mul_assoc, ← Real.rpow_add ht]
  norm_num
  ring

private theorem eps_as_fifth_power {e : ℝ} (he : 0 ≤ e) :
    (e ^ ((5 : ℝ)⁻¹))^5 = e := by
  rw [← Real.rpow_mul_natCast he]
  norm_num

private theorem negative_offset_on_sequence
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) (hr : rho ∈ Ioo 0 1)
    {cap share : ℝ → ℝ} (hc : Tendsto cap (𝓝[>] 0) (𝓝 rho))
    (hShare : ∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] (0 : ℝ))) (hxPos : ∀ n, 0 < x n)
    (hW : Tendsto (normalizedOffset rho cap ∘ x) atTop atBot) :
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let k := (3*b/(2*D)) ^ ((4 : ℝ)⁻¹)
    let s (n : ℕ) := (-normalizedOffset rho cap (x n))^((4 : ℝ)⁻¹)
    Tendsto (fun n => curvatureExcess rho cap share (x n)/((x n)^2*(s n)^3))
      atTop (𝓝 ((8/3)*D*k)) := by
  classical
  intro D b k s
  let fallback := capForOffset rho negativeFallbackOffset
  let glued := (range x).piecewise cap fallback
  let W := normalizedOffset rho glued
  let δ (t : ℝ) := rho/glued t-1
  have hGlue : Tendsto glued (𝓝[>] (0 : ℝ)) (𝓝 rho) :=
    glue_sequence_limit hxPos (hc.comp hx) (negativeFallbackCap_limit rho)
  have hW0 : Tendsto W (𝓝[>] (0 : ℝ)) atBot := by
    have hFall : Tendsto (normalizedOffset rho fallback) (𝓝[>] (0 : ℝ)) atBot :=
      negativeFallbackOffset_limit.congr' (offset_capForOffset_eventuallyEq hr.1.ne').symm
    have h := glue_sequence_limit hxPos hW hFall
    rw [← cap_offset_piecewise] at h
    exact h
  have hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hWneg : ∀ᶠ t in 𝓝[>] 0, W t < 0 := hW0.eventually_lt_atBot 0
  have hDeltaEq (t : ℝ) (ht : 0 < t) : δ t = t*(-W t) := by
    dsimp only [δ,W,normalizedOffset]
    rw [mul_neg, mul_comm t, div_mul_cancel₀ _ ht.ne']
    ring
  have hWpos := tendsto_neg_atBot_atTop.comp hW0
  have hCpos := hGlue.eventually (Ioi_mem_nhds hr.1)
  have hSub : ∀ᶠ t in 𝓝[>] 0, glued t < rho := by
    filter_upwards [hT,hWneg,hCpos] with t ht hw hcpos
    have hd : 0 < δ t := hDeltaEq t ht ▸ mul_pos ht (neg_pos.mpr hw)
    simpa only [one_mul] using (lt_div_iff₀ (show 0 < glued t from hcpos)).mp
      (show 1 < rho/glued t from sub_pos.mp hd)
  have hRatio : Tendsto (fun t => t^5/(δ t)^5) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hWpos).pow 5
    rw [zero_pow (by decide : (5 : ℕ) ≠ 0)] at h
    refine h.congr' ?_
    filter_upwards [hT,hWneg] with t ht hw
    change ((-W t)⁻¹)^5 = t^5/(δ t)^5
    rw [hDeltaEq t ht,mul_pow,inv_pow]
    field_simp [ht.ne',(neg_pos.mpr hw).ne']
  let root (e : ℝ) := e^((5 : ℝ)⁻¹)
  have hRootT : Tendsto root (𝓝[>] 0) (𝓝[>] 0) :=
    positive_rpow_right_zero (by norm_num)
  have hRatioEps : Tendsto (fun e => e/(rho/glued (root e)-1)^5) (𝓝[>] 0) (𝓝 0) := by
    refine (hRatio.comp hRootT).congr' ?_
    filter_upwards [hT] with e he
    change (root e)^5/(δ (root e))^5 = e/(δ (root e))^5
    rw [eps_as_fifth_power he.le]
  have hShareE : ∀ᶠ e in 𝓝[>] 0, share (root e) ∈ Icc 0 1 := hRootT.eventually hShare
  have hMain := SubcriticalJointWeakGap.subcritical_joint_weak_gap_asymptotic hRoot
    (hGlue.comp hRootT) (hRootT.eventually hSub) hShareE hRatioEps
  have hLimit := (hMain.comp power_five_right_zero).comp hx
  have hDEq : rho*(76-106*rho+72*rho^2)/(2*(1-rho)^2) = 2*D := by
    unfold D
    have h : 1-rho ≠ 0 := (sub_pos.mpr hr.2).ne'
    field_simp [h]
    ring
  rw [hDEq] at hLimit
  have hC := hx.eventually hCpos
  have hLess := hx.eventually hSub
  have hS := hx.eventually hWneg
  have hValue : Tendsto (fun n => curvatureExcess rho cap share (x n)/((x n)^2*(s n)^3))
      atTop (𝓝 ((4/3)*(2*D)*k)) := by
    refine hLimit.congr' ?_
    filter_upwards [hC,hLess,hS] with n hcpos hless hw
    have hEq : glued (x n) = cap (x n) := Set.piecewise_eq_of_mem _ _ _ (mem_range_self n)
    have hSub1 : 1 ≤ rho/cap (x n) := by
      rw [← hEq,le_div_iff₀ (show 0 < glued (x n) from hcpos),one_mul]
      exact hless.le
    have hs0 : 0 < -W (x n) := neg_pos.mpr hw
    have hs1 : 0 < s n := by
      apply Real.rpow_pos_of_pos _ _
      simpa only [W,normalizedOffset,hEq] using hs0
    have hFour : (s n)^4 = -W (x n) := by
      unfold s W normalizedOffset
      rw [hEq]
      exact quarter_root_four (show 0 ≤ -normalizedOffset rho cap (x n) by
        simpa only [W,normalizedOffset,hEq] using hs0.le)
    have hScale : (δ (x n))^(3/4 : ℝ)*((x n)^5)^(1/4 : ℝ) =
        (x n)^2*(s n)^3 := by
      rw [hDeltaEq _ (hxPos n), ← hFour]
      exact subcritical_scale_power_factor (hxPos n) hs1
    have hRootEq : root ((x n)^5) = x n := power_fifth_root_cancel (hxPos n).le
    dsimp only [Function.comp_def]
    rw [hRootEq]
    change _/((δ (x n))^(3/4 : ℝ)*((x n)^5)^(1/4 : ℝ)) = _
    rw [hScale]
    simp only [curvatureExcess,hEq,min_eq_left hSub1]
  convert hValue using 2
  ring

private theorem negative_scalar_limit {A b D k : ℝ} (hA : 0 < A)
    (hD : 0 < D) (hk : 0 < k) (hBal : 3*b = 2*D*k^4)
    {v : ℕ → ℝ} (hv : Tendsto v atTop atBot) :
    let s (n : ℕ) := (-v n)^((4 : ℝ)⁻¹)
    Tendsto (fun n => centeredMinimum A b D (v n)/(s n)^3) atTop (𝓝 ((8/3)*D*k)) := by
  intro s
  let L := (8/3)*D*k
  let E := (A+D)*k^2
  have hS : Tendsto s atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (4 : ℝ)⁻¹ by norm_num)).comp (tendsto_neg_atBot_atTop.comp hv)
  have hErr : Tendsto (fun n => E/(s n)^5) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hS).pow 5 |>.const_mul E
    simpa only [Function.comp_def,inv_pow,← div_eq_mul_inv,zero_pow (by decide : (5 : ℕ) ≠ 0),
      mul_zero] using h
  have hUpper : Tendsto (fun n => L+E/(s n)^5) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := L)).add hErr
  have hBoth : ∀ᶠ n in atTop, L ≤ centeredMinimum A b D (v n)/(s n)^3 ∧
      centeredMinimum A b D (v n)/(s n)^3 ≤ L+E/(s n)^5 := by
    filter_upwards [hv.eventually_lt_atBot 0, hS.eventually_gt_atTop 0] with n hvn hs
    have h4 : -(s n)^4 = v n := by
      dsimp only [s]
      rw [quarter_root_four (neg_pos.mpr hvn).le, neg_neg]
    have h := negative_offset_scalar_bounds hA hD hk hs hBal
    change (s n)^3*L ≤ centeredMinimum A b D (-(s n)^4) ∧
      centeredMinimum A b D (-(s n)^4) ≤ (s n)^3*L+E/(s n)^2 at h
    rw [h4] at h
    constructor
    · exact (le_div_iff₀ (pow_pos hs 3)).mpr (by simpa only [mul_comm L] using h.1)
    · apply (div_le_iff₀ (pow_pos hs 3)).mpr
      convert h.2 using 1
      field_simp [hs.ne']
  exact tendsto_const_nhds.squeeze' hUpper (hBoth.mono fun _ h => h.1) (hBoth.mono fun _ h => h.2)

private theorem fourth_root_balance {C b : ℝ} (hC : 0 < C) (hb : 0 < b) :
    let k := (3*b/C)^((4 : ℝ)⁻¹)
    0 < k ∧ 3*b = C*k^4 := by
  intro k
  have h : 0 < 3*b/C := by positivity
  refine ⟨Real.rpow_pos_of_pos h _, ?_⟩
  rw [show k^4 = 3*b/C from quarter_root_four h.le]
  field_simp [hC.ne']

set_option maxHeartbeats 1600000 in
-- The subsequence argument assembles the three path limits and their scalar normalizations.
theorem all_path_weak_gap_relative_asymptotic :
    let readCurvature := fun weights : ℝ × ℝ × ℝ =>
      sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        lineHessian (normalizeCost 1 weights.1 weights.2.1 weights.2.2) p.1 p.2)
        '' cappedUnitDirections)
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let b := leadingGap rho 1
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let P (w : ℝ) := sInf ((fun y => A*y^2+b/y^3+D*((max 0 (y-w))^2-(max 0 (-w))^2)) '' Ioi 0)
    let Q (t : ℝ) := readCurvature (t^5*share t,t^5*(1-share t),cap t)
    Tendsto (fun t => (Q t-diagonalCurvature (cap t) (min 1 (rho/cap t))) /
      (t^2*P ((1-rho/cap t)/t))) (𝓝[>] 0) (𝓝 1) := by
  intro readCurvature rho hRoot cap hc share hShare A b D P Q
  change Tendsto (fun t => curvatureExcess rho cap share t /
    (t^2*centeredMinimum A b D (normalizedOffset rho cap t))) (𝓝[>] 0) (𝓝 1)
  have hr : rho ∈ Ioo 0 1 := by
    obtain ⟨r, hBracket, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
    rw [hUnique rho hRoot]
    exact ⟨(by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
      hBracket.2.trans (by norm_num)⟩
  have hA : 0 < A := by
    simpa [A,anchorScaleCoefficient] using anchorScaleCoefficient_pos (c := rho)
      (m := 1) zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hD : 0 < D := by
    have hn : 0 < 76-106*rho+72*rho^2 := by nlinarith only [sq_nonneg (rho-53/72)]
    have hs := sub_pos.mpr hr.2
    exact div_pos (mul_pos hr.1 hn) (mul_pos (by norm_num) (pow_pos hs 2))
  let k := (3*b/(2*A))^((5 : ℝ)⁻¹)
  obtain ⟨hk,hBal⟩ := fifth_root_balance hA hb
  change 0 < k at hk
  change 3*b = 2*A*k^5 at hBal
  have hP (w : ℝ) : 0 < centeredMinimum A b D w :=
    (show 0 < (5/3 : ℝ)*A*k^2 by positivity).trans_le (centered_minimum_lower hA hD.le hk hBal)
  let W := normalizedOffset rho cap
  let E := curvatureExcess rho cap share
  refine tendsto_of_subseq_tendsto fun x hx => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (positive_time_sequence hx)
  let x' (n : ℕ) := x (n+N)
  have hShift : Tendsto (fun n : ℕ => n+N) atTop atTop := by
    refine tendsto_atTop.2 fun j => eventually_atTop.2 ⟨j, ?_⟩
    intro n hn
    exact hn.trans (Nat.le_add_right n N)
  have hx' : Tendsto x' atTop (𝓝[>] (0 : ℝ)) := hx.comp hShift
  obtain ⟨w,φ,hφ,hW⟩ := CompactSpace.tendsto_subseq (fun n => (W (x' n) : EReal))
  refine ⟨fun n => φ n+N, ?_⟩
  let u (n : ℕ) := x' (φ n)
  have hu : Tendsto u atTop (𝓝[>] (0 : ℝ)) := hx'.comp hφ.tendsto_atTop
  have huPos (n : ℕ) : 0 < u n := hN _ (Nat.le_add_left _ _)
  change Tendsto (fun n => ((W (u n) : ℝ) : EReal)) atTop (𝓝 w) at hW
  change Tendsto (fun n => E (u n)/((u n)^2*centeredMinimum A b D (W (u n)))) atTop (𝓝 1)
  induction w using EReal.rec with
  | bot =>
    have hBot := EReal.tendsto_coe_nhds_bot_iff.mp hW
    let j := (3*b/(2*D))^((4 : ℝ)⁻¹)
    let S (n : ℕ) := (-W (u n))^((4 : ℝ)⁻¹)
    let L := (8/3)*D*j
    obtain ⟨hj,hjBal⟩ := fourth_root_balance (show 0 < 2*D by positivity) hb
    change 0 < j at hj
    change 3*b = 2*D*j^4 at hjBal
    have hDen := negative_scalar_limit hA hD hj hjBal hBot
    have hNum := negative_offset_on_sequence hRoot hr hc hShare hu huPos hBot
    have hRatio := hNum.div hDen (show L ≠ 0 by unfold L; positivity)
    change Tendsto (fun n => (E (u n)/((u n)^2*(S n)^3)) /
      (centeredMinimum A b D (W (u n))/(S n)^3)) atTop (𝓝 (L/L)) at hRatio
    rw [div_self (show L ≠ 0 by unfold L; positivity)] at hRatio
    refine hRatio.congr' ?_
    filter_upwards [hBot.eventually_lt_atBot 0] with n hn
    have hs : 0 < S n := Real.rpow_pos_of_pos (neg_pos.mpr hn) _
    field_simp [(huPos n).ne',hs.ne',(hP (W (u n))).ne']
  | coe w =>
    have hw := EReal.tendsto_coe.mp hW
    have hNum := finite_offset_on_sequence hRoot hr.1.ne' hShare hu huPos hw
    have hDen := (centered_minimum_continuous hA hb hD).continuousAt.tendsto.comp hw
    have hRatio := hNum.div hDen (hP w).ne'
    rw [div_self (hP w).ne'] at hRatio
    exact hRatio.congr fun n => div_div _ _ _
  | top =>
    have hTop := EReal.tendsto_coe_nhds_top_iff.mp hW
    let L := (5/3)*A*k^2
    have hDen : Tendsto (fun n => centeredMinimum A b D (W (u n))) atTop (𝓝 L) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hTop.eventually_ge_atTop k] with n hn
      exact (centered_minimum_interior hA hb hD.le hk hBal hn).symm
    have hNum := positive_offset_on_sequence hRoot hr hc hShare hu huPos hTop
    have hRatio := hNum.div hDen (show L ≠ 0 by unfold L; positivity)
    rw [div_self (show L ≠ 0 by unfold L; positivity)] at hRatio
    exact hRatio.congr fun n => div_div _ _ _

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap
