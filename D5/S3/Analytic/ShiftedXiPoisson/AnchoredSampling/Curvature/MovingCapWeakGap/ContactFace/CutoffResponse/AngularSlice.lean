/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Angular disagreement through the shifted strict depth threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.AngularSlice

noncomputable section

open Set MeasureTheory Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
open Set MeasureTheory
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementCoefficient (explicit_width)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial QuarticDepthInfima WeightedCappedLimit
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactBranchDisagreementCoefficient MovingCapWeakGap.ContactBranchDisagreementVolume
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

private theorem negative_slice_width {a d c t : ℝ} (ha : a < 0) (hd : 0 < d) (ht : 0 < t) :
    let U := √(d^2 + 4 * t^4 * c^2)
    (volume (quadraticSliceDisagreement a d c t)).toReal =
      2 * √(4 * t^2 * c^2 + 2 * a * (U + d)) / U := by
  intro U
  let P := d^2 + 4 * t^4 * c^2
  let K := d * a + t^2 * c^2 - t^2 * a^2
  have hP : 0 < P := by dsimp [P]; positivity
  have hU : 0 < U := Real.sqrt_pos.2 hP
  have hU2 : U^2 = P := Real.sq_sqrt hP.le
  by_cases hK : 0 ≤ K
  · let m := (d * a + 2 * t^2 * c^2) / P
    let h := (2 * t * |c| * √K) / P
    let l := m - h
    let u := m + h
    have hm : 0 < m := by
      dsimp [m]
      apply div_pos _ hP
      dsimp [K] at hK
      nlinarith only [hK, mul_pos (sq_pos_of_pos ht) (sq_pos_of_neg ha),
        mul_nonneg (sq_nonneg t) (sq_nonneg c)]
    have hh : 0 ≤ h := by dsimp [h]; positivity
    have hOrd : l ≤ u := by dsimp [l, u]; linarith only [hh]
    have hSum : l + u = (2 * d * a + 4 * t^2 * c^2) / P := by dsimp [l, u, m]; ring
    have hProd : l * u = a^2 / P := by
      have hSqK : (√K)^2 = K := Real.sq_sqrt hK
      have hNum : (d * a + 2 * t^2 * c^2)^2 - (2 * t * |c| * √K)^2 = a^2 * P := by
        simp only [mul_pow, sq_abs, hSqK]
        dsimp only [P, K]
        ring
      dsimp only [l, u, m, h]
      rw [← sub_div, ← add_div, ← mul_div_mul_comm,
        mul_comm (d * a + 2 * t^2 * c^2 - 2 * t * |c| * √K), ← sq_sub_sq, hNum]
      field_simp
    have hu : 0 < u := add_pos_of_pos_of_nonneg hm hh
    have hl : 0 < l := by
      have h : 0 < l * u := hProd.symm ▸ div_pos (sq_pos_of_neg ha) hP
      exact pos_of_mul_pos_left h hu.le
    have hBound : t^2 * (l + u) < 1 := by
      rw [hSum, ← mul_div_assoc, div_lt_one hP]
      dsimp [P]
      nlinarith only [sq_pos_of_pos hd, mul_neg_of_pos_of_neg
        (mul_pos (sq_pos_of_pos ht) hd) ha]
    have hChart : t^2 * u < 1 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hl.le) (sq_nonneg t)).trans_lt hBound
    have hLeft : 0 ≤ √u - √l := sub_nonneg.mpr (Real.sqrt_le_sqrt hOrd)
    rw [exact_root_volume ht hd hl hOrd hChart hSum hProd, ENNReal.toReal_ofReal
      (mul_nonneg (by norm_num) hLeft)]
    have hCross : √u * √l = (-a) / U := by
      rw [← Real.sqrt_mul hu.le, mul_comm u l, hProd, Real.sqrt_div (sq_nonneg a),
        Real.sqrt_sq_eq_abs, abs_of_neg ha]
    have hSq : (√u - √l)^2 = (4 * t^2 * c^2 + 2 * a * (U + d)) / P := by
      rw [sub_sq, Real.sq_sqrt hu.le, Real.sq_sqrt hl.le]
      calc
        _ = (l + u) - 2 * (√u * √l) := by ring
        _ = _ := by
          rw [hSum, hCross]
          field_simp [hP.ne', hU.ne']
          nlinarith only [congrArg (fun x : ℝ => 2 * a * x) hU2]
    have hRad : 0 ≤ 4 * t^2 * c^2 + 2 * a * (U + d) := by
      have : 0 ≤ (4 * t^2 * c^2 + 2 * a * (U + d)) / P := by rw [← hSq]; positivity
      exact (div_nonneg_iff.mp this).elim And.left (fun h => (hP.not_ge h.2).elim)
    have hWidth : √u - √l = √(4 * t^2 * c^2 + 2 * a * (U + d)) / U := by
      have hRight : 0 ≤ √(4 * t^2 * c^2 + 2 * a * (U + d)) / U := by positivity
      have hR : (√(4 * t^2 * c^2 + 2 * a * (U + d)) / U)^2 =
          (4 * t^2 * c^2 + 2 * a * (U + d)) / P := by
        rw [div_pow, Real.sq_sqrt hRad, hU2]
      simpa only [Real.sqrt_sq hLeft, Real.sqrt_sq hRight] using
        congrArg Real.sqrt (hSq.trans hR.symm)
    rw [hWidth]
    ring
  · have hKneg : K < 0 := lt_of_not_ge hK
    have hUminus : U - d + 2 * t^2 * a < 0 := by
      have hProd : (U + d - 2 * t^2 * a) * (U - d + 2 * t^2 * a) = 4 * t^2 * K := by
        calc
          _ = U^2 - (d - 2 * t^2 * a)^2 := by ring
          _ = _ := by rw [hU2]; dsimp [P, K]; ring
      have hPos : 0 < U + d - 2 * t^2 * a := by
        nlinarith only [hU, hd, mul_neg_of_pos_of_neg (sq_pos_of_pos ht) ha]
      have hNeg : (U + d - 2 * t^2 * a) * (U - d + 2 * t^2 * a) < 0 := by
        rw [hProd]
        exact mul_neg_of_pos_of_neg (by positivity) hKneg
      exact neg_of_mul_neg_right hNeg hPos.le
    have hRad : 4 * t^2 * c^2 + 2 * a * (U + d) ≤ 0 := by
      have hFormula : t^2 * (4 * t^2 * c^2 + 2 * a * (U + d)) = (U + d) * (U - d + 2 * t^2 * a) := by
        calc
          _ = P - d^2 + 2 * t^2 * a * (U + d) := by dsimp [P]; ring
          _ = _ := by rw [← hU2]; ring
      have hNeg : t^2 * (4 * t^2 * c^2 + 2 * a * (U + d)) < 0 := by
        rw [hFormula]
        exact mul_neg_of_pos_of_neg (add_pos hU hd) hUminus
      exact (neg_of_mul_neg_right hNeg (sq_nonneg t)).le
    have hEmpty : quadraticSliceDisagreement a d c t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b hb
      have hLe := ((quadratic_test_sandwich (b := b)).2 hb).2
      by_cases hc : c = 0
      · dsimp [P, K] at *
        rw [hc] at hLe
        nlinarith only [hLe, sq_pos_of_pos (show 0 < d * b^2 - a from
          sub_pos.mpr (ha.trans_le (by positivity)))]
      · have hSquare : P * (P * (b^2)^2 - (2 * d * a + 4 * t^2 * c^2) * b^2 + a^2) =
            (P * b^2 - (d * a + 2 * t^2 * c^2))^2 - 4 * t^2 * c^2 * K := by
          dsimp [P, K]
          ring
        have hNeg := mul_neg_of_pos_of_neg (show 0 < 4 * t^2 * c^2 by positivity) hKneg
        have hNonpos := mul_nonpos_of_nonneg_of_nonpos hP.le hLe
        rw [hSquare] at hNonpos
        linarith only [hNonpos, hNeg, sq_nonneg (P * b^2 - (d * a + 2 * t^2 * c^2))]
    rw [hEmpty, measure_empty, ENNReal.toReal_zero, Real.sqrt_eq_zero_of_nonpos hRad, mul_zero, zero_div]


private theorem zero_margin_slice_width {d c t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    let U := √(d^2 + 4 * t^4 * c^2)
    (volume (quadraticSliceDisagreement 0 d c t)).toReal =
      2 * √(4 * t^2 * c^2) / U := by
  intro U
  let P := d^2 + 4 * t^4 * c^2
  let w := √(4 * t^2 * c^2) / U
  have hP : 0 < P := by dsimp [P]; positivity
  have hU : 0 < U := Real.sqrt_pos.mpr hP
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hWsq : w^2 = (4 * t^2 * c^2) / P := by
    dsimp only [w]
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hP.le]
  have hWprod : P * w^2 = 4 * t^2 * c^2 := by
    rw [hWsq]
    field_simp
  have hWfit : t^2 * w^2 < 1 := by
    rw [hWsq, ← mul_div_assoc, div_lt_one hP]
    dsimp [P]
    nlinarith only [sq_pos_of_pos hd]
  have hInner : Ioo (-w) w \ ({0} : Set ℝ) ⊆ quadraticSliceDisagreement 0 d c t := by
    intro b hb
    have hbabs := abs_lt.mpr hb.1
    have hbsq := (sq_lt_sq₀ (abs_nonneg b) hw).mpr hbabs
    rw [sq_abs] at hbsq
    have hChart : |t * b| < 1 := by
      have h : (t * b)^2 < (1 : ℝ)^2 := by
        rw [mul_pow, one_pow]
        exact (mul_lt_mul_of_pos_left hbsq (sq_pos_of_pos ht)).trans hWfit
      simpa using sq_lt_sq.mp h
    have hneg : P * b^2 - 4 * t^2 * c^2 < 0 := by
      rw [← hWprod]
      exact sub_neg.mpr (mul_lt_mul_of_pos_left hbsq hP)
    have hBpos : 0 < b^2 := sq_pos_of_ne_zero hb.2
    apply (quadratic_test_sandwich (a := 0) (b := b)).1 hChart
    change P * (b^2)^2 - (2 * d * 0 + 4 * t^2 * c^2) * b^2 + 0^2 < 0
    convert mul_neg_of_pos_of_neg hBpos hneg using 1
    ring
  have hOuter : quadraticSliceDisagreement 0 d c t ⊆ Icc (-w) w := by
    intro b hb
    by_cases hb0 : b = 0
    · subst b
      exact ⟨neg_nonpos.mpr hw, hw⟩
    have hLe := ((quadratic_test_sandwich (b := b)).2 hb).2
    change P * (b^2)^2 - (2 * d * 0 + 4 * t^2 * c^2) * b^2 + 0^2 ≤ 0 at hLe
    have hQ : b^2 * (P * b^2 - 4 * t^2 * c^2) ≤ 0 := by convert hLe using 1 <;> ring
    have hB := nonpos_of_mul_nonpos_right hQ (sq_pos_of_ne_zero hb0)
    have hBsq : b^2 ≤ w^2 := by
      apply le_of_mul_le_mul_left _ hP
      linarith only [hB, hWprod]
    exact abs_le.mp (abs_le_of_sq_le_sq hBsq hw)
  have hVol : volume (quadraticSliceDisagreement 0 d c t) = ENNReal.ofReal (2 * w) := by
    apply le_antisymm
    · refine (measure_mono hOuter).trans_eq ?_
      rw [Real.volume_Icc, show w- -w = 2 * w by ring]
    · refine (measure_mono hInner).trans_eq' ?_
      rw [measure_sdiff_null (measure_singleton (μ := volume) (0 : ℝ)), Real.volume_Ioo]
      congr 1
      ring
  rw [hVol, ENNReal.toReal_ofReal (by positivity)]
  dsimp only [w]
  ring


private theorem clipped_square_root_as_threshold_measure {k v : ℝ} (hk : 0 < k) :
    volume.real {u : ℝ | u ∈ Icc 0 1 ∧ v < k * (1 - u^2)} =
      min 1 (Real.sqrt (1 - v / k)) := by
  have hEq : {u : ℝ | u ∈ Icc 0 1 ∧ v < k * (1 - u^2)} =
      {u : ℝ | u ∈ Icc 0 1 ∧ u^2 < 1 - v / k} := by
    ext u
    change _ ∧ v < k * (1 - u^2) ↔ _ ∧ u^2 < 1 - v / k
    have h : v < k * (1 - u^2) ↔ v / k < 1 - u^2 := by
      rw [div_lt_iff₀ hk, mul_comm]
    rw [h]
    constructor <;> rintro ⟨hu, hv⟩ <;> exact ⟨hu, by linarith⟩
  rw [hEq]
  let x := 1 - v / k
  change volume.real {u : ℝ | u ∈ Icc 0 1 ∧ u^2 < x} = min 1 (Real.sqrt x)
  by_cases hx : x ≤ 0
  · have hEmpty : {u : ℝ | u ∈ Icc 0 1 ∧ u^2 < x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun u hu => (hu.2.trans_le hx).not_ge (sq_nonneg u)
    rw [hEmpty]
    simp [Real.sqrt_eq_zero_of_nonpos hx]
  · have hx' : 0 < x := lt_of_not_ge hx
    let w := Real.sqrt x
    have hw : 0 < w := Real.sqrt_pos.mpr hx'
    have hInterval : {u : ℝ | u ∈ Icc 0 1 ∧ u^2 < x} = Icc 0 1 ∩ Iio w := by
      ext u
      change u ∈ Icc (0:ℝ) 1 ∧ u^2 < x ↔ u ∈ Icc (0:ℝ) 1 ∧ u < w
      constructor
      · rintro ⟨hu, hv⟩
        exact ⟨hu, (Real.lt_sqrt hu.1).mpr hv⟩
      · rintro ⟨hu, hv⟩
        exact ⟨hu, (Real.lt_sqrt hu.1).mp hv⟩
    rw [hInterval]
    change volume.real (Icc (0:ℝ) 1 ∩ Iio w) = min 1 w
    by_cases h : 1 < w
    · rw [inter_eq_left.mpr (fun _ hu => hu.2.trans_lt h), min_eq_left h.le]
      norm_num [Measure.real, Real.volume_Icc]
    · have hw1 : w ≤ 1 := le_of_not_gt h
      have hI : Icc (0:ℝ) 1 ∩ Iio w = Ico 0 w := by
        ext u
        exact ⟨fun hu => ⟨hu.1.1, hu.2⟩, fun hu => ⟨⟨hu.1, hu.2.le.trans hw1⟩, hu.2⟩⟩
      rw [hI, min_eq_right hw1]
      simp [Measure.real, Real.volume_Ico, hw.le]


private theorem exact_cutoff_slice_correction {a g C t d : ℝ} (hg : 0 < g) (ht : 0 < t) (hd : 0 < d)
    (hC : C ≠ 0) (hMargin : 4 * t^2 * d^2 * a ≤ g) :
    let U := √(g^2 + 4 * t^4 * (d * C)^2)
    let κ := 2 * C^2 / (U + g)
    let W := 4 * |C| / U
    let S := volume.real (quadraticSliceDisagreement (d^2 * a) g (d * C) t) / (t * d)
    S = W * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ -a < t^2 * κ * (1 - u^2)} +
      W * (√(1 - 2 * d^2 * max 0 a * t^2 / (U + g)) - 1) := by
  intro U κ W S
  have hU : 0 < U := Real.sqrt_pos.mpr (by positivity)
  have hUg : g ≤ U := by
    calc
      g = √(g^2) := (Real.sqrt_sq hg.le).symm
      _ ≤ U := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hDen : 0 < U + g := add_pos hU hg
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hT : 0 < t^2 * κ := by positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  rw [clipped_square_root_as_threshold_measure hT]
  by_cases ha : a ≤ 0
  · have hWidth : volume.real (quadraticSliceDisagreement (d^2 * a) g (d * C) t) =
        2 * √(4 * t^2 * (d * C)^2 + 2 * (d^2 * a) * (U + g)) / U := by
      rcases ha.eq_or_lt with h | h
      · simpa only [h, mul_zero, zero_mul, add_zero, Measure.real, U] using
          (zero_margin_slice_width (c := d * C) hg ht)
      · exact negative_slice_width (mul_neg_of_pos_of_neg (sq_pos_of_pos hd) h) hg ht
    have hR : 1 - (-a) / (t^2 * κ) ≤ 1 := sub_le_self _ (div_nonneg (neg_nonneg.mpr ha) hT.le)
    have hRoot : √(1 - (-a) / (t^2 * κ)) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one, by simpa using hR⟩
    have hFactor :
        4 * t^2 * (d * C)^2 + 2 * (d^2 * a) * (U + g) = (2 * t * d * C)^2 * (1 - (-a) / (t^2 * κ)) := by
      dsimp [κ]
      field_simp [hDen.ne', ht.ne', hC]
      ring
    have hS : S = W * √(1 - (-a) / (t^2 * κ)) := by
      change (volume.real (quadraticSliceDisagreement (d^2 * a) g (d * C) t)) / (t * d) = _
      rw [hWidth, hFactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * t * d)]
      dsimp [W]
      field_simp [ht.ne', hd.ne', hU.ne']
      ring
    rw [hS, min_eq_right hRoot, max_eq_left ha]
    simp
  · have ha' := lt_of_not_ge ha
    have hma : 0 < d^2 * a := by positivity
    have hFit : 4 * t^2 * (d^2 * a) ≤ g := by nlinarith only [hMargin]
    have hK : 0 ≤ g * (d^2 * a) + t^2 * (d * C)^2 - t^2 * (d^2 * a)^2 := by
      have hSmall : t^2 * (d^2 * a) ≤ g := by
        linarith only [hFit, mul_nonneg (sq_nonneg t) hma.le]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hSmall) hma.le,
        mul_nonneg (sq_nonneg t) (sq_nonneg (d * C))]
    have hB : t^2 * ((2 * g * (d^2 * a) + 4 * t^2 * (d * C)^2) / (g^2 + 4 * t^4 * (d * C)^2)) < 1 := by
      rw [← mul_div_assoc, div_lt_one (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hFit hg.le, sq_pos_of_pos hg]
    let q := 2 * (d^2 * a) * t^2 / (U + g)
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hq' : q ≤ 1 := by
      apply (div_le_iff₀ hDen).mpr
      nlinarith only [hFit, hUg, hg]
    have hR : 0 ≤ 1 - q := sub_nonneg.mpr hq'
    have hWidth := explicit_width hma hg ht hK hB hR
    have hS : S = W * √(1 - q) := by
      change (volume.real (quadraticSliceDisagreement (d^2 * a) g (d * C) t)) / (t * d) = _
      rw [← div_div]
      change ((volume (quadraticSliceDisagreement (d^2 * a) g (d * C) t)).toReal / t) / d = _
      change (volume (quadraticSliceDisagreement (d^2 * a) g (d * C) t)).toReal / t =
        4 * |d * C| / U * √(1 - q) at hWidth
      rw [hWidth, abs_mul, abs_of_pos hd]
      dsimp only [W]
      field_simp [hd.ne', hU.ne'] <;> ring
    have hClip : 1 ≤ √(1 - (-a) / (t^2 * κ)) := by
      apply (Real.le_sqrt zero_le_one _).mpr
      · nlinarith only [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha'.le) hT.le]
      · exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha'.le) hT.le).trans zero_le_one)
    rw [hS, min_eq_left hClip, max_eq_right ha'.le]
    change W * √(1 - q) = W * 1 + W * (√(1 - 2 * d^2 * a * t^2 / (U + g)) - 1)
    rw [show 2 * d^2 * a * t^2 / (U + g) = q by dsimp [q]; ring]
    ring

/-- The correction above the angular transition has a secant bound across
the transition, including cutoffs on opposite sides of it. -/
private theorem angular_correction_secant {c x y : ℝ} (hc : 0 ≤ c)
    (hx : c * max x 0 ≤ 1 / 2) (hy : c * max y 0 ≤ 1 / 2) :
    |√(1 - c * max y 0) - √(1 - c * max x 0)| ≤ c * |y - x| := by
  let a := 1 - c * max y 0
  let b := 1 - c * max x 0
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith only [hy]
  have hb : 1 / 2 ≤ b := by dsimp [b]; linarith only [hx]
  have hOne : (1 : ℝ) ≤ √a + √b := by
    have hHalfA : (1 / 2 : ℝ) ≤ √a := by
      apply Real.le_sqrt_of_sq_le
      linarith only [ha]
    have hHalfB : (1 / 2 : ℝ) ≤ √b := by
      apply Real.le_sqrt_of_sq_le
      linarith only [hb]
    linarith only [hHalfA, hHalfB]
  change |√a - √b| ≤ c * |y - x|
  have hProd : (√a - √b) * (√a + √b) = a - b := by
    rw [show (√a - √b) * (√a + √b) = (√a)^2 - (√b)^2 by ring,
      sq_sqrt (by linarith only [ha]), sq_sqrt (by linarith only [hb])]
  calc
    |√a - √b| ≤ |√a - √b| * (√a + √b) :=
      le_mul_of_one_le_right (abs_nonneg _) hOne
    _ = |a - b| := by rw [← hProd, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √a + √b)]
    _ = c * |max y 0 - max x 0| := by
      rw [show a - b = -(c * (max y 0 - max x 0)) by dsimp [a, b]; ring,
        abs_neg, abs_mul, abs_of_nonneg hc]
    _ ≤ c * |y - x| :=
      mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs y x 0) hc

private theorem cutoff_slice_secant_bound {a₁ a₂ g C t d : ℝ}
    (hg : 0 < g) (ht : 0 < t) (hd : 0 < d) (hC : C ≠ 0)
    (h₁ : 4 * t^2 * d^2 * a₁ ≤ g) (h₂ : 4 * t^2 * d^2 * a₂ ≤ g) :
    let U := √(g^2 + 4 * t^4 * (d * C)^2)
    let κ := 2 * C^2 / (U + g)
    let W := 4 * |C| / U
    let α := 2 * d^2 * t^2 / (U + g)
    let S (a : ℝ) := volume.real (quadraticSliceDisagreement (d^2 * a) g (d * C) t) / (t * d)
    let M (a : ℝ) := volume.real {u : ℝ | u ∈ Icc 0 1 ∧ -a < t^2 * κ * (1 - u^2)}
    |(S a₂ - S a₁) - W * (M a₂ - M a₁)| ≤ W * α * |a₂ - a₁| := by
  intro U κ W α S M
  have hU : g ≤ U := by
    calc
      g = √(g^2) := (Real.sqrt_sq hg.le).symm
      _ ≤ U := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hDen : 0 < U + g := by linarith only [hg, hU]
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hFit {a : ℝ} (ha : 4 * t^2 * d^2 * a ≤ g) : α * max a 0 ≤ 1 / 2 := by
    by_cases h : a ≤ 0
    · rw [max_eq_right h, mul_zero]
      norm_num
    · rw [max_eq_left (le_of_not_ge h)]
      dsimp [α]
      rw [div_mul_eq_mul_div, div_le_iff₀ hDen]
      nlinarith only [ha, hU, hg]
  have hEq (a : ℝ) (ha : 4 * t^2 * d^2 * a ≤ g) :
      S a = W * M a + W * (√(1 - α * max a 0) - 1) := by
    rw [show α * max a 0 = 2 * d^2 * max 0 a * t^2 / (U + g) by
      dsimp [α]; rw [max_comm a 0]; ring]
    exact exact_cutoff_slice_correction hg ht hd hC ha
  rw [hEq a₂ h₂, hEq a₁ h₁]
  rw [show W * M a₂ + W * (√(1 - α * max a₂ 0) - 1) -
      (W * M a₁ + W * (√(1 - α * max a₁ 0) - 1)) - W * (M a₂ - M a₁) =
      W * (√(1 - α * max a₂ 0) - √(1 - α * max a₁ 0)) by ring,
    abs_mul, abs_of_nonneg hW, mul_assoc]
  exact mul_le_mul_of_nonneg_left (angular_correction_secant hα (hFit h₁) (hFit h₂)) hW


private theorem cutoff_slice_distribution {a g C t d : ℝ} (hg : 0 < g) (ht : 0 < t) (hd : 0 < d)
    (hC : C ≠ 0) (hMargin : 4 * t^2 * d^2 * a ≤ g) :
    let U := √(g^2 + 4 * t^4 * (d * C)^2)
    let κ := 2 * C^2 / (U + g)
    let W := 4 * |C| / U
    let S := volume.real (quadraticSliceDisagreement (d^2 * a) g (d * C) t) / (t * d)
    |S - W * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ -a < t^2 * κ * (1 - u^2)}| ≤
      W * (2 * d^2 * max 0 a * t^2 / (U + g)) := by
  intro U κ W S
  let p := 2 * d^2 * max 0 a * t^2 / (U + g)
  have hU : g ≤ U := by
    calc
      _ = √(g^2) := (Real.sqrt_sq hg.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hDen : 0 < U + g := by linarith only [hg, hU]
  have hP : 0 ≤ p := by dsimp [p]; positivity
  have hP₁ : p ≤ 1 := by
    dsimp [p]
    rw [div_le_iff₀ hDen]
    by_cases ha : a ≤ 0
    · simp only [max_eq_left ha, mul_zero, zero_mul, one_mul]
      exact hDen.le
    · rw [max_eq_right (le_of_not_ge ha), one_mul]
      nlinarith only [hMargin, hU, hg]
  have hSq := Real.sq_sqrt (sub_nonneg.mpr hP₁)
  have hTop : √(1 - p) ≤ 1 := (Real.sqrt_le_iff).mpr ⟨zero_le_one, by linarith only [hP]⟩
  have hLow : 1 - p ≤ √(1 - p) := by
    nlinarith only [hSq, mul_nonneg (Real.sqrt_nonneg (1 - p)) (sub_nonneg.mpr hTop)]
  have hEq : S = W * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ -a < t^2 * κ * (1 - u^2)} +
      W * (√(1 - p) - 1) := exact_cutoff_slice_correction hg ht hd hC hMargin
  rw [hEq, add_sub_cancel_left, abs_mul, abs_of_nonneg (show 0 ≤ W by dsimp [W]; positivity)]
  exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (sub_nonpos.mpr hTop)]; linarith only [hLow])
    (by dsimp [W]; positivity)

theorem actual_cutoff_slice_threshold
    {rho w t d b : ℝ} {x z : ℝ × ℝ}
    (hRho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0)
    (ht : 0 < t) (hd : 0 < d)
    (hCap : capAt rho (t, w) ∈ Ioo 0 1) (hDen : 0 < 1 - t * w)
    (hx₀ : 0 < x.1) (hz₀ : 0 < z.1)
    (hx : depths (t, x) ∈ depthTriangle 1) (hz : depths (t, z) ∈ depthTriangle 1)
    (hxSep : 0 < capSep rho (t, w, x)) (hzSep : 0 < capSep rho (t, w, z)) :
    let dir := movingJointDirection rho (capAt rho (t, w)) w (t, x)
    contactHessian rho (t, w) (depths (t, x), dir) = contactInfimum rho (t, w) →
    let energy := normalizedReferenceExcess rho w (t, x, z) / d^2
    let g := rotatedSeparation rho w (t, x, z)
    let C := scaledRotatedMixed rho w (t, x, z) / d
    let U := √(g^2 + 4 * t^4 * (d * C)^2)
    let κ := 2 * C^2 / (U + g)
    let W := 4 * |C| / U
    let S := volume.real (Prod.mk z ⁻¹' branchDisagreementEvent rho w (d^2 * b) dir t) / (t * d)
    0 < g → 4 * t^2 * d^2 * (b - energy) ≤ g →
    |S - W * volume.real {u : ℝ | u ∈ Icc 0 1 ∧ energy - t^2 * κ * (1 - u^2) < b}| ≤
      W * (2 * d^2 * max 0 (b - energy) * t^2 / (U + g)) := by
  intro dir hOpt energy g C U κ W S hg hMargin
  have hSlice := raw_slice_matches_quadratic (ε := d^2 * b) hRho hRoot ht hCap hDen
    hx₀ hz₀ hx hz hxSep hzSep
  dsimp only at hSlice
  rw [hOpt] at hSlice
  change Prod.mk z ⁻¹' branchDisagreementEvent rho w (d^2 * b) dir t =
    quadraticSliceDisagreement (d^2 * b - normalizedReferenceExcess rho w (t, x, z))
      g (scaledRotatedMixed rho w (t, x, z)) t at hSlice
  have hC : d * C = scaledRotatedMixed rho w (t, x, z) := by
    dsimp [C]
    field_simp [hd.ne']
  have hE : d^2 * (b - energy) = d^2 * b - normalizedReferenceExcess rho w (t, x, z) := by
    dsimp [energy]
    field_simp [hd.ne']
  have hSet :
      {u : ℝ | u ∈ Icc 0 1 ∧ energy - t^2 * κ * (1 - u^2) < b} =
      {u : ℝ | u ∈ Icc 0 1 ∧ -(b - energy) < t^2 * κ * (1 - u^2)} := by
    ext u
    simp only [mem_ofPred_eq]
    apply and_congr_right
    intro _
    constructor <;> intro h <;> linarith only [h]
  dsimp only [S]
  rw [hSlice, ← hC, ← hE, hSet]
  by_cases hZero : C = 0
  · have hw : W = 0 := by simp [W, hZero]
    have hEmpty : quadraticSliceDisagreement (d^2 * (b - energy)) g (d * C) t = ∅ := by
      simp [hZero, quadraticSliceDisagreement]
    simp [hw, hEmpty]
  · exact cutoff_slice_distribution hg ht hd hZero hMargin

theorem actual_cutoff_slice_secant
    {rho w t d b₁ b₂ : ℝ} {x z : ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (ht : 0 < t) (hd : 0 < d)
    (hCap : capAt rho (t, w) ∈ Ioo 0 1)
    (hx₀ : 0 < x.1) (hz₀ : 0 < z.1)
    (hx : depths (t, x) ∈ depthTriangle 1) (hz : depths (t, z) ∈ depthTriangle 1)
    (hxSep : 0 < capSep rho (t, w, x)) (hzSep : 0 < capSep rho (t, w, z)) :
    let dir := movingJointDirection rho (capAt rho (t, w)) w (t, x)
    contactHessian rho (t, w) (depths (t, x), dir) = contactInfimum rho (t, w) →
    let energy := normalizedReferenceExcess rho w (t, x, z) / d^2
    let g := rotatedSeparation rho w (t, x, z)
    let C := scaledRotatedMixed rho w (t, x, z) / d
    let U := √(g^2 + 4 * t^4 * (d * C)^2)
    let κ := 2 * C^2 / (U + g)
    let W := 4 * |C| / U
    let S (b : ℝ) := volume.real (Prod.mk z ⁻¹' branchDisagreementEvent rho w (d^2 * b) dir t) / (t * d)
    let M (b : ℝ) := volume.real {u : ℝ | u ∈ Icc 0 1 ∧ energy - t^2 * κ * (1 - u^2) < b}
    0 < g → 4 * t^2 * d^2 * (b₁ - energy) ≤ g → 4 * t^2 * d^2 * (b₂ - energy) ≤ g →
    |(S b₂ - S b₁) - W * (M b₂ - M b₁)| ≤ W * (2 * d^2 * t^2 / (U + g)) * |b₂ - b₁| := by
  intro dir hOpt energy g C U κ W S M hg hMargin₁ hMargin₂
  have hRho := (radial_threshold_data hRoot).1
  have hDen : 0 < 1 - t * w := (div_pos_iff_of_pos_left hRho.1).mp hCap.1
  have hC : d * C = scaledRotatedMixed rho w (t, x, z) := by
    dsimp [C]
    field_simp [hd.ne']
  have hSlice (b : ℝ) :
      S b = volume.real (quadraticSliceDisagreement (d^2 * (b - energy)) g (d * C) t) / (t * d) := by
    have h := raw_slice_matches_quadratic (ε := d^2 * b) hRho hRoot ht hCap hDen
      hx₀ hz₀ hx hz hxSep hzSep
    dsimp only at h
    rw [hOpt] at h
    change Prod.mk z ⁻¹' branchDisagreementEvent rho w (d^2 * b) dir t =
      quadraticSliceDisagreement (d^2 * b - normalizedReferenceExcess rho w (t, x, z))
        g (scaledRotatedMixed rho w (t, x, z)) t at h
    have hE : d^2 * (b - energy) = d^2 * b - normalizedReferenceExcess rho w (t, x, z) := by
      dsimp [energy]
      field_simp [hd.ne']
    dsimp only [S]
    rw [h, hC, hE]
  have hMeasure (b : ℝ) :
      M b = volume.real {u : ℝ | u ∈ Icc 0 1 ∧ -(b - energy) < t^2 * κ * (1 - u^2)} := by
    dsimp only [M]
    apply congrArg volume.real
    ext u
    simp only [mem_ofPred_eq]
    apply and_congr_right
    intro _
    constructor <;> intro h <;> linarith only [h]
  rw [hSlice b₂, hSlice b₁, hMeasure b₂, hMeasure b₁]
  by_cases hC₀ : C = 0
  · simp [hC₀, W, quadraticSliceDisagreement]
  · rw [show b₂ - b₁ = (b₂ - energy) - (b₁ - energy) by ring]
    exact cutoff_slice_secant_bound hg ht hd hC₀ hMargin₁ hMargin₂


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.AngularSlice
