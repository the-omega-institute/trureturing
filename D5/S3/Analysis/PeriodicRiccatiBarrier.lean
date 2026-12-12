/- GID: D5/S3/Analysis/PeriodicRiccatiBarrier
   generality: G
   mirror-B: D5/B/S3/Analysis/PeriodicRiccatiBarrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A strict weighted Riccati gap confines absolutely continuous periodic profiles. -/

module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
Omega original.

A positive-period absolutely continuous profile subject to a weighted Riccati
inequality has a quantitative positive range, in either orientation.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace D5.S3.Analysis.PeriodicRiccatiBarrier

/-- A weighted profile, upper bounds and the strict positive gap. -/
structure Problem where
  period : ℝ
  Smax : ℝ
  ymax : ℝ
  gap : ℝ
  orientation : ℝ
  scale : ℝ → ℝ
  coefficient : ℝ → ℝ
  profile : ℝ → ℝ

private theorem extremum_gap (m : ℝ → ℝ) (p : Problem)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval m a b)
    (hS : 0 < p.Smax) (hy : ∀ᵐ x, 0 < p.coefficient x ∧ p.coefficient x ≤ p.ymax)
    (hs : ∀ᵐ x, 0 < p.scale x ∧ p.scale x ≤ p.Smax)
    (hor : p.orientation = 1 ∨ p.orientation = -1)
    (hrow : ∀ᵐ x, p.gap ≤ (2 * p.coefficient x - m x) * m x -
      2 * p.scale x * p.orientation * deriv m x)
    {x : ℝ} (hext : (∀ r, m x ≤ m r) ∨ (∀ r, m r ≤ m x)) :
    p.gap ≤ 2 * p.ymax * max (m x) 0 - m x ^ 2 := by
  let F (u : ℝ) := 2 * p.ymax * max u 0 - u ^ 2
  have hc : Continuous m := by
    rw [continuous_iff_continuousAt]
    intro r
    have hf := (hac (r-1) (r+1)).continuousOn
    rw [uIcc_of_le (by linarith)] at hf
    exact (hf r (by constructor <;> linarith)).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hF : Continuous F := by unfold F; fun_prop
  by_contra! hbad
  change F (m x) < p.gap at hbad
  let delta := (p.gap - F (m x)) / 2
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hlocal : ∀ᶠ r in 𝓝 x, F (m r) < p.gap - delta :=
    (hF.comp hc).continuousAt.eventually_lt continuousAt_const (by dsimp [delta]; linarith)
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  have hsmall (r : ℝ) (hr : r ∈ Icc (x-d/2) (x+d/2)) :
      F (m r) < p.gap - delta := by
    apply hball
    rw [dist_eq_norm, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let k := delta / (2 * p.Smax)
  have hk : 0 < k := div_pos hdelta (by positivity)
  have hder : ∀ᵐ r, r ∈ Icc (x-d/2) (x+d/2) →
      p.orientation * deriv m r ≤ -k := by
    filter_upwards [hy, hs, hrow] with r hyr hsr hrr hr
    have hprod : (2 * p.coefficient r - m r) * m r ≤ F (m r) := by
      rcases le_total 0 (m r) with hm | hm
      · simp only [F, max_eq_left hm]
        nlinarith [mul_nonneg (sub_nonneg.mpr hyr.2) hm]
      · simp only [F, max_eq_right hm, mul_zero, zero_sub]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hyr.1.le hm]
    have hbound : 2 * p.scale r * (p.orientation * deriv m r) ≤ -delta := by
      nlinarith [hprod, hsmall r hr, hrr]
    have hnegative : p.orientation * deriv m r ≤ 0 := by
      by_contra! hh
      nlinarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hsr.1) hh]
    have hweighted := mul_le_mul_of_nonpos_right hsr.2 hnegative
    dsimp [k]
    -- The upper scale bound gives a constant strictly negative derivative bound.
    have hmax : 2 * p.Smax * (p.orientation * deriv m r) ≤ -delta := by linarith
    rw [← neg_div]
    exact (le_div_iff₀ (show 0 < 2 * p.Smax by positivity)).2
      (by nlinarith [hmax])
  have hdecrease (a b : ℝ) (hab : a < b)
      (ha : x-d/2 ≤ a) (hb : b ≤ x+d/2) :
      p.orientation * (m b - m a) ≤ -k * (b-a) := by
    have hAc := hac a b
    have hI : IntervalIntegrable (fun r => p.orientation * deriv m r) volume a b :=
      hAc.intervalIntegrable_deriv.const_mul _
    have hmono : (fun r => p.orientation * deriv m r) ≤ᵐ[volume.restrict (Icc a b)] fun _ => -k := by
      apply (ae_restrict_iff' measurableSet_Icc).2
      filter_upwards [hder] with r hr hmem
      exact hr ⟨ha.trans hmem.1, hmem.2.trans hb⟩
    have hres := intervalIntegral.integral_mono_ae_restrict hab.le hI
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -k) volume a b) hmono
    rw [intervalIntegral.integral_const_mul, hAc.integral_deriv_eq_sub,
      intervalIntegral.integral_const, smul_eq_mul] at hres
    linarith
  rcases hext with hmin | hmax
  · rcases hor with ho | ho
    · have hh := hdecrease x (x+d/2) (by linarith) (by linarith) (by rfl)
      rw [ho, one_mul] at hh
      nlinarith [hmin (x+d/2), mul_pos hk (show 0 < d/2 by positivity)]
    · have hh := hdecrease (x-d/2) x (by linarith) (by rfl) (by linarith)
      rw [ho, neg_one_mul] at hh
      nlinarith [hmin (x-d/2), mul_pos hk (show 0 < d/2 by positivity)]
  · rcases hor with ho | ho
    · have hh := hdecrease (x-d/2) x (by linarith) (by rfl) (by linarith)
      rw [ho, one_mul] at hh
      nlinarith [hmax (x-d/2), mul_pos hk (show 0 < d/2 by positivity)]
    · have hh := hdecrease x (x+d/2) (by linarith) (by linarith) (by rfl)
      rw [ho, neg_one_mul] at hh
      nlinarith [hmax (x+d/2), mul_pos hk (show 0 < d/2 by positivity)]

/-- Both orientations of the a.e. weighted Riccati inequality confine the entire
periodic profile to the indicated positive interval. -/
theorem positive_range (p : Problem) :
    let observe := p.profile
    0 < p.period →
    0 < p.gap →
    (p.orientation = 1 ∨ p.orientation = -1) →
    (∀ a b, AbsolutelyContinuousOnInterval p.profile a b) →
    Function.Periodic p.profile p.period →
    (∀ᵐ x, 0 < p.coefficient x ∧ p.coefficient x ≤ p.ymax) →
    (∀ᵐ x, 0 < p.scale x ∧ p.scale x ≤ p.Smax) →
    (∀ᵐ x, p.gap ≤ (2 * p.coefficient x - p.profile x) * p.profile x -
      2 * p.scale x * p.orientation * deriv p.profile x) →
    p.gap ≤ p.ymax^2 ∧
    0 < p.ymax - Real.sqrt (p.ymax^2 - p.gap) ∧
    ∀ x, p.ymax - Real.sqrt (p.ymax^2 - p.gap) ≤ observe x ∧
      observe x ≤ p.ymax + Real.sqrt (p.ymax^2 - p.gap) ∧
      observe x ^ 2 - 2 * p.ymax * observe x + p.gap ≤ 0 := by
  dsimp only
  intro hperiod hgap hor hac hper hy hs hrow
  let m := p.profile
  have hY : 0 < p.ymax := by
    obtain ⟨_, hz⟩ := hy.exists
    exact hz.1.trans_le hz.2
  have hS : 0 < p.Smax := by
    obtain ⟨_, hz⟩ := hs.exists
    exact hz.1.trans_le hz.2
  have hc := (hac 0 p.period).continuousOn
  rw [uIcc_of_le hperiod.le] at hc
  obtain ⟨xmin, hxmin, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hperiod.le) hc
  obtain ⟨xmax, hxmax, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hperiod.le) hc
  have hmin_all (x : ℝ) : m xmin ≤ m x := by
    obtain ⟨r, hr, heq⟩ := hper.exists_mem_Ico₀ hperiod x
    change m x = m r at heq
    rw [heq]
    exact hmin ⟨hr.1, hr.2.le⟩
  have hmax_all (x : ℝ) : m x ≤ m xmax := by
    obtain ⟨r, hr, heq⟩ := hper.exists_mem_Ico₀ hperiod x
    change m x = m r at heq
    rw [heq]
    exact hmax ⟨hr.1, hr.2.le⟩
  have hLower := extremum_gap m p hac hS hy hs hor hrow (Or.inl hmin_all)
  have hUpper := extremum_gap m p hac hS hy hs hor hrow (Or.inr hmax_all)
  have hpos : 0 < m xmin := by
    by_contra! hn
    rw [max_eq_right hn, mul_zero, zero_sub] at hLower
    nlinarith [sq_nonneg (m xmin)]
  rw [max_eq_left hpos.le] at hLower
  rw [max_eq_left (hpos.le.trans (hmin_all xmax))] at hUpper
  have hpoly (r : ℝ) (hr : p.gap ≤ 2 * p.ymax * r - r^2) :
      (r-p.ymax)^2 ≤ p.ymax^2-p.gap := by nlinarith
  have h1 := hpoly _ hLower
  have h2 := hpoly _ hUpper
  have hg : p.gap ≤ p.ymax^2 := by nlinarith [sq_nonneg (m xmin-p.ymax)]
  have hroot : Real.sqrt (p.ymax^2 - p.gap) < p.ymax :=
    (Real.sqrt_lt' hY).2 (by linarith)
  refine ⟨hg, sub_pos.mpr hroot, fun x => ?_⟩
  have hleft : p.ymax - Real.sqrt (p.ymax^2-p.gap) ≤ m x := by
    have hr := (abs_le.mp (Real.abs_le_sqrt h1)).1
    linarith [hmin_all x]
  have hright : m x ≤ p.ymax + Real.sqrt (p.ymax^2-p.gap) := by
    have hr := (abs_le.mp (Real.abs_le_sqrt h2)).2
    linarith [hmax_all x]
  refine ⟨hleft, hright, ?_⟩
  have habs : |m x - p.ymax| ≤ Real.sqrt (p.ymax^2-p.gap) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).2 habs
  rw [sq_abs, Real.sq_sqrt (sub_nonneg.mpr hg)] at hsq
  change m x ^ 2 - 2 * p.ymax * m x + p.gap ≤ 0
  nlinarith

end D5.S3.Analysis.PeriodicRiccatiBarrier
