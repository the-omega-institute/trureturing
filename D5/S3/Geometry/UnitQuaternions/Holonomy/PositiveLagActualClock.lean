/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagActualClock
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagActualClock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A strict three-lag condition bound for the actual width-one zero clock. -/

import D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.ActualPoissonClockPeriods

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagFrameDesign
open D5.S3.Weil.Mertens.IntegratedExplicit
open PoissonTrace.ActualPoissonClockPeriods PoissonTrace.ActualPoissonWidth
open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagActualClock

noncomputable def visibility (s : ℝ) : ℝ := actualTrace 1 s / actualTrace 1 0

noncomputable def threeLag (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 3, triangle 3 k * visibility ((k+1 : ℕ)*s)

theorem actual_width_one_three_lag_bound (s : ℝ) (hs : s ≠ 0) :
    condition (threeLag s) < (9 : WithTop ℝ) := by
  have pos (i : ℕ) : 0 < actualWeight 1 i := by unfold actualWeight; positivity
  have sum : Summable (actualWeight 1) := by
    have base := actualBase_summable fun t => Complex.hasSum_ofReal.mp
      (ActualKernelGlobalStrictPositivity.actual_cosine_hasSum _root_.riemannHypothesis t)
    apply base.of_nonneg_of_le (fun i => (pos i).le)
    intro i
    unfold actualWeight baseWeight
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  let M := ∑' j, actualWeight 1 j
  have Mpos : 0 < M := (pos 0).trans_le (sum.le_tsum 0 (fun i _ => (pos i).le))
  let mass := fun i : ℕ => actualWeight 1 i / M
  have hm : Summable mass := sum.div_const M
  have hmpos (i : ℕ) : 0 < mass i := div_pos (pos i) Mpos
  have htotal : ∑' j, mass j = 1 := by
    unfold mass
    rw [tsum_div_const, div_self Mpos.ne']
  have lag (t : ℝ) : visibility t =
      ∑' j, mass j * Real.cos (actualFrequency j * t) :=
    actualTrace_normalized_eq_spectral 1 t
  have point : ∃ j, Real.cos (((3+1 : ℕ):ℝ)*(actualFrequency j * s)) ≠ 1 := by
    by_contra! all
    have exactOne : visibility (4*s) = 1 := by
      rw [lag, ← htotal]
      apply tsum_congr
      intro j
      rw [show actualFrequency j * (4*s) = (((3+1 : ℕ):ℝ)*(actualFrequency j*s)) by norm_num; ring,
        all j, mul_one]
    have strict := actualTrace_strict_visibility (η := 1) (s := 4*s) (by norm_num)
      (mul_ne_zero (by norm_num) hs)
    change |visibility (4*s)| < 1 at strict
    rw [exactOne, abs_one] at strict
    exact (lt_irrefl 1 strict)
  have lower : -(1/3 : ℝ) < threeLag s := by
    unfold threeLag
    simp_rw [lag]
    exact weighted_floor_strict 3 (by decide) actualFrequency mass hm hmpos htotal s point
  have upper : threeLag s ≤ 1 := by
    unfold threeLag
    calc
      _ ≤ ∑ k ∈ Finset.range 3, triangle 3 k := by
        apply Finset.sum_le_sum
        intro k hk
        have nonzero : ((k+1 : ℕ):ℝ)*s ≠ 0 := mul_ne_zero (by positivity) hs
        have a := actualTrace_strict_visibility (η := 1) (by norm_num) nonzero
        change |visibility ((k+1 : ℕ)*s)| < 1 at a
        exact (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans a.le)
          (triangle_nonnegative 3 k (Finset.mem_range.mp hk))).trans_eq (mul_one _)
      _ = 1 := triangle_normalized (by decide)
  have half : -(1/2 : ℝ) < threeLag s := by linarith
  rw [condition_eq half upper]
  change (↑(((1 + 2 * threeLag s) / 3)⁻¹ : ℝ) : WithTop ℝ) < ↑(9 : ℝ)
  rw [WithTop.coe_lt_coe]
  exact (inv_lt_comm₀ (by linarith : 0 < (1 + 2 * threeLag s) / 3)
    (by norm_num : 0 < (9 : ℝ))).2 (by norm_num; linarith)

end D5.S3.Geometry.UnitQuaternions.Holonomy.PositiveLagActualClock
