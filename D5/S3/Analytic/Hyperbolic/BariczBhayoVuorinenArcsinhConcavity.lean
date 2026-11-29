/- GID: D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity
   generality: G
   mirror-B: D5/B/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.claim; result=D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.result; claim=D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhConcavity.claim
   digest: Two-sided integral bounds reverse midpoint concavity for generalized arcsinh. -/

import OmegaBuild.Commands
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

compile_only_with_mathlib

noncomputable section

namespace D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhConcavity

open MeasureTheory Set

/-- The generalized inverse hyperbolic sine in the journal's Conjecture 2.4. -/
def arcsinh (p x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.rpow (1 + Real.rpow t p) (-1 / p)

/-- The strict concavity sentence of Filomat Conjecture 2.4. -/
def claim : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 →
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (fun p => arcsinh p x)

private lemma integral_bounds {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    min x 1 * (2 : ℝ) ^ (-1 / p) ≤ arcsinh p x ∧
    arcsinh p x ≤ 2 * Real.sqrt x * (2 : ℝ) ^ (-1 / p) := by
  let f : ℝ → ℝ := fun t => (1 + t ^ p) ^ (-1 / p)
  let c : ℝ := (2 : ℝ) ^ (-1 / p)
  have he : -1 / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le
  have hpos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + t ^ p :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg ht _)
  have hfi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    have hb : Continuous (fun t : ℝ => 1 + t ^ p) :=
      continuous_const.add (continuous_id.rpow_const fun _ => Or.inr hp.le)
    exact hb.continuousOn.rpow_const fun t ht => Or.inl (hpos (ha.trans ht.1)).ne'
  change min x 1 * c ≤ (∫ t in (0 : ℝ)..x, f t) ∧
    (∫ t in (0 : ℝ)..x, f t) ≤ 2 * Real.sqrt x * c
  constructor
  · let m : ℝ := min x 1
    have hm : 0 ≤ m := le_min hx.le zero_le_one
    have hmx : m ≤ x := min_le_left _ _
    have hmono := intervalIntegral.integral_mono_on (f := fun _ => c) (g := f) hm
      (continuous_const.intervalIntegrable 0 m) (hfi le_rfl hm) fun t ht => by
        have ht1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
        have hbase : 1 + t ^ p ≤ 2 := by
          linarith [Real.rpow_le_one ht.1 ht1 hp.le]
        exact Real.rpow_le_rpow_of_nonpos (hpos ht.1) hbase he
    have hrest : 0 ≤ ∫ t in m..x, f t :=
      intervalIntegral.integral_nonneg hmx fun t ht =>
        Real.rpow_nonneg (hpos (hm.trans ht.1)).le _
    calc
      m * c = ∫ _ in (0 : ℝ)..m, c := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ ∫ t in (0 : ℝ)..m, f t := hmono
      _ ≤ (∫ t in (0 : ℝ)..m, f t) + ∫ t in m..x, f t :=
        le_add_of_nonneg_right hrest
      _ = ∫ t in (0 : ℝ)..x, f t :=
        intervalIntegral.integral_add_adjacent_intervals (hfi le_rfl hm) (hfi hm hmx)
  · have hpow : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 x :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    calc
      (∫ t in (0 : ℝ)..x, f t) ≤ ∫ t in (0 : ℝ)..x, c * t ^ (-1 / 2 : ℝ) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hx.le (hfi le_rfl hx.le)
          (hpow.const_mul c)
        intro t ht
        have hsquare : (t ^ (p / 2)) ^ (2 : ℕ) = t ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
          congr 1
          push_cast
          ring
        have hbase : 2 * t ^ (p / 2) ≤ 1 + t ^ p := by
          nlinarith [sq_nonneg (t ^ (p / 2) - 1)]
        calc
          f t ≤ (2 * t ^ (p / 2)) ^ (-1 / p) :=
            Real.rpow_le_rpow_of_nonpos
              (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht.1 _)) hbase he
          _ = c * t ^ (-1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg ht.1.le _),
              ← Real.rpow_mul ht.1.le]
            congr 2
            field_simp
      _ = 2 * Real.sqrt x * c := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
          Real.sqrt_eq_rpow]
        norm_num [Real.zero_rpow]
        ring

private lemma midpoint_gap_bound {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    min x 1 / 2 * (2 : ℝ) ^ (-1 / b) - 2 * Real.sqrt x * (2 : ℝ) ^ (-1 / ((a + b) / 2)) ≤
      (arcsinh a x + arcsinh b x) / 2 - arcsinh ((a + b) / 2) x := by
  have hleft := (integral_bounds ha hx).1
  have hnonneg : 0 ≤ min x 1 * (2 : ℝ) ^ (-1 / a) := by positivity
  have hright := (integral_bounds hb hx).1
  have hmid := (integral_bounds (by positivity : 0 < (a + b) / 2) hx).2
  linarith

private lemma rational_gap :
    (1 / 4096 : ℝ) ≤
      (arcsinh (1 / 24) (1 / 4) + arcsinh (1 / 8) (1 / 4)) / 2 -
        arcsinh (1 / 12) (1 / 4) := by
  have hbound := midpoint_gap_bound (x := 1 / 4) (a := 1 / 24) (b := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt, min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1),
    show ((1 / 24 : ℝ) + 1 / 8) / 2 = 1 / 12 by norm_num,
    show (-1 : ℝ) / (1 / 8) = -(8 : ℕ) by norm_num,
    show (-1 : ℝ) / (1 / 12) = -(12 : ℕ) by norm_num,
    Real.rpow_neg_natCast, Real.rpow_neg_natCast] at hbound
  norm_num at hbound
  linarith

theorem result : ¬ claim := by
  intro hclaim
  have hconc := (hclaim (1 / 4) (by norm_num) (by norm_num)).concaveOn
  have hjensen := hconc.2
  have hmid := hjensen (x := (1 / 24 : ℝ)) (by norm_num : (1 / 24 : ℝ) ∈ Ioi 0)
    (y := (1 / 8 : ℝ)) (by norm_num : (1 / 8 : ℝ) ∈ Ioi 0)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at hmid
  linarith [rational_gap]

end D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhConcavity
