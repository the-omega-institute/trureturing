/- GID: D5/S3/Analytic/GoldenTomography/ThreeClockOffsetBounds
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/ThreeClockOffsetBounds
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Three positive exterior pole readings bound the unknown visible offset. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

compile_only_with_mathlib

namespace D5.S3.Analytic.GoldenTomography.ThreeClockOffsetBounds

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

private theorem reading_eq_quadratic {ι : Type*} [Fintype ι] (t w : ι → ℝ)
    {x y z : ℝ} (hx : ∀ i, x - t i ≠ 0) (hy : ∀ i, y - t i ≠ 0)
    (hz : ∀ i, z - t i ≠ 0) :
    let c := fun i => w i / ((x - t i) * (y - t i) * (z - t i))
    ∑ i, w i / (x - t i) =
      y * z * (∑ i, c i) - (y + z) * (∑ i, c i * t i) + (∑ i, c i * t i ^ 2) := by
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hx i, hy i, hz i]
  <;> ring

/-- Matching a single pole at three ordered exterior clocks fixes the mass and first moment
after reweighting each residue by its three clock distances. The fitted offset exceeds
the true offset by the reweighted variance. The certified pole interval bounds that variance. -/
theorem visible_offset_bounds_of_three_clock_fit {ι : Type*} [Fintype ι]
    (t w : ι → ℝ) {L U x y z A Afit p r : ℝ}
    (hUx : U < x) (hxy : x < y) (hyz : y < z) (hpx : p < x)
    (ht : ∀ i, L ≤ t i ∧ t i ≤ U) (hw : ∀ i, 0 ≤ w i)
    (hfit : ∀ k : ℝ, k = x ∨ k = y ∨ k = z →
      A + (∑ i, w i / (k - t i)) = Afit + r / (k - p)) :
    let W := r / ((x - p) * (y - p) * (z - p))
    Afit - W * (p - L) * (U - p) ≤ A ∧ A ≤ Afit := by
  dsimp only
  let d := fun a b c q : ℝ => (a - q) * (b - q) * (c - q)
  let c := fun i => w i / d x y z (t i)
  let m₀ := ∑ i, c i
  let m₁ := ∑ i, c i * t i
  let m₂ := ∑ i, c i * t i ^ 2
  let W := r / d x y z p
  change Afit - W * (p - L) * (U - p) ≤ A ∧ A ≤ Afit
  have exterior : ∀ k : ℝ, x ≤ k → ∀ i, 0 < k - t i :=
    fun k hk i => sub_pos.mpr ((ht i).2.trans_lt (hUx.trans_le hk))
  have clockEq {a b k : ℝ} (ha : x ≤ a) (hb : x ≤ b) (hk : x ≤ k)
      (hclock : k = x ∨ k = y ∨ k = z) (hperm : ∀ q, d k a b q = d x y z q) :
      A + a * b * m₀ - (a + b) * m₁ + m₂ =
        Afit + a * b * W - (a + b) * (W * p) + W * p ^ 2 := by
    have hdata := hfit k hclock
    have hquad := reading_eq_quadratic t w
      (fun i => (exterior k hk i).ne') (fun i => (exterior a ha i).ne')
      (fun i => (exterior b hb i).ne')
    change (∑ i, w i / (k - t i)) =
      a * b * (∑ i, w i / d k a b (t i)) -
        (a + b) * (∑ i, w i / d k a b (t i) * t i) +
          (∑ i, w i / d k a b (t i) * t i ^ 2) at hquad
    simp_rw [hperm] at hquad
    change (∑ i, w i / (k - t i)) =
      a * b * m₀ - (a + b) * m₁ + m₂ at hquad
    have hsingle : r / (k - p) = a * b * W - (a + b) * (W * p) + W * p ^ 2 := by
      dsimp only [W]
      rw [← hperm]
      unfold d
      field_simp [(sub_pos.mpr (hpx.trans_le hk)).ne',
        (sub_pos.mpr (hpx.trans_le ha)).ne', (sub_pos.mpr (hpx.trans_le hb)).ne']
      <;> ring
    rw [hquad, hsingle] at hdata
    linarith only [hdata]
  have hx := clockEq hxy.le (hxy.trans hyz).le le_rfl (Or.inl rfl) (fun _ => rfl)
  have hy := clockEq le_rfl (hxy.trans hyz).le hxy.le (Or.inr (Or.inl rfl))
    (fun _ => by unfold d; ring)
  have hz := clockEq le_rfl hxy.le (hxy.trans hyz).le (Or.inr (Or.inr rfl))
    (fun _ => by unfold d; ring)
  have hfirst : (y - x) * (z * (m₀ - W) - (m₁ - W * p)) = 0 := by
    linear_combination hx - hy
  have hlast : (z - y) * (x * (m₀ - W) - (m₁ - W * p)) = 0 := by
    linear_combination hy - hz
  have hfirst' := (mul_eq_zero.mp hfirst).resolve_left (sub_ne_zero.mpr hxy.ne')
  have hlast' := (mul_eq_zero.mp hlast).resolve_left (sub_ne_zero.mpr hyz.ne')
  have hmassFactor : (z - x) * (m₀ - W) = 0 := by
    linear_combination hfirst' - hlast'
  have hmass : m₀ = W := sub_eq_zero.mp
    ((mul_eq_zero.mp hmassFactor).resolve_left (sub_ne_zero.mpr (hxy.trans hyz).ne'))
  have hmean : m₁ = W * p := by
    rw [hmass, sub_self, mul_zero, zero_sub, neg_eq_zero] at hfirst'
    exact sub_eq_zero.mp hfirst'
  rw [hmass, hmean] at hx
  have hc (i : ι) : 0 ≤ c i := div_nonneg (hw i)
    (mul_nonneg (mul_nonneg (exterior x le_rfl i).le (exterior y hxy.le i).le)
      (exterior z (hxy.trans hyz).le i).le)
  have hvar : 0 ≤ m₂ - 2 * p * m₁ + p ^ 2 * m₀ := by
    have hsum : 0 ≤ ∑ i, c i * (t i - p) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (sq_nonneg _))
    convert hsum using 1
    unfold m₂ m₁ m₀
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hend : 0 ≤ (L + U) * m₁ - L * U * m₀ - m₂ := by
    have hsum : 0 ≤ ∑ i, c i * ((t i - L) * (U - t i)) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hc i)
        (mul_nonneg (sub_nonneg.mpr (ht i).1) (sub_nonneg.mpr (ht i).2)))
    convert hsum using 1
    unfold m₂ m₁ m₀
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hmass, hmean] at hvar hend
  constructor
  · linear_combination hend + hx
  · linear_combination hvar - hx

end D5.S3.Analytic.GoldenTomography.ThreeClockOffsetBounds
