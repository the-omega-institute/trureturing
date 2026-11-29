/- GID: D5/S3/Analytic/GoldenTomography/FourClockLoewnerObstruction
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/FourClockLoewnerObstruction
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Four exterior scalar clock samples exclude one-pole realizations by a positive Loewner determinant. -/

import OmegaBuild.Commands
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

compile_only_with_mathlib

/-!
# Four exterior clocks with an unknown visible offset

The divided differences cancel the offset. A two-by-two Loewner determinant
reduces to a positive clock factor times a moment determinant for weights
rescaled by the four distances to each pole.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Analytic.GoldenTomography.FourClockLoewnerObstruction

/-- Scalar Schur response with a free constant visible offset. -/
noncomputable def response {ι : Type*} [Fintype ι]
    (t w : ι → ℝ) (a x : ℝ) : ℝ :=
  a + ∑ i, w i / (x - t i)

/-- Signed divided difference at two clocks. -/
noncomputable def clockDifference (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f x - f y) / (y - x)

private theorem clockDifference_response {ι : Type*} [Fintype ι]
    (t w : ι → ℝ) {a x y : ℝ} (hxy : x < y) (ht : ∀ i, t i < x) :
    clockDifference (response t w a) x y =
      ∑ i, w i / ((x - t i) * (y - t i)) := by
  unfold clockDifference response
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [sub_ne_zero.mpr hxy.ne', sub_ne_zero.mpr (ht i).ne',
    sub_ne_zero.mpr ((ht i).trans hxy).ne']
  <;> ring

/-- Four ordered exterior readings give a strictly positive two-by-two
Loewner determinant if two distinct pole values have positive residues. -/
theorem four_clock_loewner_det_pos {ι : Type*} [Fintype ι]
    (t w : ι → ℝ) (a : ℝ) {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hxy : x₁ < y₀) (hy : y₀ < y₁)
    (ht : ∀ i, t i < x₀) (hw : ∀ i, 0 ≤ w i)
    (hpair : ∃ i j, 0 < w i ∧ 0 < w j ∧ t i ≠ t j) :
    0 < clockDifference (response t w a) x₀ y₀ *
          clockDifference (response t w a) x₁ y₁ -
        clockDifference (response t w a) x₀ y₁ *
          clockDifference (response t w a) x₁ y₀ := by
  classical
  let v (i : ι) := w i /
    ((x₀ - t i) * (x₁ - t i) * (y₀ - t i) * (y₁ - t i))
  have hden (i : ι) :
      0 < (x₀ - t i) * (x₁ - t i) * (y₀ - t i) * (y₁ - t i) :=
    mul_pos
      (mul_pos (mul_pos (sub_pos.mpr (ht i)) (sub_pos.mpr ((ht i).trans hx)))
        (sub_pos.mpr ((ht i).trans (hx.trans hxy))))
      (sub_pos.mpr ((ht i).trans (hx.trans (hxy.trans hy))))
  have hv (i : ι) : 0 ≤ v i := div_nonneg (hw i) (hden i).le
  have hvpos (i : ι) (hi : 0 < w i) : 0 < v i := div_pos hi (hden i)
  let m₀ := ∑ i, v i
  let m₁ := ∑ i, v i * t i
  let m₂ := ∑ i, v i * t i ^ 2
  obtain ⟨i, j, hi, hj, hij⟩ := hpair
  have hm₀ : 0 < m₀ := Finset.sum_pos' (fun k _ => hv k) ⟨i, Finset.mem_univ i, hvpos i hi⟩
  let c := m₁ / m₀
  have hc : m₀ * c = m₁ := by
    dsimp only [c]
    field_simp [hm₀.ne']
  have hvariance :
      0 < ∑ k, v k * (t k - c) ^ 2 := by
    apply Finset.sum_pos' (fun k _ => mul_nonneg (hv k) (sq_nonneg _))
    by_cases hic : t i = c
    · exact ⟨j, Finset.mem_univ j, mul_pos (hvpos j hj)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (fun hjc => hij (hic.trans hjc.symm))))⟩
    · exact ⟨i, Finset.mem_univ i, mul_pos (hvpos i hi)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hic))⟩
  have hcenter :
      (∑ k, v k * (t k - c) ^ 2) = m₂ - (2 * c) * m₁ + c ^ 2 * m₀ := by
    calc
      _ = ∑ k, (v k * t k ^ 2 - (2 * c) * (v k * t k) + c ^ 2 * v k) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
  have hm : 0 < m₀ * m₂ - m₁ ^ 2 := by
    have heq : m₀ * m₂ - m₁ ^ 2 = m₀ * (m₂ - (2 * c) * m₁ + c ^ 2 * m₀) := by
      rw [← hc]
      ring
    rw [heq, ← hcenter]
    exact mul_pos hm₀ hvariance
  let entry (s z : ℝ) := s * z * m₀ - (s + z) * m₁ + m₂
  have hexpand (s z : ℝ) :
      (∑ k, v k * (s - t k) * (z - t k)) = entry s z := by
    calc
      _ = ∑ k, (s * z * v k - (s + z) * (v k * t k) + v k * t k ^ 2) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
  have hcommon (k : ι) :
      x₀ - t k ≠ 0 ∧ x₁ - t k ≠ 0 ∧ y₀ - t k ≠ 0 ∧ y₁ - t k ≠ 0 :=
    ⟨(sub_pos.mpr (ht k)).ne', (sub_pos.mpr ((ht k).trans hx)).ne',
      (sub_pos.mpr ((ht k).trans (hx.trans hxy))).ne',
      (sub_pos.mpr ((ht k).trans (hx.trans (hxy.trans hy)))).ne'⟩
  have h00 : clockDifference (response t w a) x₀ y₀ = entry x₁ y₁ := by
    rw [clockDifference_response t w (hx.trans hxy) ht, ← hexpand]
    apply Finset.sum_congr rfl
    intro k _
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hcommon k
    dsimp only [v]
    field_simp [h₀, h₁, h₂, h₃] <;> ring
  have h01 : clockDifference (response t w a) x₀ y₁ = entry x₁ y₀ := by
    rw [clockDifference_response t w (hx.trans (hxy.trans hy)) ht, ← hexpand]
    apply Finset.sum_congr rfl
    intro k _
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hcommon k
    dsimp only [v]
    field_simp [h₀, h₁, h₂, h₃] <;> ring
  have h10 : clockDifference (response t w a) x₁ y₀ = entry x₀ y₁ := by
    rw [clockDifference_response t w hxy (fun k => (ht k).trans hx), ← hexpand]
    apply Finset.sum_congr rfl
    intro k _
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hcommon k
    dsimp only [v]
    field_simp [h₀, h₁, h₂, h₃] <;> ring
  have h11 : clockDifference (response t w a) x₁ y₁ = entry x₀ y₀ := by
    rw [clockDifference_response t w (hxy.trans hy) (fun k => (ht k).trans hx), ← hexpand]
    apply Finset.sum_congr rfl
    intro k _
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hcommon k
    dsimp only [v]
    field_simp [h₀, h₁, h₂, h₃] <;> ring
  rw [h00, h01, h10, h11]
  have hdet :
      entry x₁ y₁ * entry x₀ y₀ - entry x₁ y₀ * entry x₀ y₁ =
        (x₁ - x₀) * (y₁ - y₀) * (m₀ * m₂ - m₁ ^ 2) := by
    dsimp only [entry]
    ring
  rw [hdet]
  exact mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)) hm

end D5.S3.Analytic.GoldenTomography.FourClockLoewnerObstruction
