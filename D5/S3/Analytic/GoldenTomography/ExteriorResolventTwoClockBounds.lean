/- GID: D5/S3/Analytic/GoldenTomography/ExteriorResolventTwoClockBounds
   generality: G
   mirror-B: D5/B/S3/Analytic/GoldenTomography/ExteriorResolventTwoClockBounds
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Total spectral mass and one exterior resolvent reading bound the next reading. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OmegaBuild.Commands

compile_only_with_mathlib

namespace D5.S3.Analytic.GoldenTomography.ExteriorResolventTwoClockBounds

open scoped BigOperators

/-- A known total spectral mass and one exterior resolvent reading constrain the
reading at a later clock. The lower bound uses the pole range and the upper bound
uses positivity of the spectral masses. -/
theorem exterior_resolvent_two_clock_bounds {ι : Type*}
    (s : Finset ι) (w t : ι → ℝ) {ρ x y : ℝ}
    (hρ : 0 ≤ ρ) (hx : ρ < x) (hxy : x < y)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, -ρ ≤ t i ∧ t i ≤ ρ) :
    let M := ∑ i ∈ s, w i
    let E : ℝ → ℝ := fun z => ∑ i ∈ s, w i / (z - t i)
    0 < M →
      ((y - x) * M + (x ^ 2 - ρ ^ 2) * E x) / (y ^ 2 - ρ ^ 2) ≤ E y ∧
      E y ≤ M * E x / (M + (y - x) * E x) := by
  intro M E hM
  have hy := hx.trans hxy
  have hxt (i : ι) (hi : i ∈ s) : 0 < x - t i := sub_pos.mpr ((ht i hi).2.trans_lt hx)
  have hyt (i : ι) (hi : i ∈ s) : 0 < y - t i := sub_pos.mpr ((ht i hi).2.trans_lt hy)
  have hD : 0 < y ^ 2 - ρ ^ 2 := by
    calc
      0 < (y - ρ) * (y + ρ) := mul_pos (sub_pos.mpr hy) (by linarith)
      _ = y ^ 2 - ρ ^ 2 := by ring
  have hE : 0 ≤ E x := Finset.sum_nonneg fun i hi => div_nonneg (hw i hi) (hxt i hi).le
  have hd : 0 < y - x := sub_pos.mpr hxy
  constructor
  · apply (div_le_iff₀ hD).2
    calc
      (y - x) * M + (x ^ 2 - ρ ^ 2) * E x =
          ∑ i ∈ s, ((y - x) * w i + (x ^ 2 - ρ ^ 2) * (w i / (x - t i))) := by
        simp only [M, E, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ i ∈ s, (w i / (y - t i)) * (y ^ 2 - ρ ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hnode : 0 ≤ ρ ^ 2 - t i ^ 2 := by
          calc
            0 ≤ (ρ - t i) * (ρ + t i) :=
              mul_nonneg (sub_nonneg.mpr (ht i hi).2) (by linarith [(ht i hi).1])
            _ = ρ ^ 2 - t i ^ 2 := by ring
        have hdiff :
            (w i / (y - t i)) * (y ^ 2 - ρ ^ 2) -
              ((y - x) * w i + (x ^ 2 - ρ ^ 2) * (w i / (x - t i))) =
            w i * (y - x) * (ρ ^ 2 - t i ^ 2) / ((x - t i) * (y - t i)) := by
          field_simp [(hxt i hi).ne', (hyt i hi).ne']
          <;> ring
        rw [← sub_nonneg, hdiff]
        exact div_nonneg (mul_nonneg (mul_nonneg (hw i hi) hd.le) hnode)
          (mul_nonneg (hxt i hi).le (hyt i hi).le)
      _ = E y * (y ^ 2 - ρ ^ 2) := by rw [Finset.sum_mul]
  · let f : ι → ℝ := fun i => w i * (x - t i) / (y - t i)
    let g : ι → ℝ := fun i => w i * (y - t i) / (x - t i)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := w) (f := f) (g := g)
      (fun i hi => div_nonneg (mul_nonneg (hw i hi) (hxt i hi).le) (hyt i hi).le)
      (fun i hi => div_nonneg (mul_nonneg (hw i hi) (hyt i hi).le) (hxt i hi).le)
      (fun i hi => le_of_eq (by
        dsimp [f, g]
        field_simp [(hxt i hi).ne', (hyt i hi).ne']
        <;> ring))
    have hf : ∑ i ∈ s, f i = M - (y - x) * E y := by
      calc
        ∑ i ∈ s, f i = ∑ i ∈ s, (w i - (y - x) * (w i / (y - t i))) := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [f]
          field_simp [(hyt i hi).ne']
          <;> ring
        _ = _ := by simp only [M, E, Finset.sum_sub_distrib, Finset.mul_sum]
    have hg : ∑ i ∈ s, g i = M + (y - x) * E x := by
      calc
        ∑ i ∈ s, g i = ∑ i ∈ s, (w i + (y - x) * (w i / (x - t i))) := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [g]
          field_simp [(hxt i hi).ne']
          <;> ring
        _ = _ := by simp only [M, E, Finset.sum_add_distrib, Finset.mul_sum]
    change M ^ 2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, g i at hcs
    rw [hf, hg] at hcs
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg hM (mul_nonneg hd.le hE))).2
    apply sub_nonneg.mp
    have hproduct : 0 ≤ (y - x) * (M * E x - E y * (M + (y - x) * E x)) := by
      calc
        0 ≤ (M - (y - x) * E y) * (M + (y - x) * E x) - M ^ 2 := sub_nonneg.mpr hcs
        _ = _ := by ring
    exact nonneg_of_mul_nonneg_right hproduct hd

end D5.S3.Analytic.GoldenTomography.ExteriorResolventTwoClockBounds
