/- GID: D5/S3/Analytic/TwoHarmonicClock
   generality: G
   mirror-B: D5/B/S3/Analytic/TwoHarmonicClock
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: prove the sharp two-harmonic bound for the third tick -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.TwoHarmonicClock

open scoped BigOperators

/-- The shared resolvent clock at tick three in the real Cayley coordinate. -/
noncomputable def clock (x : ℝ) : ℝ := (1 + x) / (10 - 8*x)

/-- The degree-two estimator in the monomial coordinate. -/
noncomputable def estimate (x : ℝ) : ℝ := x^2/2 + 3*x/8

/-- Each residual bound factors into a nonnegative endpoint factor and a square. -/
theorem residual_bounds (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) :
    -(1/8 : ℝ) ≤ clock x - estimate x ∧ clock x - estimate x ≤ 1/8 := by
  have hd : 0 < 10 - 8*x := by linarith
  have ha : (0:ℝ) ≤ (1+x)*(4*x-3)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hb : (0:ℝ) ≤ (1-x)*(4*x+1)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  unfold clock estimate
  constructor
  · apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ hd).2
    nlinarith [ha]
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hd).2
    nlinarith [hb]

/-- The finite expectation of a readout under the supplied node weights. -/
noncomputable def readout {I : Type*} [Fintype I] (w x : I → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i, w i * f (x i)

private theorem mean_bounds {I : Type*} [Fintype I] (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    -(1/8 : ℝ) ≤ readout w x clock - readout w x estimate ∧
      readout w x clock - readout w x estimate ≤ 1/8 := by
  have hb := fun i => residual_bounds (x i) (hx i).1 (hx i).2
  have lo := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => mul_le_mul_of_nonneg_left (hb i).1 (hw i))
  have hi := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => mul_le_mul_of_nonneg_left (hb i).2 (hw i))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul] at lo hi
  exact ⟨lo,hi⟩

private theorem mean_estimate {K : Type*} [Fintype K] (w t : K → ℝ) :
      readout w t estimate = readout w t (· ^ 2) / 2 + 3 * readout w t id / 8 := by
    unfold readout estimate
    calc
      _ = ∑ k, ((w k * t k ^ 2)*(1/2) + (w k * t k)*(3/8)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_mul, id_eq]
                  ring

/-- Two finite laws with matching first two moments differ in the third tick by at most a quarter. -/
theorem moment_gap_le {I J : Type*} [Fintype I] [Fintype J] (u x : I → ℝ) (v y : J → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1) (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    (hv : ∀ j, 0 ≤ v j) (hv1 : ∑ j, v j = 1) (hy : ∀ j, y j ∈ Set.Icc (-1 : ℝ) 1)
    (hfirst : readout u x id = readout v y id)
    (hsecond : readout u x (· ^ 2) = readout v y (· ^ 2)) :
    |readout u x clock - readout v y clock| ≤ 1/4 := by
  have he : readout u x estimate = readout v y estimate := by rw [mean_estimate u x, mean_estimate v y, hfirst, hsecond]
  obtain ⟨hlo,hhi⟩ := mean_bounds u x hu hu1 hx
  obtain ⟨hlo',hhi'⟩ := mean_bounds v y hv hv1 hy
  rw [abs_le]
  constructor <;> linarith

/-- Explicit extremizing laws at (-1/4,1) and (-1,3/4), with common first and second moments. -/
theorem sharp_pair :
    let plus := fun f : ℝ → ℝ => (2/5)*f (-1/4) + (3/5)*f 1
    let minus := fun f : ℝ → ℝ => (1/7)*f (-1) + (6/7)*f (3/4)
    plus (fun _ => 1) = 1 ∧ minus (fun _ => 1) = 1 ∧
      plus id = minus id ∧ plus (· ^ 2) = minus (· ^ 2) ∧ plus clock - minus clock = 1/4 := by
  norm_num [clock]

end D5.S3.Analytic.TwoHarmonicClock
