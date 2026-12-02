/- GID: D5/S3/Weil/ZeroData/CenteredLi/Core
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/CenteredLi/Core
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Canonical Li differences and finite ordinate packets in discrete mean square. -/

import D5.S3.Weil.ZeroData.PositiveOrdinateSpectrum
import D5.S3.Zeros.Endpoints.CanonicalLiLocalExpansion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open scoped BigOperators
open MeasureTheory
open D5.S3.Analytic.Oscillation.OrdinateCounting
open D5.S3.Zeros.Endpoints.CanonicalLiLocalExpansion

namespace D5.S3.Weil.ZeroData.CenteredLi

def a (t : ℝ) : ℂ := ((1 / 2 : ℂ) + Complex.I * t)⁻¹

def q (t : ℝ) : ℂ := 1 - a t

def kernel (n : ℕ) (t : ℝ) : ℝ := 2 * (a t * q t ^ n).re

def packet (S : Spectrum) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ S.cut T, (S.mult j : ℝ) * kernel n (S.gamma j)

def mainTerm (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * (Real.log (t / (2 * Real.pi)) - 1)

def mainDensity (t : ℝ) : ℝ := Real.log (t / (2 * Real.pi)) / (2 * Real.pi)

def error (S : Spectrum) (t : ℝ) : ℝ := (S.N t : ℝ) - mainTerm t

def remainder (S : Spectrum) (U : ℝ) (n : ℕ) : ℝ :=
  -error S U * kernel n U - ∫ t in Set.Ioi U, error S t * deriv (kernel n) t

def smoothHead (U : ℝ) (n : ℕ) : ℝ :=
  ∫ t in 0..U, kernel n t * mainDensity t

def centered (n : ℕ) : ℝ :=
  canonicalLiCoefficient (n + 1) - canonicalLiCoefficient n -
    ((harmonic n : ℝ) - Real.log (2 * Real.pi)) / 2

def drift (n : ℕ) : ℝ :=
  ((harmonic n : ℝ) - (harmonic (n / 2) : ℝ) - Real.log 2) / 2

def meanSquare (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, (f n) ^ 2) / (N : ℝ)

def sample (f : ℕ → ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun n => f n)

def meanNorm (f : ℕ → ℝ) (N : ℕ) : ℝ := ‖sample f N‖ / Real.sqrt N

theorem meanNorm_nonneg (f : ℕ → ℝ) (N : ℕ) : 0 ≤ meanNorm f N := by
  exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

theorem meanNorm_sq (f : ℕ → ℝ) (N : ℕ) : (meanNorm f N) ^ 2 = meanSquare f N := by
  rw [meanNorm, div_pow, EuclideanSpace.real_norm_sq_eq,
    Real.sq_sqrt (Nat.cast_nonneg N)]
  unfold meanSquare sample
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun n => (f n) ^ 2) N

theorem sample_add (f g : ℕ → ℝ) (N : ℕ) :
    sample (fun n => f n + g n) N = sample f N + sample g N := by
  ext n
  rfl

theorem sample_sub (f g : ℕ → ℝ) (N : ℕ) :
    sample (fun n => f n - g n) N = sample f N - sample g N := by
  ext n
  rfl

theorem meanNorm_add_le (f g : ℕ → ℝ) (N : ℕ) :
    meanNorm (fun n => f n + g n) N ≤ meanNorm f N + meanNorm g N := by
  simp only [meanNorm, sample_add, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

theorem meanNorm_reverse_triangle (f g : ℕ → ℝ) (N : ℕ) :
    |meanNorm f N - meanNorm g N| ≤ meanNorm (fun n => f n - g n) N := by
  simp only [meanNorm, sample_sub, ← sub_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (Real.sqrt_nonneg _)

end D5.S3.Weil.ZeroData.CenteredLi
