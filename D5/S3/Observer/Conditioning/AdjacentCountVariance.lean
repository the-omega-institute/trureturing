/- GID: D5/S3/Observer/Conditioning/AdjacentCountVariance
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/AdjacentCountVariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Characterize the least variance of a finite integer readout at a prescribed mean, its positive support, and the law attaining it. -/
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace D5.S3.Observer.Conditioning.AdjacentCountVariance

/-- Variance of an integer readout about the supplied mean. -/
def variance {ι : Type*} [Fintype ι] (w : ι → ℝ) (count : ι → ℤ) (m : ℝ) : ℝ :=
  ∑ i, w i * ((count i : ℝ) - m) ^ 2

private theorem gap_nonneg (j k : ℤ) : 0 ≤ ((j : ℝ) - k) * ((j : ℝ) - (k + 1)) := by
  by_cases hj : j ≤ k
  · have h : (j : ℝ) ≤ k := by exact_mod_cast hj
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h : k + 1 ≤ j := by omega
    have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

/-- The two enclosing integers yield the sharp variance and all positive-support equality
cases. A mass p at k and 1-p at k+1 realizes both the prescribed mean and the displayed variance. -/
theorem variance_floor {ι : Type*} [Fintype ι] (w : ι → ℝ) (count : ι → ℤ)
    (m : ℝ) (k : ℤ) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (mean : ∑ i, w i * (count i : ℝ) = m) (left : (k : ℝ) ≤ m) (right : m ≤ k + 1) :
    (m - k) * (k + 1 - m) ≤ variance w count m ∧
    (variance w count m = (m - k) * (k + 1 - m) ↔
      ∀ i, 0 < w i → count i = k ∨ count i = k + 1) ∧
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ p * k + (1 - p) * (k + 1) = m ∧
      p * ((k : ℝ) - m) ^ 2 + (1 - p) * (k + 1 - m) ^ 2 = (m - k) * (k + 1 - m) := by
  let term (i : ι) := w i * (((count i : ℝ) - k) * ((count i : ℝ) - (k + 1)))
  have term_nonneg (i : ι) : 0 ≤ term i :=
    mul_nonneg (nonneg i) (gap_nonneg (count i) k)
  have expansion : variance w count m = (∑ i, term i) + (m - k) * (k + 1 - m) := by
    unfold variance
    calc
      _ = ∑ i, (term i + (1 + 2 * (k : ℝ) - 2 * m) * (w i * (count i : ℝ)) +
          (m ^ 2 - k * (k + 1 : ℝ)) * w i) := by
            apply Finset.sum_congr rfl
            intro i _
            dsimp [term]
            ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mean, total]
        ring
  have pos : 0 ≤ ∑ i, term i := Finset.sum_nonneg (fun i _ => term_nonneg i)
  refine ⟨by linarith, ⟨?_, ?_⟩, ?_⟩
  · intro eqv i hi
    have zero : ∑ j, term j = 0 := by linarith
    have at_i := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => term_nonneg j)).mp zero i
      (Finset.mem_univ i)
    have pair := (mul_eq_zero.mp at_i).resolve_left (ne_of_gt hi)
    rcases mul_eq_zero.mp pair with h | h
    · left
      exact_mod_cast (sub_eq_zero.mp h)
    · right
      exact_mod_cast (sub_eq_zero.mp h)
  · intro support
    have zero : ∑ i, term i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : w i = 0
      · simp [term, h]
      · rcases support i (lt_of_le_of_ne (nonneg i) (Ne.symm h)) with eq | eq <;> simp [term, eq]
    linarith
  · refine ⟨(k : ℝ) + 1 - m, by linarith, by linarith, ?_, ?_⟩ <;> ring

end D5.S3.Observer.Conditioning.AdjacentCountVariance
