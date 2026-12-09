/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Shooting/Cut
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Cut. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Shooting.Reversal

noncomputable section

open Set

namespace Pineda42339

/-- The phase at any point in the next gap is at most the terminal phase. -/
theorem phase_at_cut_le_terminal (last k t h : ℝ) (lengths : List ℝ)
    (before rest : List Attachment) (θ : ℝ) (hk : 0 ≤ k) (ht : t ≤ h)
    (hGaps : NonnegativeGaps last rest) (hHead : 0 ≤ coefficient lengths k)
    (hRest : ∀ entry ∈ rest, 0 ≤ coefficient entry.2 k) :
    phase t k before θ ≤ phase last k (before ++ (h, lengths) :: rest) θ := by
  induction before generalizing θ with
  | nil =>
      have hlen := totalLength_nonneg last rest hGaps
      have hX := mul_le_mul_of_nonneg_left ht hk
      have hinc : 0 ≤ increment (coefficient lengths k) (θ + k * h) :=
        increment_nonneg hHead
      have hl := phase_lower_bound last k
        (θ + k * h + increment (coefficient lengths k) (θ + k * h)) rest hRest
      change θ + k * t ≤ phase last k rest (θ + k * h + increment (coefficient lengths k) (θ + k * h))
      linarith [mul_nonneg hk hlen]
  | cons entry before ih =>
      rcases entry with ⟨g, ls⟩
      exact ih (θ + k * g + increment (coefficient ls k) (θ + k * g))

end Pineda42339
