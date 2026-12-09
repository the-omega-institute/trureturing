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

theorem positive_spine_value_strict_at_cut (last k t h M : ℝ) (lengths : List ℝ)
    (before rest : List Attachment) (hM : 0 < M) (hk : 0 < k) (ht : t ∈ Icc 0 h)
    (hGaps : NonnegativeGaps last rest) (hPrefixGaps : ∀ entry ∈ before, 0 ≤ entry.1)
    (hHead : 0 ≤ coefficient lengths k) (hRest : ∀ entry ∈ rest, 0 ≤ coefficient entry.2 k)
    (hPrefix : ∀ entry ∈ before, 0 ≤ coefficient entry.2 k)
    (hπ : terminalPhase last (before ++ (h, lengths) :: rest) k ≤ Real.pi)
    (hu : 0 < (transfer t k before (M, 0)).1) :
    (transfer t k before (M, 0)).1 ≤ M * Real.cos (k * totalLength t before) ∧
    k * totalLength t before < Real.pi / 2 ∧
    (0 < totalLength t before → (transfer t k before (M, 0)).1 < M) := by
  have hp := phase_at_cut_le_terminal last k t h lengths before rest 0 hk.le ht.2 hGaps hHead hRest
  have ⟨hbound, hangle⟩ := positive_transfer_spine_bound t k M before hM hk.le
    ⟨ht.1, hPrefixGaps⟩ hPrefix (hp.trans hπ) hu
  refine ⟨hbound, hangle, fun hdist => ?_⟩
  have hpos := mul_pos hk hdist
  have hlt : Real.cos (k * totalLength t before) < 1 := by
    simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
      ⟨hpos.le, by linarith [Real.pi_pos]⟩ hpos
  exact hbound.trans_lt (by simpa using mul_lt_mul_of_pos_left hlt hM)

end Pineda42339
