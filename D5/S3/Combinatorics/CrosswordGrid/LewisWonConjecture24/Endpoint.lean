/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/Endpoint
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Compare the centered board with an attained finite maximizer. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.GlobalUpper
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.CenteredLogLower

open D5.S3.Combinatorics.CrosswordRookCounts
open scoped BigOperators Nat

set_option autoImplicit false

noncomputable section

open private rookCount_of_blackCount_zero log_rookCount_sparse_upper from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.GlobalUpper

open private rookCount_eq_sum_matchingPlacements_diagonal centralLeft_le centralRight_room card_centered_black diagonalBase_pos card_centered_no_special from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.DiagonalLower

open private centeredScale_pos log_centered_rookCount_div_scale_lower from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.CenteredLogLower

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

variable {n k : ℕ} {W : Finset (Cell n)}

private theorem mem_boards : W ∈ boards n k ↔ blackCount W = k := by
  simp [boards]

private theorem centered_mem_boards (h : k ≤ n) : centeredDiagonal n k ∈ boards n k := by
  rw [mem_boards, blackCount, Finset.compl_eq_univ_sdiff]
  exact card_centered_black h

private theorem rookCount_le_M (h : blackCount W = k) : rookCount W ≤ M n k :=
  Finset.le_sup (f := rookCount) (mem_boards.mpr h)

private theorem exists_rookCount_eq_M (h : (boards n k).Nonempty) :
    ∃ W : Finset (Cell n), blackCount W = k ∧ rookCount W = M n k := by
  obtain ⟨W, hW, heq⟩ := (boards n k).exists_mem_eq_sup h rookCount
  exact ⟨W, mem_boards.mp hW, heq.symm⟩

private theorem centered_rookCount_pos (h : 3 * k ≤ n) : 0 < rookCount (centeredDiagonal n k) := by
  calc
    0 < diagonalBase n k := diagonalBase_pos h
    _ = Fintype.card (MatchingPlacements (emptyMatching (centeredDiagonal n k))) :=
      (card_centered_no_special h).symm
    _ ≤ rookCount (centeredDiagonal n k) := by
      conv_rhs =>
        unfold centeredDiagonal
        rw [rookCount_eq_sum_matchingPlacements_diagonal
          (centralLeft_le h) (centralRight_room h)]
      exact Finset.single_le_sum (fun E _ => Nat.zero_le (Fintype.card (MatchingPlacements E)))
        (Finset.mem_univ (emptyMatching (centeredDiagonal n k)))

private theorem M_zero (n : ℕ) : M n 0 = n ! := by
  obtain ⟨W, hW, heq⟩ := exists_rookCount_eq_M ⟨_, centered_mem_boards (Nat.zero_le n)⟩
  exact heq.symm.trans (rookCount_of_blackCount_zero W hW)

/-- Uniform two-sided logarithmic estimate for the maximum. -/
private theorem log_M_div_scale_bounds (hk : 0 < k) (hs : 4096 * k ≤ n) :
    -4 * (k : ℝ)^2 / n - 159 * (k : ℝ)^3 / (n : ℝ)^2 ≤
        Real.log ((M n k : ℝ) / centeredScale n k) ∧
      Real.log ((M n k : ℝ) / centeredScale n k) ≤
        -4 * (k : ℝ)^2 / n + 904 * (k : ℝ)^3 / (n : ℝ)^2 := by
  have hc := centered_mem_boards (n := n) (k := k) (by omega)
  have hp := centered_rookCount_pos (n := n) (k := k) (by omega)
  have hB := centeredScale_pos (n := n) (k := k) (by omega)
  have hM := rookCount_le_M (mem_boards.mp hc)
  have hMpos := hp.trans_le hM
  obtain ⟨W, hW, heq⟩ := exists_rookCount_eq_M ⟨_, hc⟩
  constructor
  · refine (log_centered_rookCount_div_scale_lower hk (by omega)).trans ?_
    exact Real.log_le_log (div_pos (by exact_mod_cast hp) hB)
      (div_le_div_of_nonneg_right (by exact_mod_cast hM) hB.le)
  · rw [← heq]
    exact log_rookCount_sparse_upper W k hW hk hs (heq ▸ hMpos)

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
