/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete
   mirror-E: none(waiver:deficit-six-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.result; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/CensusComplete.sixEdgeCensusComplete
   digest: The completed census determines the strict-matching count at every admissible order and deficit six. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusReduction
import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusOrder04
import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusOrder05
import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusOrder06
import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusOrder07
import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusOrder08
import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusOrder09
import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusOrder10
import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusOrder11
import D5.S3.Combinatorics.Graph.MatchedInvolution.CensusOrder12

namespace AndresRezan

/-- Every nonisolated six-edge support with a suitable involution occurs among the 22 witnesses. -/
theorem sixEdgeCensusComplete : SixEdgeCensusComplete := by
  intro a
  apply Census.support_iso_of_certified a
  have hlo := supportGraphs_six_order_ge_four a
  have hhi := Nat.le_of_lt_succ a.val.1.isLt
  change ∀ k, 2 * k ≤ a.val.1.val → Census.Certified Census.targets a.val.1.val k
  generalize hn : a.val.1.val = n at hlo hhi ⊢
  interval_cases n
  · exact Census.order04
  · exact Census.order05
  · exact Census.order06
  · exact Census.order07
  · exact Census.order08
  · exact Census.order09
  · exact Census.order10
  · exact Census.order11
  · exact Census.order12

/-- The complete deficit-six formula on the admissible vertex orders. -/
theorem originalCount_deficitSix :
    originalCount 12 60 = 22 ∧
      ∀ n : ℕ, 4 ≤ n → originalCount n (n.choose 2 - 6) = sixCumulative n :=
  originalCount_deficitSix_of_complete_witnesses sixEdgeCensusComplete

/-- Exactly the nonnegative edge counts at deficit six in the graph domain. -/
theorem deficitSix_domain (n m : ℕ) :
    m + 6 = n.choose 2 ↔ 4 ≤ n ∧ m = n.choose 2 - 6 := by
  rw [← six_le_choose_two_iff]
  omega

theorem originalCount_deficitSix_plateau {n : ℕ} (hn : 12 ≤ n) :
    originalCount n (n.choose 2 - 6) = 22 :=
  (originalCount_deficitSix_stabilizes n hn).trans originalCount_deficitSix.1

theorem originalCount_deficitSix_lt_22 {n : ℕ} (hn : 4 ≤ n) (h12 : n < 12) :
    originalCount n (n.choose 2 - 6) < 22 := by
  rw [← originalCount_deficitSix.1]
  exact originalCount_deficitSix_lt_plateau n hn h12

theorem originalCount_deficitSix_small :
    (List.range 8).map (fun i ↦ originalCount (i + 4) ((i + 4).choose 2 - 6)) =
      [0, 2, 6, 11, 16, 19, 20, 21] := by
  calc
    _ = (List.range 8).map (fun i ↦ sixCumulative (i + 4)) :=
      List.map_congr_left (fun i _ ↦ originalCount_deficitSix.2 (i + 4) (by omega))
    _ = _ := by decide +kernel

/-- The distribution by exact order of the exhaustive and pairwise distinct witnesses. -/
theorem sixEdgeWitness_order_counts :
    (List.range 9).map (fun j ↦
      (List.ofFn fun i : Fin 22 ↦ (sixEdgeWitness i).val.1.val).count (j + 4)) =
        [0, 2, 4, 5, 5, 3, 1, 1, 1] := by
  decide +kernel

/-- Problem 8.1 for every admissible pair at edge deficit six. -/
theorem result (n m : ℕ) (h : m + 6 = n.choose 2) :
    4 ≤ n ∧ originalCount n m =
      if n < 12 then ([0, 2, 6, 11, 16, 19, 20, 21] : List ℕ)[n - 4]?.getD 0 else 22 := by
  obtain ⟨hn, rfl⟩ := (deficitSix_domain n m).mp h
  refine ⟨hn, ?_⟩
  split_ifs with h12
  · rw [originalCount_deficitSix.2 n hn]
    interval_cases n <;> decide
  · exact originalCount_deficitSix_plateau (by omega)

end AndresRezan
