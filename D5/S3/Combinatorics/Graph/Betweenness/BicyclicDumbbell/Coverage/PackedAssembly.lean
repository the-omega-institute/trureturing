/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/PackedAssembly
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove survivor coverage from the partition into packed budget windows. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.PackedBlocks

open MostafaSubdivision Finset
open scoped BigOperators

namespace MostafaLeaf

theorem survivorBlock_of_windows {k : ℕ} {a : Fin (k+1) → Endpoints k}
    (s : BlockShape a) (hk : k = 4 ∨ k = 6)
    (totals : List ℕ) (htotals : residualBudgets k = totals.flatMap (budgets (k+1)))
    (htbound : ∀ t ∈ totals, t < 16)
    (ps : List (Equiv.Perm (Fin k))) (t : RepTree)
    (ws : ℕ → ℕ → List ℕ)
    (hcheck : ∀ total ∈ totals, ∀ first ≤ total,
      checkPackedMoves a (packedInputs s total first) ps (ws total first) t = true) :
    ∀ c ∈ survivorBlock a, Covered t.keys c := by
  intro c hc
  obtain ⟨hm,hg⟩ := List.mem_filter.mp hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  change x ∈ (residualBudgets k).filter _ at hx
  obtain ⟨hb,hl⟩ := List.mem_filter.mp hx
  rw [htotals] at hb
  obtain ⟨total,ht,hs⟩ := List.mem_flatMap.mp hb
  have hsum := mem_budgets.mp hs
  have hle (i : Fin (k+1)) : x i ≤ total :=
    (single_le_sum (fun j _ => Nat.zero_le (x j)) (mem_univ i)).trans_eq hsum
  have ha := endpointTuple_blockCode a x
  have hmem := mem_packedInputs s hk ha hsum (of_decide_eq_true hl) hg
  exact covered_of_checkPackedMoves (hcheck total ht (x 0) (hle 0)) ha hmem
    (by omega) (fun i => (hle i).trans_lt (htbound _ ht))

end MostafaLeaf
