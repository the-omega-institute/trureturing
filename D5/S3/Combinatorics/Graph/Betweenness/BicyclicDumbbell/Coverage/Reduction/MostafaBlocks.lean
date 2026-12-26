/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/MostafaBlocks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Partition the residual cover by endpoint pattern. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaCut

open MostafaSubdivision

namespace MostafaLeaf

def endpointBlock (k : ℕ) (a : Fin (k+1) → Endpoints k) : List (Code k (k+1)) :=
  ((residualBudgets k).filter fun extra => decide (lengthCompatible a extra)).map fun extra =>
    ⟨fun i => (a i).1, fun i => (a i).2, extra⟩

def coreEndpoints (k : ℕ) := endpointArrays (k := k) (k+1) fixedDegree 0

theorem cover_eq_blocks (k : ℕ) : cover k = (coreEndpoints k).flatMap (endpointBlock k) := rfl

theorem all_block_of_hasCoreCut {k : ℕ} {a : Fin (k+1) → Endpoints k}
    (h : hasCoreCut a = true) : (endpointBlock k a).all fastCheckCode = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨extra, _, rfl⟩ := List.mem_map.mp hc
  apply fastCheckCode_of_coreCut
  have he : endpointTuple (⟨fun i => (a i).1, fun i => (a i).2, extra⟩ : Code k (k+1)) = a := by
    funext i
    exact Prod.eta _
  rwa [he]

def prefixCover (k j : ℕ) : List (Code k (k+1)) :=
  ((coreEndpoints k).take j).flatMap (endpointBlock k)

theorem prefixCover_append (k j : ℕ) :
    prefixCover k j ++ ((coreEndpoints k).drop j).flatMap (endpointBlock k) = cover k := by
  rw [prefixCover, cover_eq_blocks, ← List.flatMap_append, List.take_append_drop]

theorem coverSlice_prefix_of_cuts {k j n : ℕ}
    (hcut : ((coreEndpoints k).take j).all hasCoreCut = true)
    (hn : (prefixCover k j).length = n) : coverSlice k 0 n = true := by
  unfold coverSlice
  rw [List.drop_zero, ← prefixCover_append k j, ← hn, List.take_left]
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  exact List.all_eq_true.mp (all_block_of_hasCoreCut (List.all_eq_true.mp hcut a ha)) c hc

end MostafaLeaf
