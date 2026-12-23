/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk014
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk014.checked
   digest: Chunk 014 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk014

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 3, 12⟩, [2, 8, 164, 31, 99, 167, 15, 108, 63, 116, 97, 124, 30, 27, 135, 154, 42, 107, 19, 173, 39, 112, 35, 70, 7]),
  (⟨1, 1, 4, 0⟩, [0, 129, 65, 58, 118, 8, 74, 62, 4, 154, 61, 47, 171, 56, 45, 48, 39, 189, 147, 44, 102, 107, 9, 25, 27]),
  (⟨1, 1, 4, 1⟩, [0, 38, 7, 47, 33, 74, 34, 110, 96, 45, 163, 40, 118, 35, 81, 48, 8, 70, 12, 3, 62, 1, 32, 83, 87, 154, 138]),
  (⟨1, 1, 4, 2⟩, [0, 162, 146, 36, 16, 71, 157, 122, 44, 70, 62, 45, 115, 185, 8, 89, 172, 25, 105, 182, 28, 183, 58, 47, 31]),
  (⟨1, 1, 4, 3⟩, [1, 33, 74, 137, 105, 126, 70, 156, 7, 40, 56, 42, 29, 58, 15, 3, 147, 110, 98, 84, 63, 189, 99, 118, 14, 23]),
  (⟨1, 1, 4, 4⟩, [0, 163, 122, 32, 38, 115, 132, 165, 15, 96, 59, 101, 186, 71, 190, 44, 152, 1, 42, 102, 34, 29, 16, 50, 33]),
  (⟨1, 1, 4, 5⟩, [1, 88, 124, 39, 42, 23, 44, 61, 65, 16, 34, 45, 100, 12, 33, 138, 141, 135, 186, 72, 78, 70, 171, 101, 27]),
  (⟨1, 1, 4, 6⟩, [1, 33, 45, 145, 166, 88, 34, 40, 28, 178, 137, 15, 107, 36, 14, 84, 85, 115, 162, 172, 27, 23, 72, 74, 89]),
  (⟨1, 1, 4, 7⟩, [0, 15, 178, 190, 165, 38, 172, 83, 88, 182, 29, 56, 105, 129, 155, 24, 12, 59, 25, 168, 185, 110, 107, 132]),
  (⟨1, 1, 4, 8⟩, [0, 129, 42, 1, 101, 140, 105, 40, 164, 178, 163, 3, 12, 98, 122, 190, 189, 65, 38, 63, 141, 74, 16, 78])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary014 = some boundary015 := by
  decide +kernel

def checked : CheckedChunk boundary014 boundary015 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk014
