/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk025
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk025.checked
   digest: Chunk 025 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk025

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 12, 5⟩, [6, 95, 91, 15, 131, 79, 113, 92, 17, 43, 99, 147, 100, 111, 57, 88, 157, 45, 40, 64, 58, 93, 7, 23, 130, 170, 27]),
  (⟨1, 1, 12, 6⟩, [0, 38, 18, 100, 19, 172, 173, 12, 107, 92, 43, 180, 168, 138, 45, 165, 99, 29, 74, 10, 6, 27, 62, 132, 23]),
  (⟨1, 1, 12, 7⟩, [0, 183, 79, 46, 164, 101, 132, 86, 71, 182, 24, 34, 178, 96, 170, 172, 92, 17, 47, 84, 122, 173, 139, 14]),
  (⟨1, 1, 12, 8⟩, [0, 19, 107, 181, 151, 165, 29, 39, 57, 130, 96, 38, 122, 138, 163, 164, 178, 167, 28, 173, 74, 27, 101, 111, 15, 56, 168]),
  (⟨1, 1, 12, 9⟩, [0, 19, 140, 38, 18, 56, 170, 90, 48, 132, 156, 23, 43, 71, 154, 85, 123, 33, 14, 78, 89, 39, 84, 35, 79]),
  (⟨1, 1, 12, 10⟩, [0, 38, 70, 74, 178, 122, 101, 57, 151, 14, 156, 61, 40, 73, 58, 172, 28, 113, 15, 56, 78, 90, 39, 36, 116, 16, 30]),
  (⟨1, 1, 12, 11⟩, [6, 152, 135, 168, 84, 88, 91, 89, 50, 181, 38, 130, 79, 92, 173, 83, 95, 19, 163, 23, 105, 34, 178, 7, 132, 26, 56]),
  (⟨1, 1, 12, 12⟩, [0, 46, 152, 99, 137, 34, 39, 16, 43, 88, 82, 29, 167, 189, 61, 181, 156, 6, 57, 63, 112, 140, 30, 83, 87, 12]),
  (⟨1, 2, 3, 0⟩, [5, 112, 149, 68, 42, 8, 29, 99, 129, 157, 183, 24, 187, 46, 89, 14, 107, 119, 121, 16, 146, 50, 164, 30, 47]),
  (⟨1, 2, 3, 1⟩, [1, 62, 100, 163, 159, 81, 11, 12, 98, 184, 13, 157, 87, 83, 75, 121, 189, 66, 21, 51, 16, 49, 59, 3, 6, 63])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary025 = some boundary026 := by
  decide +kernel

def checked : CheckedChunk boundary025 boundary026 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk025
