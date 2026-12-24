/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk043
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk043.checked
   digest: Chunk 043 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk043

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 3, 11, 11⟩, [2, 88, 132, 91, 79, 149, 120, 54, 124, 28, 118, 180, 3, 95, 78, 99, 11, 85, 59, 39, 154, 160, 168]),
  (⟨1, 3, 11, 12⟩, [2, 64, 131, 44, 167, 6, 99, 183, 107, 28, 121, 112, 4, 87, 105, 15, 127, 9, 57, 31, 134, 61, 36, 49]),
  (⟨1, 3, 12, 0⟩, [2, 53, 146, 35, 183, 132, 44, 73, 62, 100, 33, 160, 91, 57, 90, 14, 82, 11, 71, 19, 149, 150, 27, 79, 5, 77, 78]),
  (⟨1, 3, 12, 1⟩, [2, 4, 59, 90, 49, 81, 35, 64, 94, 29, 50, 19, 63, 73, 189, 156, 71, 28, 43, 154, 40, 92, 100, 21, 84]),
  (⟨1, 3, 12, 2⟩, [4, 131, 21, 17, 70, 48, 28, 160, 24, 141, 6, 101, 165, 44, 27, 170, 104, 94, 105, 111, 39, 11, 50, 49, 58, 81, 86]),
  (⟨1, 3, 12, 3⟩, [5, 135, 123, 40, 119, 150, 104, 95, 57, 85, 27, 88, 163, 156, 13, 132, 29, 18, 169, 149, 41, 21, 131, 28, 48]),
  (⟨1, 3, 12, 4⟩, [6, 105, 27, 13, 12, 59, 75, 151, 155, 101, 140, 119, 40, 150, 127, 107, 23, 90, 111, 84, 79, 18, 73, 11, 85, 16, 33, 77]),
  (⟨1, 3, 12, 5⟩, [2, 70, 165, 89, 137, 73, 136, 175, 131, 24, 156, 99, 17, 29, 43, 78, 54, 96, 105, 170, 11, 6, 100, 5, 16, 48]),
  (⟨1, 3, 12, 6⟩, [2, 53, 92, 35, 172, 146, 104, 105, 100, 33, 95, 44, 165, 48, 132, 78, 119, 64, 140, 135, 24, 6, 38, 75, 137, 144, 13]),
  (⟨1, 3, 12, 7⟩, [2, 53, 58, 19, 123, 186, 62, 147, 175, 167, 160, 180, 40, 101, 28, 71, 140, 170, 23, 4, 12, 119, 134, 21, 24, 57])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary043 = some boundary044 := by
  decide +kernel

def checked : CheckedChunk boundary043 boundary044 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk043
