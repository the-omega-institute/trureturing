/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk037
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk037.checked
   digest: Chunk 037 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk037

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 12, 8⟩, [0, 14, 107, 70, 85, 160, 188, 165, 139, 40, 67, 138, 106, 141, 23, 75, 96, 18, 59, 90, 185, 140, 36, 114]),
  (⟨1, 2, 12, 9⟩, [0, 38, 140, 66, 10, 61, 23, 19, 127, 21, 35, 180, 100, 6, 59, 134, 157, 97, 70, 14, 40, 106, 147, 139, 26]),
  (⟨1, 2, 12, 10⟩, [0, 14, 130, 83, 91, 73, 38, 101, 141, 114, 178, 109, 74, 175, 116, 56, 90, 35, 85, 26, 100, 95, 156, 107, 11, 12, 24]),
  (⟨1, 2, 12, 11⟩, [5, 39, 183, 19, 154, 25, 50, 88, 48, 10, 18, 106, 107, 187, 147, 23, 93, 163, 181, 54, 139, 105, 42, 59, 90, 46]),
  (⟨1, 2, 12, 12⟩, [0, 63, 165, 27, 169, 115, 105, 140, 147, 88, 91, 50, 35, 71, 111, 100, 106, 62, 38, 6, 73, 74, 173, 13]),
  (⟨1, 3, 4, 0⟩, [2, 163, 44, 59, 77, 172, 120, 53, 65, 107, 8, 67, 138, 140, 150, 151, 189, 129, 13, 41, 21, 54, 124, 14, 35, 97]),
  (⟨1, 3, 4, 1⟩, [2, 19, 63, 134, 40, 121, 189, 184, 150, 29, 105, 59, 94, 54, 159, 33, 123, 50, 84, 107, 8, 16, 138, 21]),
  (⟨1, 3, 4, 2⟩, [2, 163, 41, 59, 186, 13, 75, 83, 107, 86, 184, 3, 67, 105, 141, 137, 8, 175, 4, 16, 72, 11, 9, 125, 14, 19]),
  (⟨1, 3, 4, 3⟩, [3, 65, 63, 77, 44, 105, 41, 27, 76, 86, 31, 150, 79, 109, 123, 144, 93, 132, 98, 120, 152, 125, 38, 19, 129]),
  (⟨1, 3, 4, 4⟩, [8, 33, 185, 155, 35, 104, 9, 158, 40, 121, 59, 151, 144, 28, 13, 138, 101, 51, 149, 136, 44, 16, 94, 176, 21])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary037 = some boundary038 := by
  decide +kernel

def checked : CheckedChunk boundary037 boundary038 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk037
