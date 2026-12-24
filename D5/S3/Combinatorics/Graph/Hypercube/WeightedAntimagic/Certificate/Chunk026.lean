/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk026
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk026.checked
   digest: Chunk 026 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk026

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 3, 2⟩, [1, 30, 72, 7, 172, 51, 138, 183, 66, 105, 27, 47, 121, 42, 81, 164, 75, 162, 88, 102, 115, 126, 59, 95, 93]),
  (⟨1, 2, 3, 3⟩, [1, 30, 63, 110, 178, 21, 111, 124, 142, 56, 99, 19, 130, 6, 132, 14, 134, 156, 13, 74, 75, 23, 59, 62, 39, 40]),
  (⟨1, 2, 3, 4⟩, [1, 30, 76, 49, 75, 43, 134, 12, 14, 142, 160, 66, 56, 153, 26, 11, 128, 8, 72, 188, 105, 35, 115, 86, 109, 13, 73]),
  (⟨1, 2, 3, 5⟩, [1, 163, 157, 124, 72, 160, 83, 76, 50, 149, 35, 184, 30, 106, 134, 97, 63, 113, 119, 189, 73, 42, 51, 181, 24]),
  (⟨1, 2, 3, 6⟩, [1, 141, 148, 62, 119, 114, 18, 169, 98, 112, 125, 11, 75, 132, 142, 173, 51, 6, 68, 23, 74, 83, 14, 100]),
  (⟨1, 2, 3, 7⟩, [3, 130, 5, 172, 42, 6, 74, 97, 16, 46, 154, 157, 119, 181, 11, 88, 95, 112, 29, 138, 188, 23, 19, 114, 12, 50]),
  (⟨1, 2, 3, 8⟩, [1, 30, 142, 124, 119, 70, 11, 51, 73, 110, 114, 59, 172, 153, 112, 40, 75, 105, 125, 23, 26, 129, 16, 12, 81]),
  (⟨1, 2, 3, 9⟩, [1, 100, 21, 163, 23, 62, 11, 27, 87, 190, 8, 169, 128, 86, 19, 68, 122, 121, 66, 6, 75, 16, 40, 5, 39]),
  (⟨1, 2, 3, 10⟩, [1, 126, 146, 132, 114, 14, 130, 81, 8, 63, 87, 95, 155, 141, 5, 26, 74, 100, 53, 187, 29, 49, 35, 40, 111]),
  (⟨1, 2, 3, 11⟩, [5, 39, 19, 181, 64, 12, 40, 110, 99, 23, 76, 13, 148, 63, 172, 121, 24, 105, 83, 184, 93, 119, 132, 114, 6, 21, 62])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary026 = some boundary027 := by
  decide +kernel

def checked : CheckedChunk boundary026 boundary027 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk026
