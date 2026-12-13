/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk044
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk044.checked
   digest: Chunk 044 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk044

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 3, 12, 8⟩, [2, 86, 77, 14, 24, 78, 90, 104, 81, 149, 97, 101, 136, 59, 169, 57, 70, 29, 165, 82, 144, 39, 5, 89, 4]),
  (⟨1, 3, 12, 9⟩, [2, 186, 4, 33, 14, 167, 152, 6, 18, 181, 28, 73, 180, 16, 160, 170, 64, 158, 39, 119, 40, 171, 144, 168, 15]),
  (⟨1, 3, 12, 10⟩, [4, 29, 28, 39, 184, 152, 54, 38, 49, 168, 88, 79, 11, 64, 73, 136, 175, 16, 43, 33, 58, 35, 81, 86, 53, 140, 41]),
  (⟨1, 3, 12, 11⟩, [2, 88, 151, 75, 59, 101, 92, 29, 54, 163, 155, 58, 53, 63, 175, 186, 84, 172, 168, 12, 11, 123, 23, 111, 15]),
  (⟨1, 3, 12, 12⟩, [2, 58, 188, 165, 89, 131, 99, 35, 160, 101, 27, 112, 180, 96, 181, 127, 39, 88, 168, 189, 94, 5, 71, 114, 24]),
  (⟨1, 4, 5, 0⟩, [0, 183, 41, 51, 50, 31, 25, 61, 30, 185, 72, 125, 123, 187, 24, 33, 53, 57, 147, 84, 65, 189, 18, 89, 46]),
  (⟨1, 4, 5, 1⟩, [0, 175, 23, 159, 28, 111, 62, 61, 184, 181, 67, 90, 95, 54, 162, 25, 33, 153, 26, 2, 76, 5, 42, 50]),
  (⟨1, 4, 5, 2⟩, [0, 162, 128, 165, 89, 92, 94, 110, 164, 181, 106, 72, 105, 43, 16, 45, 183, 39, 115, 26, 77, 23, 64, 25, 123, 2, 97]),
  (⟨1, 4, 5, 3⟩, [0, 72, 62, 140, 105, 56, 67, 39, 42, 136, 34, 109, 108, 54, 29, 125, 30, 64, 106, 6, 185, 134, 84, 61, 90, 103, 41]),
  (⟨1, 4, 5, 4⟩, [0, 105, 16, 162, 86, 2, 104, 18, 67, 33, 121, 24, 77, 34, 101, 66, 50, 170, 25, 134, 29, 125, 51, 45, 184])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary044 = some boundary045 := by
  decide +kernel

def checked : CheckedChunk boundary044 boundary045 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk044
