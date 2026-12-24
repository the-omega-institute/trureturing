/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk042
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk042.checked
   digest: Chunk 042 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk042

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 3, 11, 1⟩, [3, 76, 137, 105, 160, 64, 23, 103, 79, 141, 46, 73, 84, 15, 58, 95, 39, 8, 146, 172, 71, 112, 6, 21, 124, 5, 27]),
  (⟨1, 3, 11, 2⟩, [2, 24, 150, 127, 77, 17, 85, 131, 175, 3, 86, 114, 107, 68, 67, 89, 186, 71, 58, 65, 118, 151, 11, 170, 28, 81]),
  (⟨1, 3, 11, 3⟩, [4, 108, 39, 120, 166, 18, 138, 48, 83, 135, 99, 105, 13, 141, 109, 79, 95, 181, 94, 5, 112, 54, 67, 61, 167]),
  (⟨1, 3, 11, 4⟩, [6, 155, 96, 77, 171, 49, 85, 127, 27, 153, 15, 72, 132, 185, 176, 59, 88, 17, 148, 97, 71, 81, 23, 105, 19, 43]),
  (⟨1, 3, 11, 5⟩, [2, 185, 165, 76, 64, 105, 36, 92, 91, 43, 160, 148, 140, 80, 99, 168, 65, 68, 181, 186, 14, 39, 8, 155, 27]),
  (⟨1, 3, 11, 6⟩, [2, 64, 51, 146, 87, 108, 104, 165, 67, 169, 158, 57, 23, 17, 105, 138, 141, 97, 65, 44, 188, 46, 18, 84]),
  (⟨1, 3, 11, 7⟩, [2, 108, 118, 160, 150, 149, 59, 97, 88, 3, 138, 181, 92, 76, 86, 57, 137, 114, 148, 39, 154, 15, 11, 67, 85, 19]),
  (⟨1, 3, 11, 8⟩, [2, 166, 19, 123, 65, 132, 186, 181, 89, 167, 95, 88, 155, 125, 28, 184, 6, 23, 87, 84, 156, 31, 14, 5, 36, 51, 76]),
  (⟨1, 3, 11, 9⟩, [2, 166, 28, 118, 78, 3, 123, 137, 89, 87, 156, 96, 86, 186, 162, 185, 88, 59, 84, 6, 54, 18, 132, 188]),
  (⟨1, 3, 11, 10⟩, [3, 64, 101, 35, 148, 4, 168, 39, 151, 75, 121, 184, 141, 23, 79, 120, 89, 9, 31, 87, 137, 58, 132, 94, 15, 43])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary042 = some boundary043 := by
  decide +kernel

def checked : CheckedChunk boundary042 boundary043 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk042
