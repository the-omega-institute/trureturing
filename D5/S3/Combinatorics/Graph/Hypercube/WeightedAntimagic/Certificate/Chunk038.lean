/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk038
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk038.checked
   digest: Chunk 038 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk038

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 3, 4, 5⟩, [2, 53, 136, 134, 35, 12, 15, 13, 62, 45, 79, 100, 172, 183, 39, 150, 160, 8, 89, 124, 27, 44, 156, 23, 99]),
  (⟨1, 3, 4, 6⟩, [2, 150, 19, 184, 13, 132, 149, 186, 146, 140, 162, 78, 76, 51, 41, 137, 3, 98, 8, 63, 70, 44, 15, 61, 29, 24]),
  (⟨1, 3, 4, 7⟩, [3, 65, 67, 175, 131, 84, 97, 62, 14, 137, 119, 186, 40, 98, 23, 168, 129, 107, 4, 114, 118, 160, 59, 79, 12]),
  (⟨1, 3, 4, 8⟩, [2, 163, 19, 93, 184, 67, 61, 70, 29, 181, 134, 16, 151, 186, 78, 149, 129, 28, 88, 153, 24, 114, 12, 15, 75]),
  (⟨1, 3, 4, 9⟩, [2, 12, 121, 23, 93, 155, 27, 158, 160, 72, 11, 165, 8, 70, 62, 89, 114, 99, 168, 111, 104, 75, 65, 84]),
  (⟨1, 3, 4, 10⟩, [3, 54, 118, 108, 125, 151, 168, 165, 87, 183, 94, 13, 89, 98, 78, 129, 155, 135, 132, 23, 184, 100, 160, 15, 4]),
  (⟨1, 3, 4, 11⟩, [2, 77, 96, 123, 44, 132, 163, 9, 78, 146, 150, 53, 23, 41, 76, 93, 114, 175, 62, 68, 3, 35, 4, 184]),
  (⟨1, 3, 4, 12⟩, [2, 70, 51, 44, 97, 65, 84, 62, 131, 121, 138, 175, 8, 54, 141, 28, 89, 140, 93, 101, 111, 147, 63, 31]),
  (⟨1, 3, 5, 0⟩, [2, 185, 33, 184, 166, 31, 97, 45, 141, 189, 121, 62, 68, 83, 46, 92, 27, 123, 18, 89, 50, 147, 120, 58, 4, 9, 19, 43]),
  (⟨1, 3, 5, 1⟩, [2, 166, 19, 58, 5, 148, 150, 176, 71, 123, 101, 64, 27, 118, 171, 28, 180, 92, 141, 31, 76, 82, 46, 61, 127, 4])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary038 = some boundary039 := by
  decide +kernel

def checked : CheckedChunk boundary038 boundary039 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk038
