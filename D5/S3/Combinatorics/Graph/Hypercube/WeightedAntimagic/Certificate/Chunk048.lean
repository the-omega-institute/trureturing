/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk048
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk048.checked
   digest: Chunk 048 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk048

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 4, 11, 9⟩, [0, 15, 84, 48, 103, 1, 148, 128, 124, 89, 110, 76, 70, 26, 115, 73, 173, 127, 2, 166, 104, 36, 162, 170, 24]),
  (⟨1, 4, 11, 10⟩, [0, 46, 162, 18, 94, 130, 26, 39, 87, 107, 176, 166, 121, 84, 106, 53, 181, 118, 23, 58, 187, 5, 30, 157]),
  (⟨1, 4, 11, 11⟩, [1, 89, 173, 114, 180, 77, 5, 33, 183, 10, 54, 32, 111, 80, 6, 155, 123, 79, 21, 169, 103, 2, 147, 138, 35]),
  (⟨1, 4, 11, 12⟩, [0, 165, 141, 127, 147, 56, 124, 153, 36, 173, 107, 89, 176, 180, 150, 119, 28, 46, 5, 44, 53, 131, 7, 48, 118]),
  (⟨1, 5, 8, 0⟩, [0, 100, 146, 31, 80, 135, 77, 18, 128, 163, 175, 123, 112, 140, 141, 35, 184, 30, 99, 169, 189, 51, 8, 41, 91, 126]),
  (⟨1, 5, 8, 1⟩, [0, 38, 100, 27, 6, 172, 115, 110, 73, 23, 104, 2, 34, 98, 187, 131, 50, 47, 114, 184, 116, 13, 66, 141]),
  (⟨1, 5, 8, 2⟩, [0, 146, 7, 189, 13, 24, 18, 25, 165, 92, 131, 186, 77, 17, 93, 2, 9, 126, 14, 27, 8, 80, 28, 23, 4, 42, 45]),
  (⟨1, 5, 8, 3⟩, [0, 99, 87, 65, 120, 122, 76, 10, 186, 4, 118, 106, 30, 126, 137, 138, 124, 104, 34, 48, 114, 109, 13, 32, 169, 47]),
  (⟨1, 5, 8, 4⟩, [0, 141, 7, 101, 182, 82, 1, 77, 184, 128, 48, 13, 188, 99, 2, 185, 62, 25, 88, 50, 27, 97, 18, 127, 24]),
  (⟨1, 5, 8, 5⟩, [1, 182, 10, 2, 185, 30, 87, 186, 96, 99, 39, 106, 41, 4, 97, 7, 34, 63, 65, 24, 25, 119, 50, 76, 27])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary048 = some boundary049 := by
  decide +kernel

def checked : CheckedChunk boundary048 boundary049 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk048
