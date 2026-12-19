/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk046
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk046.checked
   digest: Chunk 046 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk046

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 4, 6, 2⟩, [0, 123, 44, 75, 127, 45, 173, 42, 76, 150, 77, 106, 155, 89, 32, 95, 104, 98, 162, 120, 51, 185, 73, 2, 101]),
  (⟨1, 4, 6, 3⟩, [0, 142, 181, 48, 81, 187, 152, 165, 185, 70, 77, 44, 136, 50, 99, 32, 7, 118, 64, 107, 34, 67, 5, 94]),
  (⟨1, 4, 6, 4⟩, [0, 142, 66, 51, 164, 42, 2, 53, 35, 76, 62, 185, 31, 112, 7, 92, 123, 44, 10, 32, 150, 33, 18, 99]),
  (⟨1, 4, 6, 5⟩, [6, 32, 110, 173, 44, 154, 136, 86, 34, 10, 102, 150, 41, 74, 126, 182, 159, 33, 94, 187, 90, 56, 76, 89, 11, 21]),
  (⟨1, 4, 6, 6⟩, [2, 73, 24, 95, 146, 61, 30, 63, 49, 100, 149, 153, 127, 142, 115, 102, 104, 41, 151, 99, 140, 67, 97, 31]),
  (⟨1, 4, 6, 7⟩, [0, 5, 127, 188, 62, 94, 173, 130, 185, 2, 92, 21, 178, 64, 53, 95, 157, 153, 183, 82, 102, 12, 81, 77, 131, 56, 67]),
  (⟨1, 4, 6, 8⟩, [2, 185, 5, 190, 134, 112, 18, 140, 115, 160, 178, 6, 95, 107, 86, 125, 10, 183, 34, 90, 116, 21, 31, 25, 44, 45]),
  (⟨1, 4, 6, 9⟩, [0, 66, 110, 75, 30, 12, 128, 65, 97, 142, 82, 56, 11, 45, 89, 108, 43, 32, 70, 181, 131, 64, 31, 187]),
  (⟨1, 4, 6, 10⟩, [0, 5, 70, 30, 140, 107, 98, 121, 89, 76, 56, 131, 18, 185, 32, 45, 82, 35, 73, 31, 104, 100, 150, 12]),
  (⟨1, 4, 6, 11⟩, [2, 185, 76, 31, 173, 65, 101, 32, 170, 79, 97, 102, 7, 29, 163, 39, 96, 48, 35, 6, 162, 12, 11, 50, 81, 160, 10, 62])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary046 = some boundary047 := by
  decide +kernel

def checked : CheckedChunk boundary046 boundary047 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk046
