/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk018
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk018.checked
   digest: Chunk 018 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk018

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 7, 0⟩, [0, 47, 152, 61, 44, 42, 25, 9, 171, 167, 186, 163, 151, 30, 157, 81, 136, 108, 46, 128, 34, 97, 82, 84, 106]),
  (⟨1, 1, 7, 1⟩, [0, 47, 167, 38, 33, 45, 125, 115, 36, 129, 150, 190, 83, 170, 178, 62, 186, 46, 82, 4, 162, 10, 25, 35, 126]),
  (⟨1, 1, 7, 2⟩, [0, 189, 9, 116, 56, 26, 62, 101, 34, 126, 27, 86, 182, 25, 64, 33, 59, 148, 3, 65, 97, 98, 81, 6, 156, 28]),
  (⟨1, 1, 7, 3⟩, [1, 33, 65, 163, 81, 157, 38, 147, 29, 85, 136, 28, 120, 64, 46, 131, 107, 180, 14, 44, 56, 63, 150, 17, 36, 79, 80]),
  (⟨1, 1, 7, 4⟩, [0, 29, 163, 122, 12, 102, 36, 100, 10, 35, 47, 101, 88, 14, 34, 115, 176, 183, 23, 98, 186, 86, 1, 150]),
  (⟨1, 1, 7, 5⟩, [1, 116, 100, 118, 173, 61, 124, 16, 9, 33, 64, 17, 145, 59, 150, 98, 144, 26, 125, 3, 35, 4, 62, 29, 12, 14, 78]),
  (⟨1, 1, 7, 6⟩, [0, 26, 6, 27, 17, 80, 63, 100, 65, 3, 97, 178, 25, 182, 139, 164, 95, 119, 29, 173, 125, 145, 36, 30, 38, 84]),
  (⟨1, 1, 7, 7⟩, [0, 165, 35, 40, 4, 156, 101, 167, 181, 26, 79, 12, 29, 46, 10, 123, 14, 98, 95, 103, 142, 28, 102, 3]),
  (⟨1, 1, 7, 8⟩, [0, 129, 148, 3, 128, 186, 88, 27, 45, 102, 116, 12, 80, 120, 166, 10, 86, 1, 106, 85, 16, 180, 38, 4, 173]),
  (⟨1, 1, 7, 9⟩, [1, 88, 64, 110, 93, 35, 90, 84, 45, 96, 100, 118, 28, 102, 135, 8, 163, 36, 30, 186, 16, 4, 152, 156, 26, 9])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary018 = some boundary019 := by
  decide +kernel

def checked : CheckedChunk boundary018 boundary019 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk018
