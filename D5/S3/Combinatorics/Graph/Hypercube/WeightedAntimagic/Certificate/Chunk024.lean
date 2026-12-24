/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk024
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk024.checked
   digest: Chunk 024 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk024

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 11, 8⟩, [0, 88, 186, 110, 1, 85, 129, 107, 146, 140, 180, 147, 173, 48, 78, 15, 83, 106, 190, 27, 84, 12, 26, 131, 23]),
  (⟨1, 1, 11, 9⟩, [0, 15, 85, 19, 180, 171, 119, 142, 47, 115, 96, 48, 110, 9, 106, 130, 178, 26, 31, 57, 132, 1, 75, 165, 14, 59]),
  (⟨1, 1, 11, 10⟩, [0, 74, 176, 154, 9, 24, 183, 181, 141, 1, 190, 47, 36, 83, 14, 70, 43, 95, 57, 128, 86, 156, 31, 59, 151, 15]),
  (⟨1, 1, 11, 11⟩, [2, 138, 85, 79, 148, 59, 26, 162, 33, 84, 78, 150, 167, 171, 154, 19, 28, 80, 82, 9, 151, 24, 29, 58, 4, 56]),
  (⟨1, 1, 11, 12⟩, [0, 103, 173, 48, 71, 172, 73, 170, 19, 44, 61, 82, 57, 141, 107, 85, 96, 12, 181, 36, 34, 39, 2, 6, 17]),
  (⟨1, 1, 12, 0⟩, [0, 19, 63, 73, 91, 186, 83, 173, 168, 89, 82, 148, 61, 157, 144, 100, 12, 25, 146, 107, 17, 87, 34, 84, 164]),
  (⟨1, 1, 12, 1⟩, [7, 157, 112, 86, 178, 10, 122, 74, 189, 70, 150, 155, 46, 99, 164, 96, 33, 29, 64, 63, 19, 34, 43, 144, 50]),
  (⟨1, 1, 12, 2⟩, [0, 74, 137, 151, 39, 81, 150, 23, 116, 87, 141, 111, 156, 43, 147, 24, 94, 25, 45, 178, 75, 86, 27, 33, 58, 71]),
  (⟨1, 1, 12, 3⟩, [6, 157, 73, 150, 142, 28, 180, 17, 94, 46, 91, 61, 81, 90, 79, 10, 70, 44, 64, 96, 105, 99, 71, 156, 164, 7]),
  (⟨1, 1, 12, 4⟩, [0, 99, 157, 7, 30, 173, 35, 170, 23, 15, 84, 155, 90, 71, 81, 102, 185, 36, 89, 34, 82, 14, 26, 61, 6])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary024 = some boundary025 := by
  decide +kernel

def checked : CheckedChunk boundary024 boundary025 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk024
