/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk033
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk033.checked
   digest: Chunk 033 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk033

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 9, 7⟩, [3, 6, 38, 183, 185, 157, 132, 164, 154, 42, 129, 36, 101, 90, 41, 32, 149, 39, 123, 114, 85, 71, 43, 82, 13, 40]),
  (⟨1, 2, 9, 8⟩, [1, 73, 152, 183, 38, 40, 100, 26, 48, 10, 91, 85, 51, 149, 101, 158, 33, 138, 156, 18, 29, 106, 9, 129, 23]),
  (⟨1, 2, 9, 9⟩, [1, 16, 39, 40, 98, 71, 123, 148, 183, 102, 12, 23, 36, 100, 106, 56, 3, 33, 61, 5, 173, 10, 180, 140, 30]),
  (⟨1, 2, 9, 10⟩, [1, 182, 50, 122, 26, 58, 147, 181, 9, 76, 31, 23, 127, 150, 46, 51, 91, 171, 39, 38, 102, 59, 7, 33, 5, 73]),
  (⟨1, 2, 9, 11⟩, [1, 42, 6, 9, 154, 19, 178, 5, 39, 24, 40, 101, 41, 129, 31, 102, 181, 176, 77, 146, 32, 50, 90, 98]),
  (⟨1, 2, 9, 12⟩, [3, 6, 113, 91, 105, 54, 50, 31, 96, 24, 74, 122, 142, 180, 18, 73, 189, 82, 181, 151, 100, 114, 7, 46, 56]),
  (⟨1, 2, 10, 0⟩, [0, 148, 172, 79, 59, 83, 176, 171, 39, 58, 175, 109, 43, 169, 154, 105, 87, 150, 125, 14, 189, 9, 72, 162]),
  (⟨1, 2, 10, 1⟩, [0, 27, 154, 128, 141, 32, 126, 46, 73, 114, 38, 106, 151, 62, 8, 93, 112, 41, 162, 83, 14, 111, 58, 7]),
  (⟨1, 2, 10, 2⟩, [0, 141, 164, 151, 27, 121, 190, 51, 41, 93, 185, 59, 88, 135, 162, 152, 56, 106, 64, 146, 58, 1, 114, 79, 30]),
  (⟨1, 2, 10, 3⟩, [0, 46, 30, 111, 32, 124, 126, 90, 114, 158, 99, 61, 156, 40, 140, 3, 64, 47, 138, 21, 115, 96, 76, 19, 6, 27])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary033 = some boundary034 := by
  decide +kernel

def checked : CheckedChunk boundary033 boundary034 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk033
