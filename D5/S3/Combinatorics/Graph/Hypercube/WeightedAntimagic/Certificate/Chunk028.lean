/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk028
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk028.checked
   digest: Chunk 028 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk028

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 4, 9⟩, [0, 38, 110, 182, 96, 98, 63, 35, 100, 89, 71, 155, 76, 162, 87, 88, 180, 121, 102, 41, 11, 135, 12, 9, 67]),
  (⟨1, 2, 4, 10⟩, [0, 29, 3, 76, 36, 121, 38, 89, 41, 77, 155, 109, 7, 74, 163, 176, 184, 85, 91, 151, 122, 9, 59, 102, 8]),
  (⟨1, 2, 4, 11⟩, [7, 35, 190, 66, 115, 39, 50, 72, 98, 96, 33, 110, 68, 176, 124, 142, 24, 118, 125, 160, 184, 186, 58, 59]),
  (⟨1, 2, 4, 12⟩, [0, 165, 159, 141, 62, 91, 189, 24, 132, 63, 97, 48, 83, 19, 61, 127, 102, 32, 35, 138, 13, 50, 21, 89, 180]),
  (⟨1, 2, 5, 0⟩, [0, 142, 115, 105, 169, 40, 75, 166, 49, 138, 58, 74, 101, 171, 116, 148, 141, 147, 27, 140, 9, 71, 159, 33, 25, 29]),
  (⟨1, 2, 5, 1⟩, [0, 3, 148, 70, 61, 153, 63, 155, 162, 42, 41, 175, 36, 113, 9, 101, 29, 132, 187, 142, 35, 82, 118, 95]),
  (⟨1, 2, 5, 2⟩, [0, 105, 56, 134, 87, 39, 182, 67, 135, 70, 138, 3, 41, 171, 24, 43, 72, 18, 83, 76, 30, 101, 113, 31, 27]),
  (⟨1, 2, 5, 3⟩, [0, 142, 105, 58, 122, 71, 41, 135, 61, 40, 54, 70, 164, 134, 115, 30, 64, 156, 85, 32, 39, 138, 189, 165, 10]),
  (⟨1, 2, 5, 4⟩, [6, 159, 165, 16, 155, 162, 169, 75, 102, 148, 187, 101, 25, 77, 153, 186, 24, 130, 38, 48, 98, 29, 92, 9, 76]),
  (⟨1, 2, 5, 5⟩, [3, 98, 90, 110, 96, 130, 59, 156, 6, 187, 24, 30, 101, 36, 35, 16, 29, 50, 89, 83, 134, 8, 39, 87, 10, 32, 49])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary028 = some boundary029 := by
  decide +kernel

def checked : CheckedChunk boundary028 boundary029 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk028
