/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk005
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk005.checked
   digest: Chunk 005 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk005

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 1, 3, 7⟩, [2, 24, 124, 190, 12, 108, 45, 127, 166, 119, 89, 130, 31, 35, 102, 91, 78, 55, 26, 181, 146, 164, 29, 27, 117, 18]),
  (⟨0, 1, 3, 8⟩, [2, 26, 117, 163, 157, 165, 12, 129, 8, 166, 59, 131, 148, 183, 174, 177, 93, 58, 109, 33, 78, 45, 108, 171, 39, 50]),
  (⟨0, 1, 3, 9⟩, [3, 146, 7, 127, 171, 118, 98, 174, 187, 102, 178, 91, 104, 142, 73, 52, 64, 62, 165, 154, 8, 124, 27, 24, 121, 9]),
  (⟨0, 1, 3, 10⟩, [2, 81, 174, 107, 63, 70, 148, 102, 184, 118, 39, 56, 18, 27, 180, 132, 61, 171, 42, 189, 135, 20, 86, 97, 88]),
  (⟨0, 1, 3, 11⟩, [2, 50, 6, 55, 148, 97, 63, 183, 37, 91, 177, 172, 33, 83, 29, 184, 124, 130, 43, 56, 127, 89, 61, 87, 9, 31]),
  (⟨0, 1, 3, 12⟩, [2, 8, 185, 178, 9, 18, 37, 98, 26, 61, 19, 97, 154, 182, 43, 177, 110, 190, 50, 108, 73, 109, 75, 121, 27, 117]),
  (⟨0, 1, 4, 0⟩, [0, 75, 48, 117, 61, 104, 97, 70, 95, 105, 21, 67, 2, 30, 91, 45, 142, 74, 109, 24, 58, 27, 29, 141]),
  (⟨0, 1, 4, 1⟩, [0, 3, 162, 182, 56, 101, 29, 95, 39, 90, 93, 8, 52, 116, 31, 183, 83, 2, 59, 108, 25, 147, 21, 66, 123]),
  (⟨0, 1, 4, 2⟩, [0, 105, 171, 127, 83, 95, 20, 90, 180, 93, 102, 41, 60, 36, 129, 144, 62, 110, 118, 128, 59, 30, 33, 39, 10, 85]),
  (⟨0, 1, 4, 3⟩, [10, 78, 40, 124, 98, 70, 72, 164, 110, 36, 41, 24, 83, 111, 30, 113, 74, 75, 97, 95, 148, 166, 60, 118, 21])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary005 = some boundary006 := by
  decide +kernel

def checked : CheckedChunk boundary005 boundary006 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk005
