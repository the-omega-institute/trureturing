/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk006
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk006.checked
   digest: Chunk 006 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk006

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 1, 4, 4⟩, [0, 30, 121, 111, 24, 89, 37, 104, 130, 60, 105, 59, 12, 144, 16, 21, 3, 124, 8, 74, 140, 101, 2, 23, 10, 33]),
  (⟨0, 1, 4, 5⟩, [2, 108, 171, 45, 59, 180, 70, 20, 186, 162, 12, 128, 152, 61, 156, 72, 85, 101, 93, 52, 33, 111, 3, 10, 135, 9]),
  (⟨0, 1, 4, 6⟩, [2, 45, 50, 115, 24, 95, 8, 165, 23, 25, 30, 189, 118, 85, 87, 10, 78, 101, 108, 111, 66, 75, 41, 110, 3, 36, 89]),
  (⟨0, 1, 4, 7⟩, [0, 178, 72, 165, 52, 29, 115, 139, 40, 56, 95, 101, 135, 104, 98, 33, 31, 141, 21, 16, 3, 23, 83, 110, 9, 10, 105]),
  (⟨0, 1, 4, 8⟩, [0, 30, 38, 135, 31, 110, 162, 118, 97, 70, 63, 104, 45, 74, 89, 48, 127, 164, 61, 36, 100, 8, 21, 185]),
  (⟨0, 1, 4, 9⟩, [0, 105, 142, 42, 41, 166, 56, 96, 135, 178, 154, 87, 55, 32, 148, 78, 59, 8, 165, 12, 101, 126, 20, 40, 85, 91]),
  (⟨0, 1, 4, 10⟩, [2, 174, 50, 98, 66, 154, 59, 12, 89, 127, 165, 20, 184, 8, 111, 164, 70, 90, 132, 182, 23, 129, 61, 25, 116, 42, 67]),
  (⟨0, 1, 4, 11⟩, [0, 42, 166, 70, 61, 96, 97, 75, 135, 3, 46, 102, 139, 93, 58, 173, 32, 189, 130, 66, 127, 105, 2, 25, 24, 72, 126]),
  (⟨0, 1, 4, 12⟩, [0, 83, 66, 101, 153, 117, 50, 147, 189, 39, 166, 100, 174, 12, 2, 8, 75, 182, 9, 154, 116, 23, 35, 108, 118]),
  (⟨0, 1, 5, 0⟩, [0, 187, 75, 45, 61, 166, 59, 189, 163, 30, 27, 43, 69, 129, 9, 173, 181, 36, 19, 25, 177, 24, 99, 66, 117])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary006 = some boundary007 := by
  decide +kernel

def checked : CheckedChunk boundary006 boundary007 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk006
