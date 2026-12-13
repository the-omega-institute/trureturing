/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk002
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk002.checked
   digest: Chunk 002 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk002

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 1, 1, 3⟩, [1, 187, 16, 156, 27, 154, 119, 48, 186, 133, 96, 132, 62, 74, 136, 61, 43, 190, 78, 163, 8, 113, 30, 95]),
  (⟨0, 1, 1, 4⟩, [1, 86, 72, 154, 67, 32, 31, 101, 142, 45, 8, 73, 124, 183, 50, 121, 115, 144, 116, 146, 18, 42, 163, 16, 7, 20, 33, 113]),
  (⟨0, 1, 1, 5⟩, [1, 110, 128, 48, 6, 2, 102, 32, 88, 35, 23, 42, 177, 81, 25, 20, 93, 69, 78, 45, 156, 90, 98, 16, 136, 17]),
  (⟨0, 1, 1, 6⟩, [1, 91, 102, 99, 157, 8, 23, 184, 18, 174, 142, 190, 48, 124, 61, 89, 20, 125, 113, 101, 58, 43, 88, 96, 66]),
  (⟨0, 1, 1, 7⟩, [2, 154, 89, 86, 23, 39, 166, 73, 105, 18, 69, 139, 96, 124, 78, 41, 27, 52, 3, 83, 90, 144, 102, 146, 45, 125]),
  (⟨0, 1, 1, 8⟩, [1, 86, 91, 66, 59, 58, 3, 186, 50, 70, 96, 60, 102, 146, 64, 45, 125, 172, 6, 36, 9, 69, 139, 171, 33]),
  (⟨0, 1, 1, 9⟩, [3, 38, 153, 64, 133, 20, 30, 9, 102, 174, 39, 154, 46, 182, 172, 23, 130, 67, 98, 128, 8, 18, 32, 36, 59, 56]),
  (⟨0, 1, 1, 10⟩, [1, 110, 113, 72, 133, 154, 9, 125, 121, 23, 139, 56, 73, 86, 70, 33, 58, 102, 27, 35, 96, 148, 78, 25, 81]),
  (⟨0, 1, 1, 11⟩, [2, 117, 153, 56, 50, 9, 78, 146, 121, 14, 38, 88, 3, 70, 43, 66, 139, 31, 58, 60, 17, 72, 6, 35, 42, 74]),
  (⟨0, 1, 1, 12⟩, [2, 64, 125, 174, 25, 73, 184, 124, 20, 85, 115, 119, 30, 98, 83, 157, 60, 18, 154, 101, 74, 16, 58, 9, 78, 6])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary002 = some boundary003 := by
  decide +kernel

def checked : CheckedChunk boundary002 boundary003 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk002
