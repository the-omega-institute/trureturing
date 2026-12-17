/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk007
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk007.checked
   digest: Chunk 007 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk007

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 1, 5, 1⟩, [0, 40, 38, 178, 33, 117, 27, 121, 18, 48, 7, 113, 8, 41, 164, 146, 102, 136, 39, 63, 42, 1, 69, 70, 127]),
  (⟨0, 1, 5, 2⟩, [0, 128, 95, 25, 90, 136, 20, 111, 99, 102, 147, 117, 19, 165, 83, 41, 157, 185, 73, 23, 171, 10, 162, 126]),
  (⟨0, 1, 5, 3⟩, [1, 73, 31, 75, 128, 165, 110, 29, 8, 20, 108, 87, 45, 70, 186, 89, 42, 104, 38, 61, 36, 115, 86, 14, 30]),
  (⟨0, 1, 5, 4⟩, [0, 38, 73, 178, 187, 10, 117, 25, 2, 74, 18, 136, 90, 86, 12, 104, 20, 161, 151, 132, 176, 45, 59, 56, 100, 16]),
  (⟨0, 1, 5, 5⟩, [1, 73, 33, 184, 56, 181, 40, 100, 23, 42, 108, 41, 140, 69, 146, 136, 83, 156, 37, 118, 102, 14, 123, 9]),
  (⟨0, 1, 5, 6⟩, [0, 66, 93, 178, 75, 70, 36, 48, 12, 104, 125, 45, 151, 131, 8, 87, 111, 2, 176, 96, 186, 20, 1, 10, 89]),
  (⟨0, 1, 5, 7⟩, [2, 104, 166, 45, 173, 186, 176, 96, 27, 10, 178, 185, 115, 102, 9, 151, 18, 182, 146, 32, 56, 72, 88, 16, 7, 23]),
  (⟨0, 1, 5, 8⟩, [0, 31, 38, 75, 40, 81, 30, 185, 9, 189, 10, 151, 33, 62, 121, 12, 104, 69, 128, 181, 16, 87, 67, 60, 14, 48]),
  (⟨0, 1, 5, 9⟩, [0, 105, 126, 178, 177, 121, 16, 89, 40, 32, 100, 29, 108, 139, 104, 19, 42, 85, 8, 41, 66, 31, 72, 127, 14, 83]),
  (⟨0, 1, 5, 10⟩, [1, 37, 48, 63, 70, 38, 9, 61, 125, 56, 190, 83, 141, 135, 93, 7, 24, 66, 73, 187, 23, 106, 189, 20])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary007 = some boundary008 := by
  decide +kernel

def checked : CheckedChunk boundary007 boundary008 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk007
