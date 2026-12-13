/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk001
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk001.checked
   digest: Chunk 001 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk001

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 0, 1, 6⟩, [0, 46, 168, 61, 80, 102, 78, 174, 45, 135, 53, 43, 14, 54, 103, 26, 186, 125, 35, 57, 98, 11, 101, 117, 1, 77]),
  (⟨0, 0, 1, 7⟩, [0, 148, 190, 168, 5, 130, 159, 65, 11, 141, 136, 89, 45, 182, 27, 84, 69, 117, 43, 52, 3, 38, 80, 16, 160, 96, 134]),
  (⟨0, 0, 1, 8⟩, [0, 46, 5, 190, 124, 25, 154, 49, 117, 64, 119, 93, 170, 38, 53, 45, 135, 27, 3, 8, 54, 74, 148, 18, 52]),
  (⟨0, 0, 1, 9⟩, [0, 46, 141, 52, 76, 118, 124, 174, 70, 189, 171, 101, 119, 30, 59, 144, 165, 96, 98, 133, 43, 132, 14, 31, 86]),
  (⟨0, 0, 1, 10⟩, [2, 125, 163, 35, 31, 168, 45, 86, 75, 162, 27, 146, 8, 159, 26, 38, 95, 148, 25, 18, 154, 4, 130, 56, 3, 22]),
  (⟨0, 0, 1, 11⟩, [0, 43, 133, 22, 83, 3, 174, 1, 18, 69, 101, 38, 49, 77, 159, 96, 118, 54, 152, 183, 16, 53, 168, 5, 14, 70]),
  (⟨0, 0, 1, 12⟩, [0, 3, 45, 118, 162, 159, 132, 137, 60, 190, 2, 4, 115, 69, 84, 117, 182, 157, 183, 128, 17, 49, 18, 8, 95, 16]),
  (⟨0, 1, 1, 0⟩, [1, 42, 187, 46, 154, 27, 73, 99, 2, 64, 38, 14, 50, 39, 90, 91, 156, 93, 95, 70, 48, 58, 89, 20, 41, 75]),
  (⟨0, 1, 1, 1⟩, [1, 3, 146, 67, 115, 105, 86, 7, 41, 2, 90, 52, 83, 59, 32, 36, 74, 102, 96, 42, 9, 62, 103, 39, 30]),
  (⟨0, 1, 1, 2⟩, [1, 128, 27, 58, 130, 17, 43, 67, 7, 30, 146, 95, 31, 50, 117, 174, 115, 153, 66, 157, 144, 72, 139])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary001 = some boundary002 := by
  decide +kernel

def checked : CheckedChunk boundary001 boundary002 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk001
