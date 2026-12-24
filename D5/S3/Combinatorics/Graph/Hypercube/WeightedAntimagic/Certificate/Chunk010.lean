/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk010
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk010.checked
   digest: Chunk 010 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk010

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 1, 12, 5⟩, [3, 23, 37, 186, 16, 74, 41, 61, 24, 135, 88, 99, 140, 32, 90, 141, 55, 182, 114, 69, 40, 10, 48, 81, 6]),
  (⟨0, 1, 12, 6⟩, [0, 40, 88, 69, 81, 38, 46, 105, 99, 6, 78, 96, 91, 186, 95, 117, 102, 63, 66, 19, 62, 93, 173, 177]),
  (⟨1, 1, 1, 0⟩, [2, 73, 178, 83, 171, 116, 136, 145, 14, 147, 173, 118, 84, 164, 64, 100, 4, 150, 101, 50, 24, 167, 47, 48, 18, 35]),
  (⟨1, 1, 1, 1⟩, [1, 46, 163, 137, 190, 178, 62, 26, 167, 123, 90, 2, 101, 91, 82, 36, 33, 59, 128, 9, 50, 172, 157, 98, 3, 19]),
  (⟨1, 1, 1, 2⟩, [1, 128, 88, 146, 30, 81, 147, 16, 112, 144, 183, 64, 137, 113, 57, 47, 171, 33, 71, 156, 27, 14, 25, 39, 8]),
  (⟨1, 1, 1, 3⟩, [1, 74, 139, 80, 84, 17, 156, 14, 71, 72, 99, 73, 57, 112, 135, 36, 138, 91, 33, 75, 15, 110, 118, 147, 146, 18]),
  (⟨1, 1, 1, 4⟩, [1, 110, 18, 47, 183, 26, 33, 61, 136, 142, 163, 15, 56, 48, 80, 98, 74, 45, 85, 24, 119, 97, 30, 71, 7, 17]),
  (⟨1, 1, 1, 5⟩, [1, 88, 61, 146, 25, 80, 136, 111, 64, 118, 116, 78, 72, 35, 45, 27, 15, 14, 148, 26, 62, 32, 2, 3, 57, 108]),
  (⟨1, 1, 1, 6⟩, [1, 150, 65, 30, 89, 73, 178, 88, 129, 100, 38, 14, 139, 172, 57, 85, 36, 173, 58, 112, 62, 61, 108, 82, 101, 182, 74]),
  (⟨1, 1, 1, 7⟩, [2, 108, 45, 71, 78, 118, 84, 120, 7, 8, 113, 24, 50, 166, 97, 38, 83, 80, 16, 156, 102, 65, 119, 128, 18])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary010 = some boundary011 := by
  decide +kernel

def checked : CheckedChunk boundary010 boundary011 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk010
