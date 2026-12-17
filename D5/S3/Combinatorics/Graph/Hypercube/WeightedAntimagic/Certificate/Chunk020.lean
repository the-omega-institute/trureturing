/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk020
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk020.checked
   digest: Chunk 020 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk020

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 8, 7⟩, [0, 165, 183, 128, 85, 110, 26, 154, 139, 90, 23, 107, 2, 17, 45, 122, 24, 43, 129, 34, 103, 38, 7, 168, 101, 79]),
  (⟨1, 1, 8, 8⟩, [0, 165, 102, 146, 101, 140, 1, 168, 42, 89, 100, 65, 110, 186, 30, 27, 84, 2, 35, 40, 80, 4, 57, 167, 19]),
  (⟨1, 1, 8, 9⟩, [0, 19, 89, 87, 71, 10, 167, 23, 7, 189, 35, 96, 2, 4, 135, 176, 9, 102, 38, 48, 139, 28, 73, 30, 82, 6]),
  (⟨1, 1, 8, 10⟩, [1, 182, 146, 131, 98, 163, 18, 176, 147, 63, 70, 189, 145, 24, 82, 90, 116, 100, 23, 47, 96, 118, 87, 183]),
  (⟨1, 1, 8, 11⟩, [4, 80, 50, 62, 24, 31, 35, 84, 146, 23, 85, 58, 32, 47, 70, 65, 7, 79, 57, 152, 189, 130, 42, 9, 71, 18]),
  (⟨1, 1, 8, 12⟩, [0, 19, 100, 70, 65, 10, 2, 182, 141, 24, 170, 8, 85, 48, 116, 103, 96, 50, 63, 115, 28, 31, 140, 30, 42]),
  (⟨1, 1, 9, 0⟩, [2, 50, 40, 136, 30, 61, 164, 65, 162, 26, 42, 56, 75, 166, 72, 64, 101, 34, 47, 103, 25, 58, 14, 48, 18, 116, 17]),
  (⟨1, 1, 9, 1⟩, [1, 16, 182, 163, 36, 32, 74, 7, 93, 83, 170, 10, 28, 9, 59, 96, 47, 181, 72, 126, 166, 99, 58, 144, 40]),
  (⟨1, 1, 9, 2⟩, [1, 128, 116, 43, 9, 88, 47, 98, 86, 83, 3, 172, 19, 123, 36, 171, 34, 108, 32, 6, 87, 18, 122, 23, 45]),
  (⟨1, 1, 9, 3⟩, [1, 100, 118, 3, 98, 57, 157, 136, 189, 108, 183, 71, 10, 166, 40, 123, 46, 112, 180, 14, 120, 126, 155, 106, 152, 139])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary020 = some boundary021 := by
  decide +kernel

def checked : CheckedChunk boundary020 boundary021 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk020
