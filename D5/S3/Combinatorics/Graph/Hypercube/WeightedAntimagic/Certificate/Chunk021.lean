/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk021
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk021.checked
   digest: Chunk 021 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk021

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 9, 4⟩, [2, 24, 123, 155, 176, 164, 34, 103, 73, 96, 170, 15, 6, 59, 47, 171, 138, 74, 65, 105, 156, 119, 122, 14, 26, 30, 32]),
  (⟨1, 1, 9, 5⟩, [1, 116, 90, 157, 43, 79, 97, 98, 15, 56, 42, 16, 34, 99, 2, 91, 142, 39, 40, 92, 108, 9, 32, 58, 72, 7, 25]),
  (⟨1, 1, 9, 6⟩, [1, 97, 92, 123, 6, 112, 34, 43, 118, 32, 157, 72, 100, 58, 30, 2, 18, 25, 36, 10, 26, 14, 23, 96, 24]),
  (⟨1, 1, 9, 7⟩, [2, 131, 6, 183, 98, 24, 164, 3, 64, 79, 180, 71, 25, 99, 103, 156, 92, 120, 14, 17, 26, 78, 90, 87, 96]),
  (⟨1, 1, 9, 8⟩, [1, 97, 48, 98, 148, 57, 38, 112, 56, 105, 23, 86, 189, 136, 181, 2, 101, 80, 139, 6, 14, 171, 83, 3, 36]),
  (⟨1, 1, 9, 9⟩, [1, 100, 39, 30, 189, 78, 118, 186, 146, 136, 46, 172, 57, 94, 98, 122, 91, 85, 106, 4, 128, 3, 7, 152, 2, 10]),
  (⟨1, 1, 9, 10⟩, [1, 148, 178, 101, 182, 185, 146, 92, 172, 140, 36, 16, 176, 166, 50, 7, 42, 46, 80, 58, 72, 181, 88]),
  (⟨1, 1, 9, 11⟩, [2, 50, 24, 154, 9, 86, 181, 18, 71, 34, 46, 56, 94, 139, 19, 6, 25, 4, 186, 42, 119, 97, 26, 90]),
  (⟨1, 1, 9, 12⟩, [1, 150, 112, 34, 10, 152, 105, 17, 46, 6, 16, 181, 75, 162, 32, 86, 74, 140, 25, 45, 80, 38, 118, 103, 167]),
  (⟨1, 1, 10, 0⟩, [0, 42, 129, 162, 152, 30, 146, 124, 87, 119, 116, 189, 93, 12, 64, 118, 90, 95, 167, 4, 84, 71, 113, 154, 18, 43])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary021 = some boundary022 := by
  decide +kernel

def checked : CheckedChunk boundary021 boundary022 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk021
