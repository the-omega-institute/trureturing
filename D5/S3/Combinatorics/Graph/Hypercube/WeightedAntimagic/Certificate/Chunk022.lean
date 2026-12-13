/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk022
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk022.checked
   digest: Chunk 022 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk022

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 10, 1⟩, [0, 150, 112, 100, 129, 186, 189, 58, 131, 157, 38, 178, 28, 10, 98, 125, 62, 42, 142, 2, 27, 122, 70, 17, 63, 1, 47]),
  (⟨1, 1, 10, 2⟩, [0, 87, 141, 24, 30, 81, 28, 65, 152, 9, 1, 23, 102, 108, 34, 178, 70, 79, 8, 32, 146, 7, 4, 57, 33]),
  (⟨1, 1, 10, 3⟩, [1, 91, 156, 72, 105, 129, 146, 65, 29, 7, 43, 135, 142, 34, 19, 28, 140, 180, 62, 130, 39, 3, 23, 38, 64]),
  (⟨1, 1, 10, 4⟩, [0, 103, 70, 100, 6, 8, 78, 162, 115, 107, 44, 176, 47, 98, 32, 141, 94, 96, 31, 152, 72, 92, 29, 155, 33, 42]),
  (⟨1, 1, 10, 5⟩, [2, 3, 58, 108, 80, 131, 79, 119, 64, 152, 86, 17, 43, 167, 40, 113, 124, 170, 14, 34, 70, 91, 23, 63, 39]),
  (⟨1, 1, 10, 6⟩, [0, 43, 141, 12, 18, 17, 172, 176, 89, 88, 142, 168, 29, 166, 112, 87, 106, 63, 33, 92, 97, 70, 57, 8]),
  (⟨1, 1, 10, 7⟩, [0, 166, 12, 79, 125, 146, 182, 39, 141, 29, 92, 140, 129, 181, 87, 180, 115, 4, 108, 32, 112, 2, 6, 43]),
  (⟨1, 1, 10, 8⟩, [0, 129, 87, 42, 12, 136, 186, 73, 31, 178, 130, 116, 29, 84, 40, 47, 96, 78, 103, 80, 10, 71, 57, 28, 2, 86]),
  (⟨1, 1, 10, 9⟩, [0, 19, 100, 6, 189, 95, 115, 112, 178, 88, 168, 171, 4, 7, 56, 156, 176, 31, 167, 43, 163, 38, 90, 130]),
  (⟨1, 1, 10, 10⟩, [0, 141, 43, 24, 80, 57, 14, 84, 164, 4, 154, 92, 147, 16, 39, 176, 144, 27, 111, 139, 156, 9, 28, 12])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary022 = some boundary023 := by
  decide +kernel

def checked : CheckedChunk boundary022 boundary023 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk022
