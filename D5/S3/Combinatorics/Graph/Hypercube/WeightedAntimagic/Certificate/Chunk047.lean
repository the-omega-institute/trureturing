/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk047
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk047.checked
   digest: Chunk 047 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk047

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 4, 6, 12⟩, [0, 32, 107, 42, 120, 75, 87, 24, 181, 77, 151, 49, 140, 154, 18, 160, 100, 50, 145, 5, 2, 12, 51, 39, 7, 43]),
  (⟨1, 4, 11, 0⟩, [2, 5, 153, 84, 35, 103, 124, 87, 125, 43, 140, 127, 164, 166, 24, 30, 119, 73, 34, 33, 175, 148, 44, 56, 188]),
  (⟨1, 4, 11, 1⟩, [0, 43, 54, 95, 21, 111, 23, 149, 159, 76, 84, 124, 123, 35, 148, 67, 30, 128, 79, 31, 82, 153, 112, 139, 26, 46, 58]),
  (⟨1, 4, 11, 2⟩, [0, 162, 147, 157, 26, 127, 89, 71, 170, 13, 120, 118, 18, 173, 44, 1, 115, 180, 182, 121, 10, 28, 64, 148, 2]),
  (⟨1, 4, 11, 3⟩, [0, 109, 46, 28, 81, 135, 32, 94, 48, 166, 159, 15, 108, 154, 23, 67, 157, 104, 1, 87, 29, 39, 13, 124]),
  (⟨1, 4, 11, 4⟩, [0, 142, 127, 5, 119, 96, 121, 18, 76, 159, 43, 169, 85, 67, 86, 162, 89, 2, 124, 186, 28, 94, 166, 10, 7]),
  (⟨1, 4, 11, 5⟩, [1, 54, 141, 7, 56, 109, 51, 159, 76, 36, 26, 29, 74, 64, 87, 125, 124, 111, 157, 24, 70, 23, 43, 95, 21, 110]),
  (⟨1, 4, 11, 6⟩, [2, 53, 153, 127, 64, 96, 155, 120, 104, 54, 18, 150, 103, 48, 106, 142, 6, 146, 79, 84, 13, 74, 166, 24, 28, 29]),
  (⟨1, 4, 11, 7⟩, [0, 165, 190, 35, 36, 166, 142, 95, 11, 15, 167, 109, 7, 56, 170, 64, 51, 104, 76, 2, 77, 180, 57, 110]),
  (⟨1, 4, 11, 8⟩, [0, 109, 31, 12, 170, 51, 11, 65, 110, 74, 61, 142, 135, 119, 34, 103, 35, 26, 24, 28, 29, 182, 95, 114, 10, 107])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary047 = some boundary048 := by
  decide +kernel

def checked : CheckedChunk boundary047 boundary048 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk047
