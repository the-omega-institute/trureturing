/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk023
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk023.checked
   digest: Chunk 023 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk023

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 10, 11⟩, [2, 125, 146, 135, 131, 4, 189, 122, 95, 180, 56, 147, 79, 90, 86, 70, 178, 152, 19, 3, 115, 6, 23, 140, 15]),
  (⟨1, 1, 10, 12⟩, [1, 88, 42, 29, 137, 4, 34, 39, 181, 9, 107, 140, 19, 65, 70, 108, 15, 18, 92, 115, 7, 63, 24, 94, 71]),
  (⟨1, 1, 11, 0⟩, [2, 171, 9, 150, 61, 56, 148, 72, 125, 166, 103, 154, 25, 107, 173, 132, 115, 34, 172, 140, 176, 39, 19, 84, 35, 18, 73]),
  (⟨1, 1, 11, 1⟩, [0, 17, 29, 172, 59, 4, 35, 170, 75, 10, 3, 83, 101, 171, 48, 91, 26, 34, 103, 190, 96, 47, 74, 28, 25, 33, 86]),
  (⟨1, 1, 11, 2⟩, [0, 148, 72, 130, 25, 155, 71, 107, 141, 27, 3, 83, 99, 88, 111, 10, 44, 105, 1, 23, 70, 146, 150, 28, 26]),
  (⟨1, 1, 11, 3⟩, [1, 39, 75, 83, 19, 140, 23, 29, 28, 87, 10, 105, 33, 58, 186, 96, 48, 144, 94, 183, 146, 138, 119, 6, 46]),
  (⟨1, 1, 11, 4⟩, [0, 99, 154, 107, 32, 92, 59, 162, 170, 15, 94, 79, 115, 183, 144, 180, 2, 19, 156, 110, 165, 12, 17, 164, 33, 48]),
  (⟨1, 1, 11, 5⟩, [1, 74, 33, 44, 32, 156, 82, 101, 56, 146, 23, 39, 170, 171, 29, 35, 139, 138, 144, 118, 43, 88, 25, 48]),
  (⟨1, 1, 11, 6⟩, [0, 36, 101, 125, 25, 147, 48, 84, 144, 27, 107, 82, 141, 115, 17, 92, 8, 73, 34, 12, 10, 32, 28, 33, 6, 79]),
  (⟨1, 1, 11, 7⟩, [0, 17, 29, 181, 138, 137, 125, 155, 35, 92, 3, 173, 58, 168, 28, 15, 23, 25, 71, 26, 78, 142, 151, 14, 80])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary023 = some boundary024 := by
  decide +kernel

def checked : CheckedChunk boundary023 boundary024 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk023
