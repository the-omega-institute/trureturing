/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk015
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk015.checked
   digest: Chunk 015 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk015

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 4, 9⟩, [0, 15, 45, 124, 91, 171, 40, 27, 163, 28, 23, 87, 111, 123, 131, 84, 2, 71, 62, 25, 12, 88, 166, 4, 8]),
  (⟨1, 1, 4, 10⟩, [0, 38, 141, 100, 156, 15, 9, 107, 83, 118, 113, 12, 111, 23, 39, 154, 79, 58, 59, 7, 131, 24, 1]),
  (⟨1, 1, 4, 11⟩, [2, 50, 35, 107, 59, 40, 120, 4, 131, 147, 180, 75, 85, 24, 23, 140, 98, 33, 61, 42, 70, 119, 135, 38, 123]),
  (⟨1, 1, 4, 12⟩, [0, 141, 32, 27, 164, 8, 183, 156, 63, 71, 107, 61, 120, 38, 65, 180, 89, 166, 29, 99, 15, 83, 118, 2, 12, 25, 58]),
  (⟨1, 1, 5, 0⟩, [0, 166, 173, 75, 45, 17, 147, 171, 170, 185, 102, 103, 113, 128, 87, 34, 12, 176, 141, 9, 82, 129, 27, 30]),
  (⟨1, 1, 5, 1⟩, [0, 87, 189, 166, 118, 61, 128, 31, 70, 19, 62, 86, 162, 155, 26, 129, 42, 25, 110, 48, 92, 142, 58, 172, 2]),
  (⟨1, 1, 5, 2⟩, [0, 44, 56, 23, 147, 71, 16, 128, 4, 165, 182, 120, 17, 43, 45, 19, 36, 113, 70, 135, 115, 164, 30, 26, 34, 42, 110]),
  (⟨1, 1, 5, 3⟩, [8, 103, 71, 140, 19, 36, 17, 92, 61, 34, 138, 64, 18, 48, 30, 164, 106, 87, 10, 123, 110, 96, 142, 75, 74, 93, 43]),
  (⟨1, 1, 5, 4⟩, [0, 103, 16, 156, 178, 173, 48, 74, 45, 94, 123, 110, 170, 38, 181, 132, 164, 59, 2, 33, 126, 115, 19, 65, 10]),
  (⟨1, 1, 5, 5⟩, [2, 26, 102, 56, 35, 140, 23, 73, 147, 65, 9, 29, 33, 57, 15, 116, 126, 16, 58, 110, 62, 74, 185, 27, 24])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary015 = some boundary016 := by
  decide +kernel

def checked : CheckedChunk boundary015 boundary016 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk015
