/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk040
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk040.checked
   digest: Chunk 040 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk040

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 3, 5, 12⟩, [2, 185, 83, 94, 86, 165, 169, 49, 176, 184, 97, 134, 189, 63, 138, 151, 168, 141, 43, 101, 8, 9, 135, 118, 27]),
  (⟨1, 3, 9, 0⟩, [2, 185, 71, 50, 186, 151, 163, 45, 40, 123, 127, 162, 167, 82, 138, 105, 189, 103, 61, 120, 187, 109, 54, 14, 5]),
  (⟨1, 3, 9, 1⟩, [2, 54, 162, 104, 127, 150, 96, 181, 99, 58, 75, 163, 14, 61, 71, 59, 12, 82, 166, 33, 186, 105, 5, 13]),
  (⟨1, 3, 9, 2⟩, [2, 54, 98, 105, 71, 19, 9, 158, 41, 160, 49, 88, 170, 16, 21, 67, 180, 185, 83, 6, 109, 93, 169, 58, 4, 17]),
  (⟨1, 3, 9, 4⟩, [6, 65, 61, 103, 17, 43, 163, 75, 92, 138, 71, 149, 156, 160, 29, 58, 80, 32, 72, 33, 98, 180, 19, 79, 97, 28]),
  (⟨1, 3, 9, 7⟩, [2, 45, 86, 78, 118, 71, 17, 43, 188, 58, 101, 158, 88, 41, 108, 76, 57, 40, 120, 103, 170, 109, 12, 28, 68]),
  (⟨1, 3, 10, 0⟩, [4, 151, 186, 62, 83, 17, 57, 87, 9, 58, 63, 53, 11, 154, 129, 59, 5, 152, 18, 90, 105, 140, 8, 24, 45]),
  (⟨1, 3, 10, 1⟩, [2, 163, 58, 54, 159, 138, 112, 180, 32, 141, 45, 86, 40, 156, 29, 127, 111, 121, 146, 162, 64, 98, 158, 12, 5]),
  (⟨1, 3, 10, 2⟩, [2, 58, 163, 18, 125, 70, 68, 111, 155, 62, 71, 9, 105, 152, 180, 135, 131, 27, 11, 100, 23, 94, 8, 151, 16, 24]),
  (⟨1, 3, 10, 3⟩, [3, 76, 119, 185, 136, 166, 129, 114, 29, 158, 43, 118, 86, 28, 153, 120, 125, 57, 156, 91, 70, 96, 181, 8])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary040 = some boundary041 := by
  decide +kernel

def checked : CheckedChunk boundary040 boundary041 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk040
