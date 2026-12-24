/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk045
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk045.checked
   digest: Chunk 045 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk045

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 4, 5, 5⟩, [6, 110, 44, 169, 80, 135, 29, 35, 49, 102, 46, 89, 61, 23, 185, 104, 138, 140, 30, 111, 26, 97, 40, 63, 134]),
  (⟨1, 4, 5, 6⟩, [2, 62, 70, 138, 80, 72, 67, 49, 165, 89, 6, 12, 43, 172, 66, 28, 101, 153, 63, 15, 45, 65, 35, 87, 61, 100]),
  (⟨1, 4, 5, 7⟩, [2, 62, 101, 140, 147, 176, 64, 87, 89, 189, 53, 134, 130, 34, 45, 151, 23, 42, 95, 5, 145, 50, 6, 35, 16, 24, 41]),
  (⟨1, 4, 5, 8⟩, [0, 103, 90, 42, 142, 31, 53, 45, 61, 147, 140, 97, 29, 49, 173, 185, 15, 170, 95, 56, 12, 120, 24, 26]),
  (⟨1, 4, 5, 9⟩, [0, 103, 95, 136, 185, 26, 49, 86, 102, 97, 130, 46, 186, 70, 110, 6, 155, 5, 40, 57, 28, 187, 45, 12, 16, 25, 56]),
  (⟨1, 4, 5, 10⟩, [0, 5, 24, 182, 67, 18, 56, 57, 121, 100, 40, 31, 96, 109, 39, 29, 151, 187, 185, 15, 80, 162, 41, 170, 125]),
  (⟨1, 4, 5, 11⟩, [2, 50, 185, 105, 125, 147, 165, 23, 111, 67, 181, 120, 159, 130, 186, 96, 62, 33, 61, 15, 109, 118, 12, 39, 16, 65]),
  (⟨1, 4, 5, 12⟩, [0, 169, 165, 24, 50, 108, 31, 54, 35, 6, 25, 77, 87, 142, 94, 42, 74, 57, 189, 44, 102, 80, 18, 49, 2, 12, 46]),
  (⟨1, 4, 6, 0⟩, [0, 49, 142, 63, 82, 183, 97, 24, 72, 18, 166, 33, 188, 77, 170, 100, 127, 112, 2, 5, 21, 136, 153, 146, 81]),
  (⟨1, 4, 6, 1⟩, [0, 100, 124, 113, 87, 61, 31, 153, 35, 30, 62, 149, 125, 36, 107, 114, 2, 66, 72, 67, 73, 115, 86, 34, 176, 5])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary045 = some boundary046 := by
  decide +kernel

def checked : CheckedChunk boundary045 boundary046 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk045
