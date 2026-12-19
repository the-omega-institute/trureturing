/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk039
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk039.checked
   digest: Chunk 039 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk039

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 3, 5, 2⟩, [2, 83, 109, 176, 59, 39, 162, 180, 24, 121, 43, 71, 151, 27, 6, 94, 125, 3, 93, 70, 95, 134, 50, 85, 165, 44]),
  (⟨1, 3, 5, 3⟩, [3, 123, 19, 59, 132, 171, 95, 92, 138, 41, 85, 118, 76, 32, 98, 62, 28, 64, 31, 61, 169, 8, 165, 58, 18, 29]),
  (⟨1, 3, 5, 4⟩, [6, 127, 65, 173, 129, 187, 123, 159, 148, 50, 24, 15, 144, 97, 58, 73, 9, 166, 93, 183, 132, 151, 84, 19, 27]),
  (⟨1, 3, 5, 5⟩, [2, 86, 9, 108, 165, 135, 39, 61, 169, 93, 63, 36, 43, 138, 68, 151, 41, 12, 15, 44, 137, 186, 90, 5, 6, 29]),
  (⟨1, 3, 5, 6⟩, [2, 64, 31, 151, 147, 19, 132, 134, 108, 165, 186, 63, 101, 83, 100, 38, 49, 127, 84, 51, 15, 129, 62, 3]),
  (⟨1, 3, 5, 7⟩, [2, 45, 62, 65, 6, 136, 95, 121, 84, 97, 39, 35, 171, 108, 32, 118, 63, 101, 46, 59, 138, 173, 41]),
  (⟨1, 3, 5, 8⟩, [3, 65, 186, 183, 85, 12, 94, 48, 95, 104, 73, 31, 77, 5, 9, 46, 173, 49, 100, 67, 180, 84, 86, 15]),
  (⟨1, 3, 5, 9⟩, [2, 45, 90, 62, 172, 89, 77, 65, 109, 162, 24, 96, 118, 70, 132, 100, 167, 27, 31, 68, 35, 140, 5, 18, 28]),
  (⟨1, 3, 5, 10⟩, [4, 147, 27, 184, 9, 100, 165, 83, 38, 76, 98, 58, 73, 68, 104, 166, 159, 49, 167, 51, 53, 67, 172, 96]),
  (⟨1, 3, 5, 11⟩, [2, 18, 132, 155, 90, 85, 58, 44, 19, 59, 39, 29, 168, 84, 92, 46, 165, 127, 9, 94, 123, 148, 67, 181, 50])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary039 = some boundary040 := by
  decide +kernel

def checked : CheckedChunk boundary039 boundary040 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk039
