/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk035
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk035.checked
   digest: Chunk 035 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk035

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 11, 1⟩, [0, 105, 132, 74, 122, 47, 149, 176, 49, 115, 182, 82, 32, 171, 72, 154, 12, 181, 70, 75, 7, 150, 27, 1, 6, 25]),
  (⟨1, 2, 11, 2⟩, [0, 105, 146, 79, 141, 156, 178, 115, 27, 158, 24, 147, 123, 127, 1, 172, 184, 92, 77, 26, 13, 118, 8, 157, 48]),
  (⟨1, 2, 11, 3⟩, [0, 142, 99, 111, 19, 124, 150, 27, 29, 109, 180, 91, 123, 23, 70, 141, 10, 74, 96, 79, 76, 72, 95, 125]),
  (⟨1, 2, 11, 4⟩, [1, 51, 158, 96, 129, 7, 130, 99, 6, 154, 181, 165, 85, 49, 18, 86, 5, 25, 127, 33, 89, 77, 23, 29, 132, 11]),
  (⟨1, 2, 11, 5⟩, [1, 51, 29, 74, 171, 10, 106, 101, 91, 68, 140, 5, 142, 159, 82, 135, 129, 70, 124, 14, 24, 36, 134, 6, 13, 64]),
  (⟨1, 2, 11, 6⟩, [0, 130, 169, 125, 146, 27, 32, 158, 178, 123, 112, 24, 68, 186, 79, 157, 99, 139, 12, 19, 180, 3, 10, 53, 64, 18, 25, 132]),
  (⟨1, 2, 11, 7⟩, [0, 165, 105, 172, 82, 85, 92, 5, 11, 139, 3, 107, 180, 36, 13, 64, 23, 118, 171, 68, 158, 150, 25, 129, 32, 88]),
  (⟨1, 2, 11, 8⟩, [0, 105, 121, 70, 114, 73, 155, 109, 82, 24, 9, 149, 30, 182, 95, 111, 146, 33, 87, 165, 130, 18, 180, 23, 135]),
  (⟨1, 2, 11, 9⟩, [0, 99, 158, 186, 129, 121, 171, 96, 165, 166, 14, 56, 178, 39, 76, 109, 144, 11, 183, 19, 47, 6, 8, 53, 49]),
  (⟨1, 2, 11, 10⟩, [0, 14, 150, 26, 107, 5, 181, 24, 11, 7, 39, 88, 130, 53, 64, 36, 106, 85, 74, 101, 124, 160, 182, 147])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary035 = some boundary036 := by
  decide +kernel

def checked : CheckedChunk boundary035 boundary036 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk035
