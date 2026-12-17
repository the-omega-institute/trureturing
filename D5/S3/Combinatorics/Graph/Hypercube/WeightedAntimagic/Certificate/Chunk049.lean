/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk049
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk049.checked
   digest: Chunk 049 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk049

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 5, 8, 6⟩, [0, 66, 99, 28, 141, 112, 172, 104, 68, 89, 8, 93, 120, 146, 32, 63, 119, 67, 92, 34, 17, 14, 7, 9, 168]),
  (⟨1, 5, 8, 7⟩, [2, 153, 77, 92, 51, 165, 103, 126, 35, 25, 183, 145, 127, 182, 128, 98, 123, 7, 45, 99, 34, 188, 67, 13, 175]),
  (⟨1, 5, 8, 8⟩, [0, 87, 68, 124, 14, 104, 146, 132, 158, 2, 34, 122, 82, 141, 77, 131, 98, 135, 147, 39, 120, 65, 96, 1, 63]),
  (⟨1, 5, 8, 9⟩, [0, 93, 1, 10, 38, 35, 2, 147, 123, 65, 7, 135, 158, 47, 115, 109, 122, 23, 68, 39, 148, 9, 124, 6, 25, 46]),
  (⟨1, 5, 8, 10⟩, [1, 182, 23, 127, 30, 4, 137, 154, 87, 40, 46, 28, 148, 18, 73, 9, 89, 100, 147, 39, 91, 116, 51, 32, 8, 167]),
  (⟨1, 5, 8, 11⟩, [1, 140, 46, 98, 182, 25, 82, 165, 34, 120, 79, 39, 124, 24, 67, 175, 122, 121, 111, 135, 146, 190, 48, 62, 10]),
  (⟨1, 5, 8, 12⟩, [0, 1, 27, 30, 97, 106, 8, 77, 2, 6, 62, 10, 184, 190, 92, 81, 175, 66, 145, 32, 128, 38, 45, 7])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary049 = some (CubeBitset.full 28561) := by
  decide +kernel

def checked : CheckedChunk boundary049 (CubeBitset.full 28561) where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk049
