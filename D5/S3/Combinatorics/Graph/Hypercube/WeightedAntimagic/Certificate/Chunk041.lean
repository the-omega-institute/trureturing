/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk041
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk041.checked
   digest: Chunk 041 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk041

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 3, 10, 4⟩, [6, 27, 84, 65, 21, 86, 98, 31, 62, 58, 107, 129, 61, 173, 96, 163, 108, 109, 70, 13, 103, 19, 17, 151, 40, 104, 51]),
  (⟨1, 3, 10, 5⟩, [2, 44, 70, 98, 6, 3, 89, 140, 163, 94, 8, 43, 29, 23, 111, 45, 5, 82, 104, 13, 64, 121, 68, 40, 73]),
  (⟨1, 3, 10, 6⟩, [2, 12, 129, 104, 70, 61, 96, 173, 51, 127, 31, 8, 151, 77, 98, 87, 168, 38, 44, 95, 148, 33, 45, 176, 53]),
  (⟨1, 3, 10, 7⟩, [2, 12, 45, 150, 171, 62, 23, 79, 140, 6, 180, 65, 131, 185, 146, 170, 95, 40, 175, 58, 24, 54, 138, 118]),
  (⟨1, 3, 10, 8⟩, [2, 163, 6, 89, 104, 45, 12, 125, 31, 114, 107, 68, 91, 152, 63, 40, 103, 11, 86, 18, 119, 33, 100, 159, 9]),
  (⟨1, 3, 10, 9⟩, [2, 12, 16, 78, 45, 91, 158, 90, 40, 95, 112, 51, 41, 162, 109, 31, 154, 64, 24, 188, 119, 15, 84, 135]),
  (⟨1, 3, 10, 10⟩, [3, 54, 166, 11, 23, 43, 9, 152, 61, 53, 98, 169, 38, 188, 170, 58, 86, 167, 59, 148, 5, 77, 31, 96, 150]),
  (⟨1, 3, 10, 11⟩, [2, 44, 6, 59, 148, 186, 151, 184, 181, 90, 38, 62, 64, 125, 121, 131, 9, 155, 5, 11, 16, 124, 46, 39, 12, 80]),
  (⟨1, 3, 10, 12⟩, [2, 44, 94, 54, 73, 18, 103, 16, 169, 28, 77, 15, 83, 5, 65, 124, 111, 119, 173, 4, 32, 71, 39, 168, 6, 8]),
  (⟨1, 3, 11, 0⟩, [2, 9, 150, 4, 135, 54, 24, 46, 168, 65, 97, 19, 146, 108, 27, 79, 72, 140, 119, 21, 44, 43, 95, 138, 87, 75])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary041 = some boundary042 := by
  decide +kernel

def checked : CheckedChunk boundary041 boundary042 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk041
