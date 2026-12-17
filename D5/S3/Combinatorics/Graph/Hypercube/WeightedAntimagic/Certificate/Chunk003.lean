/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk003
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk003.checked
   digest: Chunk 003 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk003

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 1, 2, 0⟩, [0, 38, 75, 26, 113, 7, 42, 16, 25, 41, 163, 52, 178, 117, 125, 141, 162, 69, 74, 89, 95, 186, 146, 107, 73]),
  (⟨0, 1, 2, 1⟩, [0, 38, 2, 176, 75, 187, 50, 172, 190, 16, 105, 103, 162, 29, 181, 106, 7, 60, 31, 18, 184, 25, 156, 3, 19, 117]),
  (⟨0, 1, 2, 2⟩, [0, 103, 69, 121, 42, 8, 86, 153, 126, 7, 18, 133, 114, 108, 98, 165, 26, 46, 83, 1, 105, 135, 3, 67, 12]),
  (⟨0, 1, 2, 3⟩, [1, 30, 86, 8, 46, 6, 152, 189, 130, 96, 105, 60, 176, 27, 79, 19, 115, 67, 128, 93, 126, 14, 73, 17, 70, 172]),
  (⟨0, 1, 2, 4⟩, [1, 29, 146, 156, 117, 176, 2, 26, 130, 140, 18, 86, 31, 111, 56, 100, 121, 63, 24, 30, 70, 110, 129, 21, 16]),
  (⟨0, 1, 2, 5⟩, [1, 88, 154, 98, 151, 81, 50, 110, 64, 90, 55, 103, 111, 177, 133, 140, 35, 186, 56, 43, 40, 16, 69, 97, 24]),
  (⟨0, 1, 2, 6⟩, [0, 103, 29, 163, 86, 52, 62, 157, 125, 12, 178, 190, 66, 64, 97, 105, 177, 124, 30, 93, 95, 119, 18, 2, 24]),
  (⟨0, 1, 2, 7⟩, [0, 103, 126, 31, 24, 102, 119, 29, 186, 81, 107, 146, 109, 12, 89, 87, 174, 135, 142, 25, 152, 162, 14, 83, 26]),
  (⟨0, 1, 2, 8⟩, [0, 38, 30, 129, 2, 165, 135, 70, 69, 89, 111, 55, 164, 96, 62, 100, 110, 78, 3, 107, 151, 98, 50, 190, 6]),
  (⟨0, 1, 2, 9⟩, [0, 29, 187, 105, 52, 19, 142, 46, 124, 189, 26, 16, 24, 64, 38, 174, 181, 114, 135, 130, 75, 41, 18, 119, 8])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary003 = some boundary004 := by
  decide +kernel

def checked : CheckedChunk boundary003 boundary004 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk003
