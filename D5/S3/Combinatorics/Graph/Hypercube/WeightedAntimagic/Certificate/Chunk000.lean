/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk000
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk000.checked
   digest: Chunk 000 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk000

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 0, 0, 0⟩, [8, 161, 166, 106, 177, 11, 171, 160, 19, 151, 51, 178, 29, 36, 100, 91, 58, 101, 5, 79, 118, 69, 22, 128, 1]),
  (⟨0, 0, 0, 1⟩, [3, 58, 50, 28, 125, 151, 8, 77, 73, 49, 157, 140, 119, 43, 64, 108, 81, 72, 26, 39, 166, 45, 16]),
  (⟨0, 0, 1, 0⟩, [0, 63, 43, 5, 7, 101, 17, 128, 70, 152, 45, 4, 115, 27, 54, 170, 35, 88, 65, 177, 30, 2, 39, 165, 11]),
  (⟨0, 0, 1, 1⟩, [0, 22, 148, 57, 54, 147, 55, 69, 83, 14, 16, 1, 3, 117, 18, 77, 115, 39, 75, 27, 96, 118, 4, 136, 177, 73]),
  (⟨0, 0, 1, 2⟩, [1, 43, 174, 46, 27, 133, 83, 102, 26, 165, 7, 61, 81, 22, 156, 93, 55, 52, 70, 17, 115, 57, 118, 31]),
  (⟨0, 0, 1, 3⟩, [1, 158, 118, 189, 69, 31, 110, 64, 76, 80, 30, 96, 90, 17, 83, 188, 148, 49, 81, 183, 53, 134, 62, 60, 70]),
  (⟨0, 0, 1, 4⟩, [0, 27, 22, 43, 86, 49, 186, 62, 160, 74, 14, 146, 110, 4, 80, 133, 78, 130, 84, 125, 72, 18, 16, 51, 25]),
  (⟨0, 0, 1, 5⟩, [1, 170, 93, 54, 61, 26, 72, 89, 50, 136, 188, 134, 113, 52, 56, 141, 158, 148, 45, 55, 152, 14, 96, 78, 17])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) 0 = some boundary001 := by
  decide +kernel

def checked : CheckedChunk 0 boundary001 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk000
