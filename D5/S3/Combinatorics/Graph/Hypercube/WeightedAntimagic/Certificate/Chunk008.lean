/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk008
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk008.checked
   digest: Chunk 008 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk008

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 1, 5, 11⟩, [0, 46, 66, 166, 88, 83, 38, 140, 61, 89, 69, 74, 116, 18, 97, 153, 117, 119, 121, 186, 60, 176, 32, 25, 70, 87]),
  (⟨0, 1, 5, 12⟩, [0, 46, 189, 66, 69, 147, 31, 118, 20, 43, 45, 162, 110, 35, 187, 61, 16, 105, 40, 100, 106, 29, 182, 8, 25]),
  (⟨0, 1, 6, 0⟩, [0, 148, 63, 66, 50, 103, 41, 116, 29, 101, 162, 187, 38, 35, 133, 20, 111, 113, 69, 59, 165, 42, 1, 7, 107, 36]),
  (⟨0, 1, 6, 1⟩, [0, 83, 38, 81, 59, 144, 123, 103, 40, 172, 86, 69, 18, 21, 32, 176, 52, 17, 131, 60, 62, 148, 108]),
  (⟨0, 1, 6, 2⟩, [0, 129, 146, 52, 73, 9, 32, 102, 99, 26, 111, 114, 30, 132, 189, 33, 23, 171, 69, 18, 165, 113, 121, 7]),
  (⟨0, 1, 6, 3⟩, [1, 110, 48, 107, 180, 176, 151, 99, 24, 60, 7, 64, 42, 89, 98, 10, 93, 62, 103, 21, 30, 36, 45, 111, 29]),
  (⟨0, 1, 6, 4⟩, [0, 38, 132, 24, 59, 7, 171, 69, 151, 10, 39, 48, 90, 110, 136, 16, 60, 104, 18, 89, 45, 113, 70, 12, 17]),
  (⟨0, 1, 6, 5⟩, [1, 110, 48, 116, 101, 93, 70, 40, 12, 173, 19, 39, 3, 154, 171, 98, 6, 151, 99, 58, 106, 9, 23, 83, 90]),
  (⟨0, 1, 6, 6⟩, [0, 66, 37, 127, 1, 18, 86, 10, 50, 176, 108, 40, 58, 124, 116, 69, 38, 123, 41, 93, 52, 62, 148, 26, 63]),
  (⟨0, 1, 6, 7⟩, [0, 129, 81, 136, 182, 69, 21, 101, 176, 86, 165, 23, 181, 121, 144, 38, 123, 125, 114, 7, 9, 90, 10, 52, 26, 60])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary008 = some boundary009 := by
  decide +kernel

def checked : CheckedChunk boundary008 boundary009 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk008
