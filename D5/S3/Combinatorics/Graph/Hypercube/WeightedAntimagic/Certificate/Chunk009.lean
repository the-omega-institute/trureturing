/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk009
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk009.checked
   digest: Chunk 009 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk009

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 1, 6, 8⟩, [1, 107, 59, 33, 144, 104, 70, 69, 19, 97, 110, 108, 162, 183, 66, 152, 61, 89, 131, 10, 81, 128, 31, 6, 21, 35]),
  (⟨0, 1, 6, 9⟩, [0, 29, 98, 12, 30, 7, 180, 133, 128, 38, 9, 16, 132, 123, 83, 32, 23, 75, 116, 35, 59, 20, 21, 136, 31, 108, 131]),
  (⟨0, 1, 6, 10⟩, [1, 37, 95, 23, 36, 6, 64, 7, 16, 132, 35, 32, 25, 93, 182, 102, 12, 31, 110, 60, 116, 111, 123, 101, 90, 38]),
  (⟨0, 1, 6, 11⟩, [0, 70, 19, 107, 154, 124, 24, 151, 183, 31, 37, 7, 6, 114, 187, 93, 136, 25, 102, 9, 165, 38, 33, 89, 50, 103]),
  (⟨0, 1, 6, 12⟩, [0, 19, 162, 81, 40, 20, 89, 16, 59, 110, 42, 93, 64, 6, 83, 45, 12, 133, 127, 25, 90, 95, 172, 24]),
  (⟨0, 1, 12, 0⟩, [0, 63, 38, 66, 58, 37, 132, 50, 90, 162, 124, 35, 165, 45, 125, 113, 116, 152, 17, 64, 27, 148, 10, 25, 21, 55, 161]),
  (⟨0, 1, 12, 1⟩, [3, 144, 183, 147, 185, 19, 45, 55, 66, 41, 10, 148, 102, 56, 81, 117, 181, 26, 99, 40, 177, 36, 86, 178, 25, 30]),
  (⟨0, 1, 12, 2⟩, [0, 43, 46, 58, 161, 162, 61, 173, 103, 141, 163, 66, 136, 3, 131, 114, 27, 105, 30, 69, 178, 104, 109, 7, 85, 35]),
  (⟨0, 1, 12, 3⟩, [6, 27, 64, 79, 81, 78, 40, 104, 154, 61, 109, 147, 19, 48, 113, 130, 67, 21, 105, 86, 7, 23, 24, 103, 148, 161]),
  (⟨0, 1, 12, 4⟩, [0, 38, 63, 24, 152, 61, 96, 178, 14, 69, 173, 97, 109, 102, 148, 16, 101, 146, 23, 144, 35, 30, 113, 10, 111])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary009 = some boundary010 := by
  decide +kernel

def checked : CheckedChunk boundary009 boundary010 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk009
