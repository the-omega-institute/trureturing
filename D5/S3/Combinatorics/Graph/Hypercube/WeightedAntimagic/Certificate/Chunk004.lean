/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk004
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk004.checked
   digest: Chunk 004 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk004

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨0, 1, 2, 10⟩, [2, 81, 146, 27, 18, 63, 111, 106, 67, 24, 174, 187, 107, 124, 163, 6, 102, 185, 98, 60, 89, 52, 125, 50, 121]),
  (⟨0, 1, 2, 11⟩, [0, 165, 133, 24, 17, 29, 151, 102, 106, 128, 87, 163, 107, 131, 63, 18, 88, 187, 46, 74, 75, 38, 25, 35, 129, 42, 105]),
  (⟨0, 1, 2, 12⟩, [0, 27, 42, 164, 133, 6, 174, 128, 86, 50, 16, 176, 107, 3, 157, 189, 110, 8, 60, 108, 109, 35, 25, 89, 2, 29, 40]),
  (⟨0, 1, 3, 0⟩, [2, 24, 48, 99, 73, 181, 97, 144, 87, 151, 63, 69, 89, 59, 85, 165, 166, 45, 21, 100, 37, 39, 58, 70, 14, 20]),
  (⟨0, 1, 3, 1⟩, [2, 81, 63, 184, 8, 121, 171, 79, 56, 98, 52, 62, 59, 32, 101, 21, 66, 144, 42, 9, 36, 3, 19, 164, 18, 20]),
  (⟨0, 1, 3, 2⟩, [3, 165, 107, 50, 161, 118, 102, 154, 142, 37, 6, 121, 59, 136, 70, 7, 171, 117, 58, 85, 164, 14, 60, 66, 12]),
  (⟨0, 1, 3, 3⟩, [6, 172, 187, 174, 136, 110, 126, 29, 157, 130, 164, 31, 36, 79, 124, 132, 18, 183, 98, 7, 115, 27, 118, 20, 33, 24, 52]),
  (⟨0, 1, 3, 4⟩, [2, 176, 165, 8, 108, 78, 102, 132, 7, 131, 157, 184, 117, 37, 182, 86, 56, 144, 33, 115, 181, 185, 124, 12, 48]),
  (⟨0, 1, 3, 5⟩, [2, 119, 187, 26, 74, 118, 52, 151, 154, 19, 37, 42, 72, 130, 136, 9, 64, 98, 33, 85, 27, 78, 97, 20, 6]),
  (⟨0, 1, 3, 6⟩, [3, 126, 110, 97, 6, 43, 75, 180, 141, 70, 24, 163, 118, 61, 63, 113, 62, 85, 29, 26, 50, 8, 89, 37, 52, 69])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary004 = some boundary005 := by
  decide +kernel

def checked : CheckedChunk boundary004 boundary005 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk004
