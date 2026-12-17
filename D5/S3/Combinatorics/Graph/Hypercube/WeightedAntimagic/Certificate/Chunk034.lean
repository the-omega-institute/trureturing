/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk034
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk034.checked
   digest: Chunk 034 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk034

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 10, 4⟩, [1, 51, 42, 61, 31, 8, 5, 99, 6, 7, 77, 162, 56, 166, 14, 97, 138, 23, 154, 62, 155, 58, 181, 18, 13, 71]),
  (⟨1, 2, 10, 5⟩, [3, 98, 96, 51, 91, 72, 100, 138, 79, 62, 158, 118, 146, 5, 30, 23, 157, 106, 68, 140, 10, 87, 142, 14]),
  (⟨1, 2, 10, 6⟩, [0, 27, 150, 112, 141, 18, 43, 7, 125, 126, 58, 1, 11, 19, 9, 41, 184, 24, 95, 175, 64, 134, 146, 32, 61]),
  (⟨1, 2, 10, 7⟩, [0, 163, 138, 130, 89, 182, 18, 112, 8, 39, 105, 115, 153, 166, 88, 32, 158, 41, 175, 47, 157, 59, 68, 51, 14]),
  (⟨1, 2, 10, 8⟩, [0, 87, 127, 21, 76, 158, 24, 96, 72, 173, 138, 93, 130, 73, 16, 100, 156, 61, 14, 185, 152, 6, 59, 128, 1, 11]),
  (⟨1, 2, 10, 9⟩, [0, 14, 148, 109, 93, 10, 182, 21, 128, 64, 23, 87, 73, 152, 41, 112, 54, 127, 16, 136, 30, 6, 68, 51, 88, 9]),
  (⟨1, 2, 10, 10⟩, [0, 14, 140, 49, 156, 83, 160, 77, 163, 95, 141, 114, 1, 8, 27, 154, 130, 190, 63, 59, 16, 24, 23, 7, 9]),
  (⟨1, 2, 10, 11⟩, [1, 180, 124, 146, 176, 189, 5, 91, 68, 184, 105, 42, 116, 49, 6, 19, 125, 111, 64, 11, 114, 59, 88, 81, 7, 10]),
  (⟨1, 2, 10, 12⟩, [3, 63, 169, 46, 154, 6, 151, 106, 9, 150, 114, 89, 136, 112, 140, 30, 88, 166, 7, 42, 185, 19, 164, 27]),
  (⟨1, 2, 11, 0⟩, [5, 154, 43, 18, 49, 35, 13, 59, 72, 115, 172, 47, 124, 30, 54, 160, 127, 87, 77, 107, 178, 75, 9, 112, 25])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary034 = some boundary035 := by
  decide +kernel

def checked : CheckedChunk boundary034 boundary035 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk034
