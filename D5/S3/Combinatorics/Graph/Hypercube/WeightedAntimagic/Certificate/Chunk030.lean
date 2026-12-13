/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk030
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk030.checked
   digest: Chunk 030 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk030

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 6, 3⟩, [0, 70, 142, 136, 43, 134, 164, 105, 163, 166, 19, 171, 96, 39, 61, 40, 18, 1, 31, 146, 62, 21, 36, 67, 30]),
  (⟨1, 2, 6, 4⟩, [1, 51, 16, 90, 142, 97, 29, 102, 166, 82, 129, 12, 25, 164, 76, 110, 35, 8, 48, 92, 9, 38, 124, 31, 7, 36]),
  (⟨1, 2, 6, 5⟩, [1, 51, 86, 159, 35, 36, 21, 171, 116, 32, 92, 97, 56, 181, 23, 99, 111, 76, 10, 105, 12, 106, 166, 162, 7, 48]),
  (⟨1, 2, 6, 6⟩, [0, 175, 27, 7, 126, 67, 93, 51, 9, 134, 1, 33, 152, 38, 91, 19, 10, 116, 132, 24, 75, 18, 41, 95, 73, 141]),
  (⟨1, 2, 6, 7⟩, [0, 105, 42, 142, 90, 182, 155, 43, 91, 19, 166, 25, 124, 81, 132, 102, 151, 59, 164, 127, 82, 8, 165, 56]),
  (⟨1, 2, 6, 8⟩, [1, 91, 159, 160, 106, 124, 18, 166, 126, 31, 96, 162, 151, 59, 9, 48, 27, 100, 10, 140, 154, 73, 112, 61, 70]),
  (⟨1, 2, 6, 9⟩, [0, 38, 10, 160, 182, 129, 21, 76, 48, 16, 23, 186, 87, 121, 123, 63, 12, 9, 61, 89, 75, 132, 1, 35, 33, 62]),
  (⟨1, 2, 6, 10⟩, [0, 141, 175, 8, 67, 36, 178, 124, 63, 128, 91, 74, 121, 40, 75, 42, 38, 136, 102, 7, 16, 73, 18, 30, 95, 29, 53]),
  (⟨1, 2, 6, 11⟩, [1, 159, 49, 63, 23, 48, 7, 146, 97, 140, 18, 142, 181, 125, 185, 162, 178, 35, 54, 25, 90, 53, 81, 61, 82]),
  (⟨1, 2, 6, 12⟩, [0, 27, 25, 68, 166, 165, 86, 92, 106, 127, 73, 151, 30, 62, 32, 87, 24, 159, 181, 36, 77, 54, 111, 93, 21, 97])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary030 = some boundary031 := by
  decide +kernel

def checked : CheckedChunk boundary030 boundary031 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk030
