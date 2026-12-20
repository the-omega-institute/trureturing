/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk017
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk017.checked
   digest: Chunk 017 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk017

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 6, 3⟩, [1, 128, 105, 108, 183, 107, 120, 94, 181, 10, 48, 63, 62, 18, 44, 19, 140, 36, 3, 95, 190, 29, 34, 30, 126]),
  (⟨1, 1, 6, 4⟩, [0, 70, 7, 2, 45, 44, 33, 32, 16, 89, 182, 10, 62, 90, 183, 130, 1, 30, 92, 6, 36, 173, 97, 152]),
  (⟨1, 1, 6, 5⟩, [1, 116, 141, 101, 125, 110, 124, 40, 106, 171, 162, 12, 45, 98, 3, 48, 16, 39, 59, 10, 35, 86, 92, 2, 136]),
  (⟨1, 1, 6, 6⟩, [0, 38, 97, 123, 9, 87, 102, 75, 32, 101, 2, 110, 80, 93, 111, 112, 24, 33, 40, 115, 6, 62, 99, 29, 1, 12, 19, 95]),
  (⟨1, 1, 6, 7⟩, [0, 183, 81, 89, 86, 140, 45, 3, 181, 92, 16, 62, 10, 170, 65, 173, 6, 2, 108, 64, 95, 182, 115, 125]),
  (⟨1, 1, 6, 8⟩, [1, 97, 182, 10, 6, 98, 86, 83, 19, 81, 3, 130, 140, 40, 111, 185, 23, 73, 181, 136, 4, 102, 70, 75, 93]),
  (⟨1, 1, 6, 9⟩, [0, 9, 32, 110, 7, 43, 93, 45, 145, 136, 190, 115, 4, 30, 18, 124, 73, 23, 82, 10, 132, 89, 38, 94, 33, 31]),
  (⟨1, 1, 6, 10⟩, [0, 38, 122, 50, 182, 16, 166, 83, 120, 111, 18, 185, 170, 32, 73, 82, 63, 94, 57, 113, 106, 12, 107, 61, 1, 30]),
  (⟨1, 1, 6, 11⟩, [2, 146, 33, 24, 34, 185, 9, 70, 72, 107, 25, 75, 111, 152, 40, 82, 62, 50, 61, 189, 18, 19, 150, 90, 154, 4]),
  (⟨1, 1, 6, 12⟩, [0, 19, 110, 44, 6, 106, 93, 75, 113, 1, 111, 107, 42, 128, 115, 80, 82, 29, 10, 116, 18, 2, 183, 3, 9])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary017 = some boundary018 := by
  decide +kernel

def checked : CheckedChunk boundary017 boundary018 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk017
