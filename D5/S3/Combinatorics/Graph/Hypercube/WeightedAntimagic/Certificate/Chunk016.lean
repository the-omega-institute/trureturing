/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk016
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk016.checked
   digest: Chunk 016 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk016

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 5, 6⟩, [0, 95, 103, 12, 102, 45, 186, 93, 58, 8, 87, 92, 72, 164, 162, 141, 63, 38, 25, 70, 105, 132, 73, 2, 19]),
  (⟨1, 1, 5, 7⟩, [2, 35, 26, 80, 182, 132, 4, 92, 125, 90, 172, 165, 29, 156, 178, 140, 71, 18, 166, 64, 110, 122, 16]),
  (⟨1, 1, 5, 8⟩, [0, 148, 23, 87, 29, 30, 9, 93, 185, 189, 116, 139, 42, 137, 80, 122, 26, 97, 89, 182, 162, 4, 12, 63, 27, 40]),
  (⟨1, 1, 5, 9⟩, [0, 115, 95, 189, 182, 139, 90, 108, 172, 71, 186, 102, 145, 2, 26, 73, 111, 100, 24, 23, 56, 10, 16, 82, 15, 36]),
  (⟨1, 1, 5, 10⟩, [0, 95, 83, 181, 9, 148, 63, 18, 72, 125, 170, 38, 106, 97, 147, 100, 171, 24, 43, 39, 141, 33, 15, 23, 90, 4]),
  (⟨1, 1, 5, 11⟩, [2, 116, 18, 90, 115, 142, 86, 85, 102, 186, 145, 138, 185, 40, 33, 25, 125, 148, 70, 97, 83, 147, 32, 34]),
  (⟨1, 1, 5, 12⟩, [0, 115, 44, 9, 2, 83, 181, 110, 182, 29, 156, 17, 172, 25, 85, 64, 70, 147, 92, 46, 108, 106, 135, 138]),
  (⟨1, 1, 6, 0⟩, [0, 19, 48, 176, 40, 75, 170, 35, 25, 4, 61, 140, 124, 129, 42, 171, 90, 145, 87, 9, 12, 95, 83, 130]),
  (⟨1, 1, 6, 1⟩, [0, 70, 19, 154, 155, 3, 98, 128, 171, 29, 132, 182, 43, 82, 10, 110, 30, 38, 75, 4, 12, 48, 106, 59, 126, 62]),
  (⟨1, 1, 6, 2⟩, [0, 141, 97, 183, 185, 176, 9, 1, 116, 44, 146, 150, 173, 87, 102, 101, 107, 86, 3, 25, 75, 123, 131, 4, 32])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary016 = some boundary017 := by
  decide +kernel

def checked : CheckedChunk boundary016 boundary017 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk016
