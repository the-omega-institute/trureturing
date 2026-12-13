/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk029
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk029.checked
   digest: Chunk 029 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk029

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 5, 6⟩, [0, 58, 184, 6, 64, 31, 142, 38, 102, 72, 100, 123, 93, 115, 75, 82, 67, 130, 61, 62, 162, 187, 148, 46, 9, 63]),
  (⟨1, 2, 5, 7⟩, [3, 155, 64, 184, 51, 128, 95, 189, 116, 139, 71, 25, 41, 6, 132, 138, 102, 156, 24, 97, 42, 134, 90, 8, 18, 23, 74]),
  (⟨1, 2, 5, 8⟩, [0, 105, 12, 130, 96, 159, 162, 40, 73, 31, 18, 144, 142, 75, 171, 10, 30, 93, 51, 9, 24, 153, 29, 53, 38]),
  (⟨1, 2, 5, 9⟩, [0, 85, 189, 27, 66, 70, 180, 3, 73, 64, 155, 162, 89, 148, 173, 71, 40, 61, 123, 75, 134, 35, 97, 56, 36]),
  (⟨1, 2, 5, 10⟩, [0, 141, 175, 33, 83, 121, 71, 74, 76, 135, 32, 66, 63, 111, 100, 169, 24, 46, 36, 101, 16, 12, 90, 30, 58]),
  (⟨1, 2, 5, 11⟩, [6, 142, 186, 187, 58, 169, 97, 109, 90, 10, 144, 122, 180, 132, 25, 175, 23, 16, 71, 33, 61, 116, 83, 96, 92]),
  (⟨1, 2, 5, 12⟩, [0, 36, 185, 83, 49, 31, 24, 70, 27, 166, 156, 35, 102, 25, 138, 97, 43, 75, 53, 183, 50, 100, 85, 3, 6, 164]),
  (⟨1, 2, 6, 0⟩, [0, 105, 49, 107, 134, 112, 54, 159, 176, 9, 16, 90, 12, 81, 175, 40, 166, 123, 19, 5, 142, 35, 126, 163, 18, 29]),
  (⟨1, 2, 6, 1⟩, [0, 70, 124, 81, 154, 32, 153, 100, 61, 36, 54, 107, 29, 73, 43, 82, 116, 125, 64, 9, 38, 146, 5]),
  (⟨1, 2, 6, 2⟩, [0, 141, 155, 33, 27, 121, 175, 8, 110, 16, 59, 160, 64, 150, 19, 97, 185, 176, 76, 102, 7, 32, 116, 21, 105])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary029 = some boundary030 := by
  decide +kernel

def checked : CheckedChunk boundary029 boundary030 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk029
