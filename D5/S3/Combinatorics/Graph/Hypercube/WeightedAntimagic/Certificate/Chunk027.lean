/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk027
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk027.checked
   digest: Chunk 027 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk027

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 3, 12⟩, [3, 122, 138, 74, 86, 13, 169, 35, 31, 121, 46, 56, 47, 124, 21, 27, 75, 188, 183, 19, 88, 18, 24, 42, 43]),
  (⟨1, 2, 4, 0⟩, [0, 148, 113, 163, 75, 122, 153, 159, 24, 53, 130, 39, 124, 31, 176, 134, 107, 109, 127, 146, 12, 13, 48, 61, 26, 58]),
  (⟨1, 2, 4, 1⟩, [0, 38, 149, 100, 13, 48, 12, 154, 51, 81, 87, 163, 8, 142, 83, 144, 159, 101, 96, 11, 3, 129, 41, 72]),
  (⟨1, 2, 4, 2⟩, [0, 38, 24, 150, 182, 8, 189, 88, 185, 83, 81, 118, 79, 172, 146, 141, 13, 3, 122, 144, 148, 7, 76]),
  (⟨1, 2, 4, 3⟩, [0, 66, 86, 152, 159, 136, 149, 110, 7, 99, 113, 19, 42, 76, 189, 157, 163, 36, 122, 63, 153, 91, 72, 29, 39, 88]),
  (⟨1, 2, 4, 4⟩, [7, 163, 132, 97, 36, 98, 96, 31, 71, 26, 12, 35, 79, 166, 51, 85, 99, 110, 67, 13, 180, 151, 77, 9, 66, 119]),
  (⟨1, 2, 4, 5⟩, [3, 59, 136, 96, 186, 91, 21, 138, 183, 160, 155, 126, 184, 35, 100, 134, 13, 181, 48, 86, 53, 157, 99, 12, 26, 51]),
  (⟨1, 2, 4, 6⟩, [3, 98, 144, 118, 114, 35, 132, 61, 93, 169, 115, 29, 33, 81, 51, 102, 32, 100, 184, 157, 76, 85, 91, 88, 19]),
  (⟨1, 2, 4, 7⟩, [0, 165, 190, 189, 79, 86, 171, 176, 59, 85, 130, 68, 96, 67, 3, 41, 150, 148, 180, 42, 132, 38, 101, 185]),
  (⟨1, 2, 4, 8⟩, [0, 38, 72, 3, 141, 180, 130, 98, 186, 135, 48, 115, 110, 88, 102, 154, 159, 182, 91, 89, 107, 25, 24, 36, 14])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary027 = some boundary028 := by
  decide +kernel

def checked : CheckedChunk boundary027 boundary028 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk027
