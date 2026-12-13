/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk031
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk031.checked
   digest: Chunk 031 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk031

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 8, 0⟩, [0, 27, 47, 163, 185, 109, 189, 106, 125, 119, 9, 8, 63, 35, 79, 172, 176, 46, 71, 68, 43, 97, 58, 12, 85]),
  (⟨1, 2, 8, 1⟩, [0, 141, 38, 100, 48, 110, 149, 66, 187, 67, 184, 98, 114, 91, 107, 95, 13, 41, 23, 43, 6, 40, 12, 122, 172, 47]),
  (⟨1, 2, 8, 2⟩, [0, 165, 190, 1, 85, 141, 58, 72, 112, 122, 172, 9, 106, 41, 101, 150, 98, 136, 25, 148, 175, 95, 159, 19, 43, 130, 90]),
  (⟨1, 2, 8, 3⟩, [0, 141, 159, 76, 43, 50, 66, 149, 91, 189, 67, 58, 19, 71, 139, 41, 10, 6, 27, 125, 14, 54, 107, 40, 128]),
  (⟨1, 2, 8, 4⟩, [1, 92, 38, 27, 123, 128, 12, 8, 25, 11, 35, 48, 125, 9, 158, 185, 43, 138, 42, 82, 85, 96, 188, 7, 112, 19, 62]),
  (⟨1, 2, 8, 5⟩, [1, 41, 141, 119, 165, 79, 169, 63, 111, 90, 32, 126, 89, 185, 189, 21, 25, 100, 48, 158, 186, 95, 139, 10, 118, 23, 42]),
  (⟨1, 2, 8, 6⟩, [0, 130, 93, 19, 7, 116, 1, 152, 119, 43, 32, 118, 9, 110, 88, 13, 25, 6, 26, 100, 91, 138, 41, 82, 10, 12, 14]),
  (⟨1, 2, 8, 7⟩, [0, 141, 172, 76, 85, 163, 149, 54, 122, 26, 81, 50, 186, 110, 10, 79, 176, 147, 189, 14, 63, 115, 127, 40]),
  (⟨1, 2, 8, 8⟩, [0, 141, 87, 14, 165, 12, 138, 112, 93, 95, 100, 23, 21, 40, 96, 71, 114, 30, 41, 180, 68, 158, 1, 98, 82]),
  (⟨1, 2, 8, 9⟩, [0, 165, 185, 139, 102, 106, 114, 112, 66, 9, 63, 62, 35, 109, 70, 147, 127, 10, 91, 118, 23, 7, 21, 121, 6])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary031 = some boundary032 := by
  decide +kernel

def checked : CheckedChunk boundary031 boundary032 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk031
