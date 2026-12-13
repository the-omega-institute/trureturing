/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk032
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk032.checked
   digest: Chunk 032 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk032

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 8, 10⟩, [1, 152, 46, 150, 79, 148, 180, 7, 109, 165, 85, 130, 118, 89, 71, 119, 127, 100, 72, 76, 147, 9, 91, 176]),
  (⟨1, 2, 8, 11⟩, [1, 121, 123, 101, 32, 66, 110, 72, 40, 169, 98, 21, 115, 190, 50, 38, 25, 79, 176, 54, 70, 76, 10, 185, 58]),
  (⟨1, 2, 8, 12⟩, [0, 27, 82, 185, 47, 96, 115, 122, 175, 116, 46, 109, 187, 92, 32, 119, 149, 152, 68, 147, 54, 71, 91, 93]),
  (⟨1, 2, 9, 0⟩, [5, 112, 40, 74, 13, 153, 105, 146, 12, 31, 61, 30, 64, 71, 184, 173, 73, 116, 178, 24, 47, 148, 26, 119, 140]),
  (⟨1, 2, 9, 1⟩, [1, 158, 186, 184, 5, 61, 181, 58, 96, 82, 154, 126, 54, 47, 176, 146, 51, 91, 36, 83, 13, 163, 112, 7, 32]),
  (⟨1, 2, 9, 2⟩, [1, 43, 21, 186, 118, 122, 18, 175, 100, 87, 83, 85, 64, 151, 183, 19, 36, 30, 47, 74, 156, 7, 123, 169, 38, 54]),
  (⟨1, 2, 9, 3⟩, [1, 43, 21, 154, 13, 109, 180, 23, 142, 32, 6, 41, 190, 77, 36, 71, 149, 50, 85, 150, 132, 178, 3, 39, 40, 56]),
  (⟨1, 2, 9, 4⟩, [5, 132, 73, 58, 77, 101, 74, 105, 19, 56, 33, 185, 36, 190, 188, 48, 10, 102, 109, 119, 100, 79, 26, 181, 9]),
  (⟨1, 2, 9, 5⟩, [1, 105, 42, 36, 173, 136, 50, 59, 76, 48, 183, 188, 154, 29, 26, 33, 74, 118, 46, 61, 68, 116, 24, 91, 140, 41]),
  (⟨1, 2, 9, 6⟩, [1, 43, 51, 132, 26, 157, 33, 129, 48, 24, 10, 152, 23, 102, 100, 158, 73, 41, 68, 144, 101, 32, 182, 70, 3, 9])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary032 = some boundary033 := by
  decide +kernel

def checked : CheckedChunk boundary032 boundary033 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk032
