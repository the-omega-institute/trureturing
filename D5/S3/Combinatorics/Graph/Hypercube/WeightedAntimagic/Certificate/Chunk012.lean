/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk012
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk012.checked
   digest: Chunk 012 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk012

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 2, 5⟩, [1, 46, 9, 173, 146, 86, 61, 189, 25, 186, 35, 88, 56, 80, 112, 17, 163, 119, 125, 43, 27, 64, 29, 40, 57]),
  (⟨1, 1, 2, 6⟩, [0, 103, 172, 17, 18, 186, 29, 125, 80, 26, 1, 123, 131, 99, 145, 92, 6, 12, 110, 156, 25, 45, 2, 8, 31]),
  (⟨1, 1, 2, 7⟩, [0, 103, 138, 82, 128, 125, 124, 18, 43, 12, 96, 151, 176, 137, 83, 38, 172, 78, 135, 168, 14, 146, 88, 16, 8, 28, 45]),
  (⟨1, 1, 2, 8⟩, [0, 29, 163, 40, 65, 110, 138, 122, 123, 172, 73, 30, 75, 45, 137, 16, 81, 151, 61, 3, 12, 15, 27, 9, 89]),
  (⟨1, 1, 2, 9⟩, [0, 45, 6, 99, 120, 3, 46, 137, 123, 190, 93, 163, 1, 154, 2, 176, 33, 75, 64, 63, 88, 95, 35, 27, 72, 12, 62]),
  (⟨1, 1, 2, 10⟩, [0, 141, 43, 113, 86, 163, 57, 46, 146, 102, 176, 96, 82, 128, 83, 27, 15, 157, 79, 31, 80, 92, 38, 70, 106, 145, 9]),
  (⟨1, 1, 2, 11⟩, [2, 125, 146, 189, 172, 70, 122, 162, 131, 132, 120, 144, 138, 86, 61, 165, 31, 107, 50, 47, 95, 7, 18, 28, 176, 25]),
  (⟨1, 1, 2, 12⟩, [0, 165, 137, 190, 176, 6, 157, 16, 82, 92, 86, 141, 81, 119, 152, 65, 142, 128, 3, 7, 89, 122, 168, 70, 38, 83, 47]),
  (⟨1, 1, 3, 0⟩, [2, 171, 119, 145, 48, 14, 132, 97, 39, 146, 44, 63, 43, 87, 107, 8, 100, 12, 26, 56, 162, 157, 166]),
  (⟨1, 1, 3, 1⟩, [2, 35, 4, 74, 131, 83, 146, 64, 10, 86, 124, 3, 36, 189, 30, 87, 172, 170, 19, 31, 59, 151, 112, 7, 48, 26])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary012 = some boundary013 := by
  decide +kernel

def checked : CheckedChunk boundary012 boundary013 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk012
