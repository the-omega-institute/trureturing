/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk011
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk011.checked
   digest: Chunk 011 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk011

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 1, 8⟩, [1, 97, 80, 35, 27, 48, 14, 112, 2, 135, 146, 102, 83, 178, 145, 164, 171, 147, 38, 59, 65, 75, 123, 88, 36, 172, 26]),
  (⟨1, 1, 1, 9⟩, [2, 71, 75, 128, 72, 139, 147, 26, 91, 56, 124, 15, 32, 18, 36, 123, 137, 110, 14, 8, 59, 38, 112, 35, 94]),
  (⟨1, 1, 1, 10⟩, [1, 46, 58, 89, 102, 101, 135, 157, 168, 94, 32, 163, 166, 82, 182, 144, 35, 50, 81, 14, 146, 139, 9, 18, 72, 33]),
  (⟨1, 1, 1, 11⟩, [2, 146, 125, 119, 62, 4, 90, 83, 24, 94, 147, 138, 116, 135, 85, 32, 185, 173, 65, 46, 3, 18, 38, 15, 26, 97]),
  (⟨1, 1, 1, 12⟩, [1, 150, 30, 128, 116, 2, 9, 48, 101, 120, 78, 164, 138, 173, 100, 172, 82, 140, 71, 8, 57, 4, 97, 92, 108]),
  (⟨1, 1, 2, 0⟩, [0, 17, 29, 163, 168, 81, 189, 12, 42, 26, 130, 16, 73, 8, 128, 18, 43, 2, 45, 9, 146, 56, 75, 74, 47, 90]),
  (⟨1, 1, 2, 1⟩, [0, 17, 29, 172, 136, 33, 7, 144, 93, 45, 38, 110, 81, 95, 170, 16, 42, 25, 105, 63, 72, 9, 87, 1, 3]),
  (⟨1, 1, 2, 2⟩, [0, 103, 42, 141, 57, 151, 147, 130, 123, 88, 163, 173, 75, 65, 189, 28, 27, 176, 26, 3, 115, 128, 7, 95, 33, 79, 18, 73]),
  (⟨1, 1, 2, 3⟩, [1, 27, 46, 93, 137, 99, 189, 105, 43, 33, 152, 14, 144, 87, 128, 142, 63, 123, 80, 125, 138, 17, 28, 31, 3, 7]),
  (⟨1, 1, 2, 4⟩, [1, 152, 8, 61, 86, 102, 92, 98, 136, 165, 62, 2, 144, 6, 35, 16, 18, 186, 162, 70, 84, 107, 110, 132])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary011 = some boundary012 := by
  decide +kernel

def checked : CheckedChunk boundary011 boundary012 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk011
