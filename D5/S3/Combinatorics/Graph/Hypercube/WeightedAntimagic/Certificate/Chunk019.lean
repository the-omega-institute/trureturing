/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk019
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk019.checked
   digest: Chunk 019 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk019

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 7, 10⟩, [0, 129, 40, 46, 128, 59, 63, 97, 101, 90, 151, 28, 163, 4, 79, 81, 113, 83, 88, 123, 74, 1, 119, 14, 42, 8, 23, 27]),
  (⟨1, 1, 7, 11⟩, [3, 129, 135, 167, 40, 86, 92, 47, 116, 46, 162, 148, 93, 28, 65, 61, 120, 178, 180, 82, 44, 80, 63, 6, 26]),
  (⟨1, 1, 7, 12⟩, [0, 173, 81, 64, 181, 107, 9, 150, 1, 12, 93, 75, 183, 100, 106, 65, 16, 147, 101, 110, 115, 36, 152, 6, 50, 10, 27, 139]),
  (⟨1, 1, 8, 0⟩, [0, 48, 126, 85, 95, 128, 115, 24, 18, 82, 19, 58, 4, 50, 91, 65, 81, 129, 26, 42, 154, 108, 30, 146, 167]),
  (⟨1, 1, 8, 1⟩, [0, 38, 136, 27, 115, 95, 186, 30, 70, 154, 100, 116, 138, 42, 141, 129, 17, 131, 79, 167, 182, 87, 40, 32, 28]),
  (⟨1, 1, 8, 2⟩, [0, 141, 24, 7, 87, 1, 26, 183, 189, 116, 65, 27, 80, 19, 8, 131, 107, 185, 28, 115, 23, 43, 70, 120, 6]),
  (⟨1, 1, 8, 3⟩, [6, 98, 137, 152, 27, 189, 38, 108, 43, 30, 65, 115, 79, 40, 180, 48, 70, 17, 80, 123, 84, 100, 139, 46, 111, 23]),
  (⟨1, 1, 8, 4⟩, [0, 141, 165, 32, 183, 116, 70, 1, 50, 110, 62, 182, 18, 122, 96, 120, 2, 176, 80, 19, 12, 102, 47, 73, 34]),
  (⟨1, 1, 8, 5⟩, [1, 46, 141, 140, 45, 24, 139, 26, 73, 167, 125, 34, 35, 23, 27, 9, 95, 147, 116, 136, 17, 58, 112, 63, 12]),
  (⟨1, 1, 8, 6⟩, [0, 38, 141, 165, 138, 84, 168, 89, 32, 107, 31, 43, 40, 1, 102, 186, 19, 70, 125, 45, 10, 130, 152, 123, 73])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary019 = some boundary020 := by
  decide +kernel

def checked : CheckedChunk boundary019 boundary020 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk019
