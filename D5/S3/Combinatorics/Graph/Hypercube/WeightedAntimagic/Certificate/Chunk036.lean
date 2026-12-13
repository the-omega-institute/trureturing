/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk036
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk036.checked
   digest: Chunk 036 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk036

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 2, 11, 11⟩, [1, 101, 176, 79, 21, 77, 59, 186, 11, 151, 144, 10, 23, 105, 54, 71, 5, 124, 92, 123, 91, 96, 119, 24, 139]),
  (⟨1, 2, 11, 12⟩, [0, 165, 92, 188, 8, 48, 35, 122, 36, 7, 85, 43, 150, 109, 47, 149, 73, 181, 142, 105, 75, 31, 111, 157]),
  (⟨1, 2, 12, 0⟩, [0, 105, 126, 142, 178, 149, 13, 75, 66, 82, 63, 160, 85, 157, 21, 58, 59, 16, 100, 25, 95, 35, 79, 47]),
  (⟨1, 2, 12, 1⟩, [5, 164, 149, 73, 114, 146, 19, 100, 106, 75, 48, 59, 158, 49, 99, 6, 63, 26, 13, 23, 93, 25, 159, 47, 70, 91]),
  (⟨1, 2, 12, 2⟩, [0, 38, 67, 148, 24, 172, 90, 16, 93, 59, 75, 70, 105, 178, 21, 126, 115, 42, 54, 95, 11, 116, 56, 97]),
  (⟨1, 2, 12, 3⟩, [0, 63, 66, 42, 29, 85, 114, 140, 142, 134, 157, 14, 61, 164, 115, 77, 75, 185, 21, 189, 56, 27, 36, 83, 10]),
  (⟨1, 2, 12, 4⟩, [5, 42, 85, 10, 61, 77, 148, 23, 14, 70, 43, 90, 6, 164, 11, 27, 150, 155, 185, 19, 40, 107, 13, 99, 12, 74]),
  (⟨1, 2, 12, 5⟩, [5, 147, 83, 140, 160, 42, 62, 185, 102, 88, 152, 148, 24, 139, 138, 50, 13, 25, 159, 29, 16, 111, 61, 87]),
  (⟨1, 2, 12, 6⟩, [0, 130, 38, 111, 101, 14, 61, 83, 75, 12, 173, 6, 164, 100, 54, 144, 43, 63, 175, 23, 48, 147, 49, 13, 18]),
  (⟨1, 2, 12, 7⟩, [0, 63, 105, 99, 79, 173, 114, 92, 5, 87, 86, 58, 101, 155, 26, 156, 134, 56, 10, 148, 91, 62, 25, 67, 116])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary036 = some boundary037 := by
  decide +kernel

def checked : CheckedChunk boundary036 boundary037 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk036
