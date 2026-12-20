/- GID: D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk013
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate.modular_cover; instance=D5/S3/Combinatorics/Graph/Hypercube/WeightedAntimagic/Certificate/Chunk013.checked
   digest: Chunk 013 supplies checked suffix masks and one exact prefix partition transition. -/

import D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Certificate.Transitions

namespace D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk013

open CubeBitset

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def entries : List (OrbitPrefix × List Nat) := [
  (⟨1, 1, 3, 2⟩, [3, 110, 78, 72, 10, 43, 73, 183, 163, 87, 165, 18, 173, 137, 79, 102, 164, 99, 70, 24, 86, 59, 83, 14, 6, 26]),
  (⟨1, 1, 3, 3⟩, [3, 110, 137, 46, 84, 183, 98, 189, 108, 56, 135, 36, 31, 128, 100, 19, 83, 7, 85, 42, 44, 29, 39, 73, 27]),
  (⟨1, 1, 3, 4⟩, [2, 176, 73, 72, 148, 102, 183, 116, 126, 31, 12, 26, 166, 78, 132, 94, 15, 79, 48, 8, 59, 35, 162, 10, 119]),
  (⟨1, 1, 3, 5⟩, [2, 79, 4, 64, 167, 181, 119, 131, 74, 99, 39, 62, 6, 46, 48, 10, 43, 63, 73, 162, 26, 91, 97, 3, 139]),
  (⟨1, 1, 3, 6⟩, [3, 110, 6, 32, 97, 73, 64, 15, 152, 58, 81, 112, 72, 14, 91, 79, 137, 178, 18, 12, 88, 27, 48, 162, 8, 24]),
  (⟨1, 1, 3, 7⟩, [2, 24, 83, 14, 108, 190, 178, 129, 128, 8, 131, 35, 112, 62, 170, 71, 12, 6, 122, 56, 50, 85, 64, 10, 155, 138]),
  (⟨1, 1, 3, 8⟩, [2, 83, 27, 84, 73, 108, 14, 183, 165, 56, 164, 87, 112, 71, 106, 190, 110, 166, 131, 15, 89, 88, 168, 42, 6]),
  (⟨1, 1, 3, 9⟩, [2, 171, 128, 30, 3, 148, 12, 91, 78, 131, 89, 95, 85, 72, 6, 84, 27, 64, 137, 24, 102, 71, 18]),
  (⟨1, 1, 3, 10⟩, [4, 154, 107, 102, 132, 72, 165, 83, 155, 28, 32, 64, 145, 146, 129, 87, 81, 42, 74, 8, 116, 98, 148, 46]),
  (⟨1, 1, 3, 11⟩, [2, 35, 59, 56, 24, 31, 58, 170, 178, 94, 6, 26, 129, 126, 70, 63, 28, 142, 145, 71, 72, 83, 119, 122, 86, 181])
]

private theorem entries_checked (entry : OrbitPrefix × List Nat) (h : entry ∈ entries) :
    reorderedGroupMask entry.1 entry.2 = full 2197 := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem transition_checked :
    partitionScan (entries.map Prod.fst) boundary013 = some boundary014 := by
  decide +kernel

def checked : CheckedChunk boundary013 boundary014 where
  entries := entries
  coverage := by
    intro p hp
    obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hp
    exact solves_of_reordered_full (entries_checked entry hm)
  step := transition_checked

end D5.S3.Combinatorics.Graph.Hypercube.WeightedAntimagic.Internal.Chunk013
