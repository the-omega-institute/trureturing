/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/ThresholdCoverReductions
   generality: I
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Minimal rows and axis relabeling preserve threshold cover representations. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SmallOddRadiusOnset
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.ThresholdCoverReductions

open Finset SmallOddRadiusOnset OddRadiusOneExceptionCutoffLowerBound

theorem essential_rows_threshold {k : ℕ} (M : Finset (Finset (Fin k)))
    (threshold : NaturalThreshold M) :
    essentialRows M ⊆ M ∧ IsAntichain (· ⊆ ·) (↑(essentialRows M) : Set (Finset (Fin k))) ∧
      NaturalThreshold (essentialRows M) := by
  have subset : essentialRows M ⊆ M := fun S hS => ((mem_essentialRows M S).mp hS).prop
  refine ⟨subset, ?_, ?_⟩
  · intro A hA B hB different incl
    exact different (((mem_essentialRows M B).mp hB).eq_of_le (subset hA) incl)
  · obtain ⟨w, q, represents⟩ := threshold
    refine ⟨w, q, fun S => ?_⟩
    rw [← represents S]
    constructor
    · rintro ⟨U, hU, incl⟩
      exact ⟨U, subset hU, incl⟩
    · rintro ⟨U, hU, incl⟩
      obtain ⟨V, hV, smaller⟩ := essentialRows_cover M hU
      exact ⟨V, hV, smaller.trans incl⟩

theorem relabel_antichain {k : ℕ} (e : Equiv.Perm (Fin k)) (M : Finset (Finset (Fin k)))
    (anti : IsAntichain (· ⊆ ·) (↑M : Set (Finset (Fin k)))) :
    IsAntichain (· ⊆ ·) (↑(e.finsetCongr.finsetCongr M) : Set (Finset (Fin k))) := by
  intro A hA B hB different incl
  obtain ⟨S, hS, rfl⟩ := mem_map.mp hA
  obtain ⟨T, hT, rfl⟩ := mem_map.mp hB
  exact anti hS hT (fun h => different (congrArg _ h)) (map_subset_map.mp incl)

theorem relabel_generated_iff {k : ℕ} (e : Equiv.Perm (Fin k))
    (M : Finset (Finset (Fin k))) (S : Finset (Fin k)) :
    (∃ U ∈ e.finsetCongr.finsetCongr M, U ⊆ e.finsetCongr S) ↔ ∃ U ∈ M, U ⊆ S := by
  constructor
  · rintro ⟨U, hU, incl⟩
    obtain ⟨V, hV, rfl⟩ := mem_map.mp hU
    exact ⟨V, hV, map_subset_map.mp incl⟩
  · rintro ⟨U, hU, incl⟩
    exact ⟨e.finsetCongr U, mem_map_of_mem _ hU, map_subset_map.mpr incl⟩

end D5.S3.Combinatorics.Polycubes.GroupedRounding.ThresholdCoverReductions
