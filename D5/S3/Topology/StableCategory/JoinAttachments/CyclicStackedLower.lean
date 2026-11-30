/- GID: D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedLower
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/CyclicStackedLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Opposite windows give a stable lower bound for cyclic stacked relative cones. -/

import D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedWindows
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeDominatedBase

/-! The two windows starting and ending at an old vertex intersect only
at that vertex. This provides the retained-base rigidity witness. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedLower

open BarycentricGraphDistance (Face Vertex)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Fresh)
open CyclicStackedWindows
open RelativeConeDominatedBase (ConeCoverAt cover_lower_of_nontrivial_undominated_base)

variable {D n : ℕ} [NeZero n]

/-- Every categorical cover at an ordinary depth of the original
cyclic stacked relative cone needs at least two pieces. -/
theorem two_le_cyclic_stacked_cover (hD : 4 ≤ D) (hn : 2 * D < n)
    (depth k : ℕ) (cover : ConeCoverAt (Fin.last n) (cyclicStacked D n) depth k) :
    2 ≤ k := by
  classical
  let J := cyclicStacked D n
  have fresh : Fresh (Fin.last n) J := fun _ h => apex_fresh h
  have hDn : D < n := by omega
  have undominated (a : Vertex J) (w : Fin (n + 1))
      (h : ∀ F ∈ J, a.val ∈ F → insert w F ∈ J) : w = a.val := by
    obtain ⟨_, i, d, hj⟩ := mem_cyclicStacked.mp a.property
    obtain ⟨x, _, hx⟩ := mem_window.mp
      (Finset.mem_of_mem_erase (hj (Finset.mem_singleton_self _)))
    exact hx ▸ old_vertex_undominated (by omega) hn x w (fun s hs hv =>
      h s hs (hx ▸ hv))
  have nonisolated (a : Vertex J) : ∃ F : Face J,
      a.val ∈ F.val ∧ ∃ w ∈ F.val, w ≠ a.val := by
    obtain ⟨_, i, d, ha⟩ := mem_cyclicStacked.mp a.property
    refine ⟨⟨facet i d, facet_mem i d hDn⟩, ha (Finset.mem_singleton_self _), ?_⟩
    by_contra! h
    have hs : facet i d ⊆ {a.val} := fun w hw => Finset.mem_singleton.mpr (h w hw)
    have hc := Finset.card_le_card hs
    rw [facet_card i d hDn, Finset.card_singleton] at hc
    omega
  let i : Fin n := ⟨0, by omega⟩
  have hi : ({i.castSucc} : Finset (Fin (n + 1))) ∈ J := by
    apply face_of_small_window (i := i) (by omega) hDn
    · exact Finset.singleton_nonempty _
    · simp
      omega
    · exact Finset.singleton_subset_iff.mpr (castSucc_mem_window.mpr (by simp))
  refine cover_lower_of_nontrivial_undominated_base fresh ?_ nonisolated
    ⟨i.castSucc, hi⟩ depth k cover
  intro a w h
  apply undominated a w
  intro F hF ha
  let insertWith (d : DecidableEq (Fin (n + 1))) : Finset (Fin (n + 1)) :=
    @insert _ _ (@Finset.instInsert _ d) w F
  have same : insertWith (Classical.decEq _) = insert w F :=
    congrArg insertWith (Subsingleton.elim _ (inferInstance : DecidableEq (Fin (n + 1))))
  rw [← same]
  exact h F hF ha

#print axioms two_le_cyclic_stacked_cover

end D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedLower
