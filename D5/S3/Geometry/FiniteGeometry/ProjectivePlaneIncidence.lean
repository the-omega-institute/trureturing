/- GID: D5/S3/Geometry/FiniteGeometry/ProjectivePlaneIncidence
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/ProjectivePlaneIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The point-line incidence graph and its connectivity for projective planes. -/

module

public import Mathlib.Combinatorics.Configuration
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Projective-plane incidence graphs -/

public section

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.ProjectivePlaneIncidence

open Configuration SimpleGraph

/-- The graph on the disjoint sum of points and lines with incidence as adjacency. -/
@[expose] def incidenceGraph (P L : Type*) [Membership P L] : SimpleGraph (P ⊕ L) where
  Adj
    | .inl p, .inr l | .inr l, .inl p => p ∈ l
    | _, _ => False
  symm := ⟨by rintro (p | l) (p' | l') h <;> exact h⟩
  loopless := ⟨by rintro (p | l) <;> exact id⟩

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

local notation "G" => incidenceGraph P L

/-- Joining lines and line intersections make a projective plane's incidence graph connected. -/
theorem incidence_connected : (G).Connected := by
  classical
  obtain ⟨p, p₂, -, -, l₂, -, -, -, -, hp₂, -⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl p, ?_⟩
  have toPoint (p' : P) : (G).Reachable (.inl p) (.inl p') := by
    by_cases h : p = p'
    · subst p'
      exact Reachable.rfl
    obtain ⟨l, ⟨hl, hl'⟩, -⟩ := HasLines.existsUnique_line P L p p' h
    exact (show (G).Adj (.inl p) (.inr l) from hl).reachable.trans
      (show (G).Adj (.inr l) (.inl p') from hl').reachable
  rintro (p' | l)
  · exact toPoint p'
  · have h : ∃ p' : P, p' ∈ l := by
      by_cases he : l = l₂
      · exact ⟨p₂, he ▸ hp₂⟩
      · obtain ⟨p', hp', -⟩ := HasPoints.existsUnique_point P L l l₂ he
        exact ⟨p', hp'.1⟩
    obtain ⟨p', hp'⟩ := h
    exact (toPoint p').trans (show (G).Adj (.inl p') (.inr l) from hp').reachable

end D5.S3.Geometry.FiniteGeometry.ProjectivePlaneIncidence
