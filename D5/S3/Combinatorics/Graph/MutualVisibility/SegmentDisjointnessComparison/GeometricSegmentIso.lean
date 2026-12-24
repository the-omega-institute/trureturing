/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison/GeometricSegmentIso
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Graph isomorphism from indexed segments to the actual closed-segment subtype. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilitySourceBridge
import Mathlib.Combinatorics.SimpleGraph.Maps

set_option autoImplicit false

namespace VisibilitySourceBridge

open VisibilityGeometry

/-- Vertices are the actual closed segments between distinct input points. -/
abbrev GeometricSegment (p : PointIndex → RPoint) :=
  ↥(geometricSegments p)

/-- Adjacency is disjointness of the underlying closed subsets of the plane. -/
def geometricSegmentGraph (p : PointIndex → RPoint) : SimpleGraph (GeometricSegment p) where
  Adj s t := Disjoint s.val t.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro ⟨s, hs⟩ h
    obtain ⟨x, _, y, _, _, rfl⟩ := hs
    exact Set.disjoint_left.mp h (left_mem_segment ℝ x y) (left_mem_segment ℝ x y)⟩

/-- The index map is a graph isomorphism as soon as it enumerates the segments
without repetition. -/
noncomputable def geometricSegmentIso (p : PointIndex → RPoint)
    (hinj : Function.Injective (closedSegment p))
    (hrange : Set.range (closedSegment p) = geometricSegments p) :
    segmentGraph p ≃g geometricSegmentGraph p where
  toEquiv := Equiv.ofBijective
    (fun i => ⟨closedSegment p i, hrange ▸ Set.mem_range_self i⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), by
      intro ⟨s, hs⟩
      obtain ⟨i, hi⟩ := Set.mem_range.mp (hrange.symm ▸ hs)
      exact ⟨i, Subtype.ext hi⟩⟩
  map_rel_iff' := Iff.rfl

#print axioms geometricSegmentIso

end VisibilitySourceBridge
