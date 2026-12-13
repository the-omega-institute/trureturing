/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/ThreeJunction/Incidences
   generality: G
   mirror-B: none(waiver:standalone-pinwheel-incidence-lemmas)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Opposite rays and interior containment in a pinwheel. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeJunction.Extensions
import D5.S3.Geometry.Polygons.Roldan.FourPiece.CellGeometry

/-! Opposite rays and interior containment in a pinwheel. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification (center_interior)
open Set

namespace JunctionTriangle

variable {n : ℤ} {p : Pieces4} {hp : Partitions n p} {T : JunctionTriangle hp}

private def ParallelRay (a : Axis) (d : Fin 6) : Prop :=
  match a with
  | .x => (ray d).1 = 0
  | .y => (ray d).2 = 0
  | .sum => (ray d).1 + (ray d).2 = 0

private instance (a : Axis) (d : Fin 6) : Decidable (ParallelRay a d) := by
  cases a <;> unfold ParallelRay <;> infer_instance

private theorem parallel_ray_of_segment {a : Axis} {k : ℤ} {v : Vertex} {d : Fin 6}
    (h : raySegment v d ⊆ a.line k) : ParallelRay a d := by
  have h' := line_gradient_iff a k v (v + ray d)
    (h (left_mem_segment _ _ _)) (h (right_mem_segment _ _ _))
  cases a <;> simp only [ParallelRay,Prod.fst_add,Prod.snd_add] at h' ⊢ <;> omega

private theorem parallel_rays (a : Axis) :
    ∀ d e : Fin 6, ParallelRay a d → ParallelRay a e → e = d ∨ e = d+3 := by
  cases a <;> decide

/-- The transition ray of the third edge is exactly opposite the ray of
the inner edge it continues. -/
theorem Extension.opposite_rays (L : Labels T) {i j k : Fin 3}
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) (A : Extension L i j k) :
    ∃ d : Fin 6, d ∈ transitionRays p (T.corner i) ∧
      d+3 ∈ transitionRays p (T.corner i) ∧
      raySegment (T.corner i) d ⊆ (T.edge j).support ∧
      raySegment (T.corner i) (d+3) ⊆ (hp.flatEdge A.edge.property).support := by
  let E := T.edge j
  let F := hp.flatEdge A.edge.property
  have hJ := T.joins j i k hji.symm hjk.symm hki.symm
  obtain ⟨d,hd,_⟩ := E.endpoint_direction hJ.1
  obtain ⟨e,he,_⟩ := F.endpoint_direction A.joins.1
  have hdL := parallel_ray_of_segment (hd.trans (FlatEdge.support_on_line E))
  have heL := parallel_ray_of_segment (he.trans (FlatEdge.support_on_line F))
  change ParallelRay F.axis e at heL
  rw [A.axis] at heL
  have transOf {f : FlatEdgeIndex p} {t : Fin 6}
      (h : raySegment (T.corner i) t ⊆ (hp.flatEdge f.property).support) :
      t ∈ transitionRays p (T.corner i) := by
    apply (hp.transition_iff_segment_interface _ _).mpr
    refine ⟨f.val.1,f.val.2,ne_of_lt (mem_flatEdgePairs.mp f.property).1,?_⟩
    rw [(hp.flatEdge f.property).interface_eq]
    exact h
  have hdT := transOf (f := T.side j) hd
  have heT := transOf (f := A.edge) he
  have hne : A.edge ≠ T.side j := by
    intro hh
    have h := A.joins.2.1
    rw [hh] at h
    rcases (FlatEdge.endpoint_iff_of_joins hJ).mp h with h | h
    · exact A.at_boundary (h ▸ T.strict i)
    · exact A.at_boundary (h ▸ T.strict k)
  rcases parallel_rays E.axis d e hdL heL with h | h
  · subst e
    obtain ⟨f,_,hu⟩ := hp.transition_unique_flat_edge hdT
    exact (hne ((hu _ he).trans (hu _ hd).symm)).elim
  · subst e
    exact ⟨d,hdT,heT,hd,he⟩

/-- The two adjacent sides cannot both be continued by the third edge at
the same corner. -/
theorem extension_unique_at_corner (L : Labels T) {i j k : Fin 3} (hjk : j ≠ k)
    (A : Extension L i j k) (B : Extension L i k j) : False := by
  have heq : A.edge = B.edge :=
    labels_eq_of_edge_labels_eq (A.labels_eq.trans ((Finset.pair_comm _ _).trans B.labels_eq.symm))
  have ha : (T.edge j).axis = (T.edge k).axis := by
    have hh := A.axis
    rw [heq] at hh
    exact hh.symm.trans B.axis
  have hb := (T.axis j).symm.trans (ha.trans (T.axis k))
  have hinj : Function.Injective triangleAxis := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction
  exact hjk (hinj hb)

/-- The center has nonempty planar interior and its whole closed triangle
lies in the strict region of the hexagon. -/
theorem Labels.central_strict (L : Labels T) :
    (interior (piece p L.center)).Nonempty ∧ piece p L.center ⊆ (hex n).strict := by
  constructor
  · obtain ⟨c,hc⟩ := hp.nonempty L.center
    exact ⟨c.center,center_interior hc⟩
  · rw [L.central_piece, Bounds.strict_eq_interior_region]
    apply convexHull_min _ (hex n).convex.interior
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact Bounds.strict_eq_interior_region _ ▸ T.strict 0
    · exact Bounds.strict_eq_interior_region _ ▸ T.strict 1
    · exact Bounds.strict_eq_interior_region _ ▸ T.strict 2

end JunctionTriangle
end D5.S3.Geometry.Polygons.Roldan.FourPiece
