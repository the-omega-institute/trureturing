/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Metric
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Metric. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Finite

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2
namespace Pineda42339

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
variable {a b : V} {s : G.Walk a b}
variable {ht : G.IsTree} {w : Sym2 V → ℝ} {hw : ∀ e ∈ G.edgeSet, 0 < w e}

abbrev componentLength (w : Sym2 V → ℝ) (ps : ∀ C : OffComponent s, ComponentPath s C)
    (C : OffComponent s) : ℝ := walkLength w (ps C).walk

abbrev componentCoordinate (w : Sym2 V → ℝ) (ps : ∀ C : OffComponent s, ComponentPath s C)
    (C : OffComponent s) : ℝ := walkLength w (s.takeUntil (ps C).root (ps C).leaves.1)

structure GraphLayout (w : Sym2 V → ℝ) (ps : ∀ C : OffComponent s, ComponentPath s C) where
  data : LayoutLabels.OrderedLayout (componentLength w ps) (componentCoordinate w ps) 0 (walkLength w s)
  nodup : data.labels.components.Nodup
  complete : ∀ C : OffComponent s, C ∈ data.labels.components

omit [DecidableRel G.Adj] in
include hw in
theorem graphLayout_exists (hs : s.IsPath) (hn : ¬s.Nil)
    (hd : ∀ x y, treeDist ht w x y ≤ walkLength w s)
    (ps : ∀ C : OffComponent s, ComponentPath s C) :
    Nonempty (GraphLayout w ps) := by
  classical
  let : Fintype (OffComponent s) := Fintype.ofFinite _
  have hfit (C : OffComponent s) := pendant_fits_diameter ht w hw hs hd (ps C)
  obtain ⟨A, hN, hC⟩ := LayoutLabels.finite_ordered_layout
    (len := componentLength w ps) (coord := componentCoordinate w ps)
    (walkLength w s) (walkLength_pos w hw s hn)
    (fun C => ⟨(hfit C).1,(hfit C).2.1⟩)
    (fun C => ⟨(hfit C).2.2.1, le_min_iff.mp (hfit C).2.2.2⟩)
  exact ⟨⟨A,hN,hC⟩⟩

namespace GraphLayout
variable {ps : ∀ C : OffComponent s, ComponentPath s C}
variable (A : GraphLayout w ps)

omit [Fintype V] [DecidableRel G.Adj] in
theorem total : totalLength A.data.last A.data.xs = walkLength w s := by
  simpa using A.data.total

omit [Fintype V] [DecidableRel G.Adj] in
theorem pos_mem (p : ModePoint A.data.last A.data.xs) :
    p.position ∈ Icc 0 (walkLength w s) := by
  have hb := LayoutLabels.position_bounds A.data.last_pos.le
    (fun e he => (A.data.gaps_pos e he).le) p
  exact ⟨hb.1, hb.2.trans_eq A.total⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem tag_info (p : ModePoint A.data.last A.data.xs) {C : OffComponent s}
    (h : A.data.labels.tag p = some C) :
    componentCoordinate w ps C = p.position ∧ p.depth ∈ Icc 0 (componentLength w ps C) := by
  simpa only [zero_add] using A.data.labels.tag_geometry A.data.located p h

omit [Fintype V] [DecidableRel G.Adj] in
def toPoint (p : ModePoint A.data.last A.data.xs) : Realization ht w :=
  match he : A.data.labels.tag p with
  | none => pathPoint ht w hw s ⟨p.position, A.pos_mem p⟩
  | some C => pathPoint ht w hw (ps C).walk ⟨p.depth, (A.tag_info p he).2⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem toPoint_none (p : ModePoint A.data.last A.data.xs)
    (h : A.data.labels.tag p = none) :
    A.toPoint (ht := ht) (hw := hw) p = pathPoint ht w hw s ⟨p.position, A.pos_mem p⟩ := by
  unfold toPoint
  split <;> simp_all

omit [Fintype V] [DecidableRel G.Adj] in
theorem toPoint_some (p : ModePoint A.data.last A.data.xs) {C : OffComponent s}
    (h : A.data.labels.tag p = some C) :
    A.toPoint (ht := ht) (hw := hw) p =
      pathPoint ht w hw (ps C).walk ⟨p.depth, (A.tag_info p h).2⟩ := by
  unfold toPoint
  split
  · simp_all
  · rename_i C' he
    have hC : C' = C := Option.some.inj (he.symm.trans h)
    subst C'
    rfl

omit [DecidableRel G.Adj] in
theorem toPoint_surjective (hs : s.IsPath) :
    Function.Surjective (A.toPoint (ht := ht) (hw := hw)) := by
  intro P
  obtain ⟨Q,rfl⟩ := (spinalPointEquiv ht w hw hs ps).surjective P
  rcases Q with c | ⟨C,t⟩
  · have hc : c.val ∈ Icc 0 (totalLength A.data.last A.data.xs) := by rw [A.total]; exact c.property
    obtain ⟨p,hp⟩ := LayoutLabels.exists_cut A.data.last_pos.le
      (fun e he => (A.data.gaps_pos e he).le) c.val hc
    refine ⟨.spine p, ?_⟩
    rw [A.toPoint_none _ (by simp [LayoutLabels.tag])]
    exact congrArg (pathPoint ht w hw s) (Subtype.ext hp)
  · obtain ⟨p,hp,ht'⟩ := A.data.labels.exists_tag (fun e he => (A.data.gaps_pos e he).le)
      C (A.complete C) t.val ⟨t.property.1.le,t.property.2⟩
    refine ⟨p, ?_⟩
    rw [A.toPoint_some p hp]
    exact congrArg (pathPoint ht w hw (ps C).walk) (Subtype.ext ht')

omit [DecidableRel G.Adj] in
theorem toPoint_dist (hs : s.IsPath) (p q : ModePoint A.data.last A.data.xs) :
    dist (A.toPoint (ht := ht) (hw := hw) p) (A.toPoint (ht := ht) (hw := hw) q) =
      p.pathDistance q := by
  classical
  unfold ModePoint.pathDistance
  simp only [A.data.labels.index_eq_iff_tag_eq A.nodup]
  cases hp : A.data.labels.tag p with
  | none =>
    rw [A.toPoint_none p hp]
    have dp := A.data.labels.tag_none_depth p hp
    cases hq : A.data.labels.tag q with
    | none =>
      rw [A.toPoint_none q hq, (pathPoint_isometry ht w hw hs).dist_eq,
        dp, A.data.labels.tag_none_depth q hq]
      change |p.position-q.position| = _
      by_cases he : p.position = q.position
      · simp [he]
      · simp [he, abs_sub_comm]
    | some C =>
      rw [A.toPoint_some q hq]
      have hi := A.tag_info q hq
      have he := at_dist_spine_pendant ht w hw hs (ps C).isPath (ps C).leaves
        (pathPoint_at ht w hw s ⟨p.position,A.pos_mem p⟩)
        (pathPoint_at ht w hw (ps C).walk ⟨q.depth,hi.2⟩)
      change dist (pathPoint ht w hw s _) (pathPoint ht w hw (ps C).walk _) =
        |p.position - componentCoordinate w ps C| + q.depth at he
      rw [he,hi.1,dp]
      simp [abs_sub_comm]
  | some C =>
    rw [A.toPoint_some p hp]
    have hi := A.tag_info p hp
    cases hq : A.data.labels.tag q with
    | none =>
      rw [A.toPoint_none q hq, _root_.dist_comm]
      have he := at_dist_spine_pendant ht w hw hs (ps C).isPath (ps C).leaves
        (pathPoint_at ht w hw s ⟨q.position,A.pos_mem q⟩)
        (pathPoint_at ht w hw (ps C).walk ⟨p.depth,hi.2⟩)
      change dist (pathPoint ht w hw s _) (pathPoint ht w hw (ps C).walk _) =
        |q.position - componentCoordinate w ps C| + p.depth at he
      rw [he,hi.1,A.data.labels.tag_none_depth q hq]
      simp [add_comm]
    | some E =>
      rw [A.toPoint_some q hq]
      have hj := A.tag_info q hq
      by_cases hCE : C = E
      · subst E
        have hpos : p.position = q.position := hi.1.symm.trans hj.1
        rw [(pathPoint_isometry ht w hw (ps C).isPath).dist_eq]
        simp only [hpos, true_and, ite_true]
        rfl
      · have he := at_dist_distinct_pendants ht w hw hs (ps C).isPath (ps E).isPath
          (ps C).leaves (ps E).leaves (component_paths_tail_disjoint (ps C) (ps E) hCE)
          (pathPoint_at ht w hw (ps C).walk ⟨p.depth,hi.2⟩)
          (pathPoint_at ht w hw (ps E).walk ⟨q.depth,hj.2⟩)
        change dist (pathPoint ht w hw (ps C).walk _) (pathPoint ht w hw (ps E).walk _) =
          p.depth + |componentCoordinate w ps E-componentCoordinate w ps C| + q.depth at he
        rw [he,hi.1,hj.1]
        simp [hCE]

end GraphLayout

end Pineda42339
