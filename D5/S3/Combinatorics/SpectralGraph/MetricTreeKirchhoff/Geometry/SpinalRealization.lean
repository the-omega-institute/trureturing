/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Geometry/SpinalRealization
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: SpinalRealization. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Geometry.LayoutBridge

set_option autoImplicit false
open SimpleGraph
open scoped Sym2
namespace PinedaMetric

open PinedaGeometry
variable {V : Type*} {G : SimpleGraph V} {a b : V}
variable (ht : G.IsTree) (w : Sym2 V → ℝ)
variable (hw : ∀ e ∈ G.edgeSet, 0 < w e)

/-- The point at a given arclength of an actual walk, using the closed edge intervals. -/
noncomputable def pathPoint (p : G.Walk a b) (c : Set.Icc 0 (walkLength w p)) :
    Realization ht w :=
  ⟨(at_covers_interval ht w hw c.val c.property).choose,
    at_mem_realization ht w (at_covers_interval ht w hw c.val c.property).choose_spec⟩

theorem pathPoint_at (p : G.Walk a b) (c : Set.Icc 0 (walkLength w p)) :
    At ht w p (pathPoint ht w hw p c).val c.val :=
  (at_covers_interval ht w hw c.val c.property).choose_spec

variable [Fintype V] [DecidableEq V]

theorem pathPoint_isometry {p : G.Walk a b} (hp : p.IsPath) :
    Isometry (pathPoint ht w hw p) :=
  Isometry.of_dist_eq (fun c d =>
    dist_at_same_path ht w hw hp (pathPoint_at ht w hw p c) (pathPoint_at ht w hw p d))

include hw in
theorem eq_pathPoint_of_at {p : G.Walk a b} (hp : p.IsPath)
    {F : Realization ht w} {c : Set.Icc 0 (walkLength w p)}
    (h : At ht w p F.val c.val) : F = pathPoint ht w hw p c := by
  apply Subtype.ext
  apply dist_eq_zero.mp
  rw [dist_at_same_path ht w hw hp h (pathPoint_at ht w hw p c), sub_self, abs_zero]

include hw in
theorem pathPoint_zero {p : G.Walk a b} (hp : p.IsPath) :
    pathPoint ht w hw p ⟨0, le_rfl, walkLength_nonneg w hw p⟩ = vertex ht w a :=
  (eq_pathPoint_of_at ht w hw hp (by
    simp only [vertex]
    simpa only [Walk.getVert_zero,prefix_zero] using
      At.vertex (ht := ht) (w := w) (p := p) 0 (Nat.zero_le p.length))).symm

include hw in
theorem pathPoint_end {p : G.Walk a b} (hp : p.IsPath) :
    pathPoint ht w hw p ⟨walkLength w p, walkLength_nonneg w hw p, le_rfl⟩ = vertex ht w b :=
  (eq_pathPoint_of_at ht w hw hp (by
    simp only [vertex]
    simpa only [Walk.getVert_length,prefix_end] using
      At.vertex (ht := ht) (w := w) (p := p) p.length le_rfl)).symm

abbrev OffComponent (s : G.Walk a b) := (G.induce (offSpine s)).ConnectedComponent

/-- Concrete simple pendant path for the stipulated component of the actual graph. -/
structure ComponentPath (s : G.Walk a b) (C : OffComponent s) where
  root : V
  tip : V
  walk : G.Walk root tip
  isPath : walk.IsPath
  leaves : LeavesSpine s walk
  nonempty : ¬walk.Nil
  component : ∀ v : offSpine s, v ∈ C.supp ↔ v.val ∈ walk.support.tail
  boundary : ∀ {r : V} {v : offSpine s}, r ∈ s.support → v ∈ C.supp → G.Adj r v.val →
    r = root

variable [DecidableRel G.Adj]

omit [DecidableEq V] in
noncomputable def componentPath (s : G.Walk a b) (hbranch : ∀ v, 3 ≤ G.degree v → v ∈ s.support)
    (C : OffComponent s) : ComponentPath s C := by
  let h := component_is_pendant ht s hbranch C
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.1, h.choose_spec.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.choose_spec.2.2.1,
    h.choose_spec.choose_spec.choose_spec.2.2.2.2.1,
    fun hr hv ha => (h.choose_spec.choose_spec.choose_spec.2.2.2.2.2 hr hv ha).1⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem component_paths_tail_disjoint {s : G.Walk a b} {C E : OffComponent s}
    (p : ComponentPath s C) (q : ComponentPath s E) (hCE : C ≠ E) :
    p.walk.support.tail.Disjoint q.walk.support.tail := by
  intro v hp hq
  let x : offSpine s := ⟨v,p.leaves.2 v hp⟩
  exact hCE (ConnectedComponent.eq_of_common_vertex ((p.component x).2 hp) ((q.component x).2 hq))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include ht in
theorem edge_in_layout {s : G.Walk a b} (ps : ∀ C : OffComponent s, ComponentPath s C)
    {x y : V} (hxy : G.Adj x y) :
    s(x,y) ∈ s.edges ∨ ∃ C, s(x,y) ∈ (ps C).walk.edges := by
  classical
  have directed {u v : V} (huv : G.Adj u v) (hv : v ∉ s.support) :
      ∃ C, s(u,v) ∈ (ps C).walk.edges := by
    let Y : offSpine s := ⟨v,hv⟩
    let C := (G.induce (offSpine s)).connectedComponentMk Y
    have hYC : Y ∈ C.supp := rfl
    have hvp := List.mem_of_mem_tail ((ps C).component Y |>.1 hYC)
    have hup : u ∈ (ps C).walk.support := by
      by_cases hu : u ∈ s.support
      · exact ((ps C).boundary hu hYC huv).symm ▸ (ps C).walk.start_mem_support
      · let X : offSpine s := ⟨u,hu⟩
        have ha : (G.induce (offSpine s)).Adj Y X := huv.symm
        exact List.mem_of_mem_tail (((ps C).component X).1 (C.mem_supp_of_adj_mem_supp hYC ha))
    exact ⟨C,adj_on_walk_mem_edges ht hup hvp huv⟩
  by_cases hy : y ∈ s.support
  · by_cases hx : x ∈ s.support
    · exact Or.inl (adj_on_walk_mem_edges ht hx hy hxy)
    · simpa only [Sym2.eq_swap] using Or.inr (directed hxy.symm hx)
  · exact Or.inr (directed hxy hy)

/-- Normal form for the spine and its pendant intervals glued at their roots. -/
def SpinalPoint {s : G.Walk a b} (ps : ∀ C : OffComponent s, ComponentPath s C) :=
  Set.Icc 0 (walkLength w s) ⊕ (Σ C : OffComponent s, Set.Ioc 0 (walkLength w (ps C).walk))

noncomputable def spinalPointToRealization {s : G.Walk a b}
    (ps : ∀ C : OffComponent s, ComponentPath s C) :
    SpinalPoint w ps → Realization ht w
  | .inl c => pathPoint ht w hw s c
  | .inr ⟨C,t⟩ => pathPoint ht w hw (ps C).walk ⟨t.val,t.property.1.le,t.property.2⟩

omit [DecidableRel G.Adj] in
theorem spinalPoint_injective {s : G.Walk a b} (hs : s.IsPath)
    (ps : ∀ C : OffComponent s, ComponentPath s C) :
    Function.Injective (spinalPointToRealization ht w hw ps) := by
  classical
  have hne (c : Set.Icc 0 (walkLength w s)) (C : OffComponent s)
      (t : Set.Ioc 0 (walkLength w (ps C).walk)) :
      pathPoint ht w hw s c ≠ pathPoint ht w hw (ps C).walk ⟨t.val,t.property.1.le,t.property.2⟩ := by
    intro he
    have h := at_dist_spine_pendant ht w hw hs (ps C).isPath (ps C).leaves
      (pathPoint_at ht w hw s c) (pathPoint_at ht w hw (ps C).walk ⟨t.val,t.property.1.le,t.property.2⟩)
    rw [congrArg Subtype.val he,_root_.dist_self] at h
    linarith [abs_nonneg (c.val - walkLength w (s.takeUntil (ps C).root (ps C).leaves.1)),t.property.1]
  intro p q he
  cases p with
  | inl c =>
    cases q with
    | inl d => exact congrArg Sum.inl ((pathPoint_isometry ht w hw hs).injective he)
    | inr q => exact (hne c q.1 q.2 he).elim
  | inr p =>
    cases q with
    | inl c => exact (hne c p.1 p.2 he.symm).elim
    | inr q =>
      obtain ⟨C,t⟩ := p
      obtain ⟨E,u⟩ := q
      by_cases hCE : C = E
      · subst E
        change pathPoint ht w hw (ps C).walk
          ⟨t.val,t.property.1.le,t.property.2⟩ = pathPoint ht w hw (ps C).walk
          ⟨u.val,u.property.1.le,u.property.2⟩ at he
        let t' : Set.Icc 0 (walkLength w (ps C).walk) := ⟨t.val,t.property.1.le,t.property.2⟩
        let u' : Set.Icc 0 (walkLength w (ps C).walk) := ⟨u.val,u.property.1.le,u.property.2⟩
        have ht' : t' = u' := (pathPoint_isometry ht w hw (ps C).isPath).injective he
        have htu : t = u := Subtype.ext (congrArg (fun x : Set.Icc 0 (walkLength w (ps C).walk) =>
          x.val) ht')
        subst u
        rfl
      · have h := at_dist_distinct_pendants ht w hw hs (ps C).isPath (ps E).isPath
          (ps C).leaves (ps E).leaves (component_paths_tail_disjoint (ps C) (ps E) hCE)
          (pathPoint_at ht w hw (ps C).walk ⟨t.val,t.property.1.le,t.property.2⟩)
          (pathPoint_at ht w hw (ps E).walk ⟨u.val,u.property.1.le,u.property.2⟩)
        change pathPoint ht w hw (ps C).walk _ = pathPoint ht w hw (ps E).walk _ at he
        rw [congrArg Subtype.val he,_root_.dist_self] at h
        linarith [abs_nonneg (walkLength w (s.takeUntil (ps E).root (ps E).leaves.1) -
          walkLength w (s.takeUntil (ps C).root (ps C).leaves.1)),t.property.1,u.property.1]

omit [DecidableRel G.Adj] in
theorem spinalPoint_surjective {s : G.Walk a b} (hs : s.IsPath)
    (ps : ∀ C : OffComponent s, ComponentPath s C) :
    Function.Surjective (spinalPointToRealization ht w hw ps) := by
  intro F
  have on_spine {c : ℝ} (h : At ht w s F.val c) :
      ∃ P, spinalPointToRealization ht w hw ps P = F :=
    ⟨Sum.inl ⟨c,at_bounds ht w hw h⟩,(eq_pathPoint_of_at ht w hw hs h).symm⟩
  have on_pendant (C : OffComponent s) {t : ℝ}
      (h : At ht w (ps C).walk F.val t) : ∃ P, spinalPointToRealization ht w hw ps P = F := by
    have hb := at_bounds ht w hw h
    rcases eq_or_lt_of_le hb.1 with h0 | htpos
    · have he := eq_pathPoint_of_at ht w hw (ps C).isPath
        (c := ⟨0,le_rfl,walkLength_nonneg w hw _⟩) (F := F)
        (h0.symm ▸ h : At ht w (ps C).walk F.val 0)
      rw [pathPoint_zero ht w hw (ps C).isPath] at he
      apply on_spine
      rw [he]
      exact vertex_at_of_mem ht w hs (ps C).leaves.1
    · exact ⟨Sum.inr ⟨C,⟨t,htpos,hb.2⟩⟩,(eq_pathPoint_of_at ht w hw (ps C).isPath h).symm⟩
  rcases F.property with ⟨v,hv⟩ | ⟨x,y,hxy,t,hI,he⟩
  · by_cases hvs : v ∈ s.support
    · apply on_spine
      rw [hv]
      exact vertex_at_of_mem ht w hs hvs
    · let X : offSpine s := ⟨v,hvs⟩
      let C := (G.induce (offSpine s)).connectedComponentMk X
      have hXC : X ∈ C.supp := rfl
      apply on_pendant C
      rw [hv]
      exact vertex_at_of_mem ht w (ps C).isPath (List.mem_of_mem_tail (((ps C).component X).mp hXC))
  · rcases edge_in_layout ht ps hxy with hs' | ⟨C,hC⟩
    · obtain ⟨c,_,_,h⟩ := edge_position_on_walk w hw hs' hI.1 hI.2
      exact on_spine (he ▸ onWalkAt_to_at ht w hI h)
    · obtain ⟨c,_,_,h⟩ := edge_position_on_walk w hw hC hI.1 hI.2
      exact on_pendant C (he ▸ onWalkAt_to_at ht w hI h)

/-- An explicit bijection from the normalized spine-plus-pendants gluing to the actual tree. -/
noncomputable def spinalPointEquiv {s : G.Walk a b} (hs : s.IsPath)
    (ps : ∀ C : OffComponent s, ComponentPath s C) :
    SpinalPoint w ps ≃ Realization ht w :=
  Equiv.ofBijective _ ⟨spinalPoint_injective ht w hw hs ps,spinalPoint_surjective ht w hw hs ps⟩

end PinedaMetric
