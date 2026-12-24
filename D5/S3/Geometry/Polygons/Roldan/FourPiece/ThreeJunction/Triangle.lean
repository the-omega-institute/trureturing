/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/ThreeJunction/Triangle
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The triangle determined by the three interior interface edges. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.Network.Counts

/-! The triangle determined by the three interior interface edges. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open Set

/-- The two distinct endpoints of an extracted interface, in either order. -/
def FlatEdge.joins {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e)
    (v w : Vertex) : Prop :=
  E.endpoint v ∧ E.endpoint w ∧ v ≠ w

theorem FlatEdge.joins_symm {p : Pieces4} {e : Fin 4 × Fin 4} {E : FlatEdge p e}
    {v w : Vertex} (h : E.joins v w) : E.joins w v :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem FlatEdge.support_of_joins {p : Pieces4} {e : Fin 4 × Fin 4} {E : FlatEdge p e}
    {v w : Vertex} (h : E.joins v w) : E.support = segment ℝ v.point w.point := by
  obtain ⟨hv,hw,hn⟩ := h
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact (hn (hv.trans hw.symm)).elim
  · simp [hv,hw,FlatEdge.support]
  · simpa [hv,hw,FlatEdge.support] using segment_symm ℝ E.first.point E.last.point
  · exact (hn (hv.trans hw.symm)).elim

theorem FlatEdge.endpoint_iff_of_joins {p : Pieces4} {e : Fin 4 × Fin 4}
    {E : FlatEdge p e} {v w z : Vertex} (h : E.joins v w) :
    E.endpoint z ↔ z = v ∨ z = w := by
  obtain ⟨hv,hw,hn⟩ := h
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact (hn (hv.trans hw.symm)).elim
  · rw [hv,hw]; rfl
  · rw [hv,hw,or_comm]; rfl
  · exact (hn (hv.trans hw.symm)).elim

/-- Equality in the simple graph bound makes every pair of the three junctions an edge. -/
theorem Partitions.join_of_three_inner_edges {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) (h3 : (junctionVertices n p 3).card = 3)
    (h4 : (junctionVertices n p 4).card = 0) (he : (innerEdges hp).card = 3)
    {v w : Vertex} (hv : v ∈ junctionVertices n p 3) (hw : w ∈ junctionVertices n p 3)
    (hnv : v ≠ w) :
    ∃ e ∈ innerEdges hp, (hp.flatEdge e.property).joins v w := by
  classical
  have h4' : junctionVertices n p 4 = ∅ := Finset.card_eq_zero.mp h4
  have hJ : junctions n p = junctionVertices n p 3 := by simp [junctions,h4']
  let f (x : ↥(innerEdges hp) × Bool) : (junctions n p).offDiag := by
    let E := hp.flatEdge x.1.val.property
    have h := inner_endpoints_junctions hn hp x.1.property
    exact if x.2 then ⟨(E.last,E.first),Finset.mem_offDiag.mpr ⟨h.2,h.1,E.distinct.symm⟩⟩
      else ⟨(E.first,E.last),Finset.mem_offDiag.mpr ⟨h.1,h.2,E.distinct⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have hh := congrArg Subtype.val h
    have hsupport : (hp.flatEdge x.val.property).support = (hp.flatEdge y.val.property).support := by
      cases a <;> cases b <;> simp [f,Prod.mk.injEq] at hh
      all_goals
        simp only [FlatEdge.support]
        rw [hh.1,hh.2]
        all_goals exact segment_symm _ _ _
    have hxy : x = y := Subtype.ext (edge_eq_of_support_eq hp hsupport)
    subst y
    refine Prod.ext rfl ?_
    cases a <;> cases b <;> try rfl
    all_goals
      simp [f,Prod.mk.injEq] at hh
      exact False.elim ((hp.flatEdge x.val.property).distinct (by first | exact hh.1 | exact hh.1.symm))
  have hcard : Fintype.card (↥(innerEdges hp) × Bool) =
      Fintype.card ↥((junctions n p).offDiag) := by
    simp [Fintype.card_prod, Fintype.card_coe, Finset.offDiag_card, hJ, h3, he]
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩).2
  obtain ⟨⟨e,rev⟩,hh⟩ := hsur ⟨(v,w),Finset.mem_offDiag.mpr ⟨hJ ▸ hv,hJ ▸ hw,hnv⟩⟩
  have hcoords := congrArg Subtype.val hh
  refine ⟨e.val,e.property,?_,?_,hnv⟩
  · cases rev <;> simp [f,Prod.mk.injEq] at hcoords
    · exact Or.inl hcoords.1.symm
    · exact Or.inr hcoords.1.symm
  · cases rev <;> simp [f,Prod.mk.injEq] at hcoords
    · exact Or.inr hcoords.2.symm
    · exact Or.inl hcoords.2.symm

private theorem FlatEdge.join_mem_line {p : Pieces4} {e : Fin 4 × Fin 4} {E : FlatEdge p e}
    {v : Vertex} (hv : E.endpoint v) : v.point ∈ E.axis.line E.level := by
  rcases hv with rfl | rfl
  · exact E.first_on_line
  · exact E.last_on_line

private theorem distinct_join_indices {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {e f : FlatEdgeIndex p} {u v w : Vertex} (he : (hp.flatEdge e.property).joins u v)
    (hf : (hp.flatEdge f.property).joins u w) (hvw : v ≠ w) : e ≠ f := by
  rintro rfl
  rcases (FlatEdge.endpoint_iff_of_joins he).mp hf.2.1 with h | h
  · exact hf.2.2 h.symm
  · exact hvw h.symm

private theorem axis_ne_of_adjacent {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {e f g : FlatEdgeIndex p} {u v w : Vertex}
    (he : (hp.flatEdge e.property).joins u v) (hf : (hp.flatEdge f.property).joins u w)
    (hg : (hp.flatEdge g.property).joins v w) :
    (hp.flatEdge e.property).axis ≠ (hp.flatEdge f.property).axis := by
  let E := hp.flatEdge e.property
  let F := hp.flatEdge f.property
  intro ha
  have huE := FlatEdge.join_mem_line he.1
  have hvE := FlatEdge.join_mem_line he.2.1
  have huF := FlatEdge.join_mem_line hf.1
  have hwF := FlatEdge.join_mem_line hf.2.1
  change E.axis = F.axis at ha
  change u.point ∈ E.axis.line E.level at huE
  change v.point ∈ E.axis.line E.level at hvE
  change u.point ∈ F.axis.line F.level at huF
  change w.point ∈ F.axis.line F.level at hwF
  rw [← ha] at huF hwF
  have hk : E.level = F.level := by
    have hh : (E.level : ℝ) = F.level := huE.symm.trans huF
    exact_mod_cast hh
  rw [← hk] at hwF
  have interval_coord {x y z : Vertex} (hx : x.point ∈ E.axis.line E.level)
      (hy : y.point ∈ E.axis.line E.level) (hz : z.point ∈ E.axis.line E.level)
      (h : along E.axis z.point ∈ uIcc (along E.axis x.point) (along E.axis y.point)) :
      z.point ∈ segment ℝ x.point y.point :=
    (along_segment_iff hx hy hz).mpr h
  have no_middle {a b c : Vertex} {i j : FlatEdgeIndex p}
      (hi : (hp.flatEdge i.property).joins a b)
      (hj : (hp.flatEdge j.property).joins a c) (hbc : b ≠ c)
      (h : c.point ∈ segment ℝ a.point b.point) : False := by
    have hne := distinct_join_indices hp hi hj hbc
    rw [← FlatEdge.support_of_joins hi] at h
    obtain ⟨t,ht,hti,_⟩ := hp.flat_edges_meet_at_endpoints i.property j.property
      (fun hh => hne (Subtype.ext hh)) h ((hp.flatEdge j.property).endpoint_mem hj.2.1)
    have ht' := Vertex.point_injective ht
    subst t
    exact ((FlatEdge.endpoint_iff_of_joins hi).mp hti).elim hj.2.2.symm hbc.symm
  have ordered (x y z : ℝ) :
      z ∈ uIcc x y ∨ y ∈ uIcc x z ∨ x ∈ uIcc y z := by
    simp only [Set.mem_uIcc]
    by_cases hxy : x ≤ y <;> by_cases hxz : x ≤ z <;> by_cases hyz : y ≤ z
    all_goals (try push Not at *); grind
  rcases ordered (along E.axis u.point) (along E.axis v.point) (along E.axis w.point) with h | h | h
  · exact no_middle he hf hg.2.2 (interval_coord huE hvE hwF h)
  · exact no_middle hf he hg.2.2.symm (interval_coord huE hwF hvE h)
  · exact no_middle hg (FlatEdge.joins_symm he) hf.2.2.symm (interval_coord hvE hwF huE h)

def triangleAxis (i : Fin 3) : Axis := ![.x,.y,.sum] i

/-- The three sides are actual inner interfaces, indexed by their lattice
axes. Each corner is indexed by the opposite side. -/
structure JunctionTriangle {n : ℤ} {p : Pieces4} (hp : Partitions n p) where
  corner : Fin 3 → Vertex
  side : Fin 3 → FlatEdgeIndex p
  corner_injective : Function.Injective corner
  junctions_exact : ∀ v, v ∈ junctionVertices n p 3 ↔ ∃ i, corner i = v
  axis : ∀ i, (hp.flatEdge (side i).property).axis = triangleAxis i
  joins : ∀ i j k, j ≠ i → k ≠ i → j ≠ k →
    (hp.flatEdge (side i).property).joins (corner j) (corner k)

set_option maxHeartbeats 2500000 in
theorem Partitions.junction_triangle {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) (h3 : (junctionVertices n p 3).card = 3)
    (h4 : (junctionVertices n p 4).card = 0) (he : (innerEdges hp).card = 3) :
    Nonempty (JunctionTriangle hp) := by
  classical
  obtain ⟨u,v,w,huv,huw,hvw,hs⟩ := Finset.card_eq_three.mp h3
  have hu : u ∈ junctionVertices n p 3 := by simp [hs]
  have hv : v ∈ junctionVertices n p 3 := by simp [hs]
  have hw : w ∈ junctionVertices n p 3 := by simp [hs]
  obtain ⟨ex,_,hx⟩ := hp.join_of_three_inner_edges hn h3 h4 he hv hw hvw
  obtain ⟨ey,_,hy⟩ := hp.join_of_three_inner_edges hn h3 h4 he hu hw huw
  obtain ⟨ez,_,hz⟩ := hp.join_of_three_inner_edges hn h3 h4 he hu hv huv
  have hxy := axis_ne_of_adjacent hp (FlatEdge.joins_symm hx) (FlatEdge.joins_symm hy) (FlatEdge.joins_symm hz)
  have hxz := axis_ne_of_adjacent hp hx (FlatEdge.joins_symm hz) (FlatEdge.joins_symm hy)
  have hyz := axis_ne_of_adjacent hp hy hz (FlatEdge.joins_symm hx)
  have build (a b c : Vertex) (e f g : FlatEdgeIndex p)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hq : junctionVertices n p 3 = {a,b,c})
      (h₀ : (hp.flatEdge e.property).joins b c)
      (h₁ : (hp.flatEdge f.property).joins a c)
      (h₂ : (hp.flatEdge g.property).joins a b)
      (ha : (hp.flatEdge e.property).axis = .x)
      (hb : (hp.flatEdge f.property).axis = .y)
      (hc : (hp.flatEdge g.property).axis = .sum) :
      Nonempty (JunctionTriangle hp) := by
    refine ⟨⟨![a,b,c], ![e,f,g], ?_, ?_, ?_, ?_⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro z
      simp only [hq,Finset.mem_insert,Finset.mem_singleton,Fin.exists_fin_succ]
      simp [eq_comm]
    · intro i
      fin_cases i <;> simpa [triangleAxis]
    · intro i j k hji hki hjk
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp_all only [Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, ne_eq] <;>
        first | exact h₀ | exact h₁ | exact h₂ | exact FlatEdge.joins_symm h₀ |
          exact FlatEdge.joins_symm h₁ | exact FlatEdge.joins_symm h₂ | contradiction
  cases hX : (hp.flatEdge ex.property).axis <;>
    cases hY : (hp.flatEdge ey.property).axis <;>
    cases hZ : (hp.flatEdge ez.property).axis <;>
    simp only [hX,hY,hZ,ne_eq, reduceCtorEq, not_true_eq_false] at hxy hxz hyz
  all_goals
    first
    | exact build u v w ex ey ez huv huw hvw hs hx hy hz hX hY hZ
    | exact build u w v ex ez ey huw huv hvw.symm (by rw [hs]; ext; simp; tauto)
        (FlatEdge.joins_symm hx) hz hy hX hZ hY
    | exact build v u w ey ex ez huv.symm hvw huw (by rw [hs]; ext; simp; tauto)
        hy hx (FlatEdge.joins_symm hz) hY hX hZ
    | exact build v w u ey ez ex hvw huv.symm huw.symm (by rw [hs]; ext; simp; tauto)
        (FlatEdge.joins_symm hy) (FlatEdge.joins_symm hz) hx hY hZ hX
    | exact build w u v ez ex ey huw.symm hvw.symm huv (by rw [hs]; ext; simp; tauto)
        hz (FlatEdge.joins_symm hx) (FlatEdge.joins_symm hy) hZ hX hY
    | exact build w v u ez ey ex hvw.symm huw.symm huv.symm (by rw [hs]; ext; simp; tauto)
        (FlatEdge.joins_symm hz) (FlatEdge.joins_symm hy) (FlatEdge.joins_symm hx) hZ hY hX

namespace JunctionTriangle

variable {n : ℤ} {p : Pieces4} {hp : Partitions n p} (T : JunctionTriangle hp)

noncomputable abbrev edge (i : Fin 3) := hp.flatEdge (T.side i).property

theorem on_side {i j : Fin 3} (h : j ≠ i) :
    (T.corner j).point ∈ (T.edge i).axis.line (T.edge i).level := by
  have hfin : ∀ a b : Fin 3, b ≠ a → ∃ c, c ≠ a ∧ b ≠ c := by decide
  obtain ⟨k,hki,hjk⟩ := hfin i j h
  exact FlatEdge.join_mem_line (T.joins i j k h hki hjk).1

theorem strict (i : Fin 3) : (T.corner i).point ∈ (hex n).strict :=
  (junction_three_node ((T.junctions_exact _).mpr ⟨i,rfl⟩)).2.1

theorem labels_card (i : Fin 3) : (vertexLabels p (T.corner i)).card = 3 :=
  (junction_three_node ((T.junctions_exact _).mpr ⟨i,rfl⟩)).2.2

theorem node (i : Fin 3) : IsNetworkNode n p (T.corner i) :=
  (junction_three_node ((T.junctions_exact _).mpr ⟨i,rfl⟩)).1

theorem coordinates :
    let x := (T.edge 0).level
    let y := (T.edge 1).level
    let s := (T.edge 2).level
    T.corner 0 = (s-y,y) ∧ T.corner 1 = (x,s-x) ∧ T.corner 2 = (x,y) := by
  have h01 := T.on_side (i := 1) (j := 0) (by decide)
  have h02 := T.on_side (i := 2) (j := 0) (by decide)
  have h10 := T.on_side (i := 0) (j := 1) (by decide)
  have h12 := T.on_side (i := 2) (j := 1) (by decide)
  have h20 := T.on_side (i := 0) (j := 2) (by decide)
  have h21 := T.on_side (i := 1) (j := 2) (by decide)
  rw [T.axis] at h01 h02 h10 h12 h20 h21
  simp only [triangleAxis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Axis.line, Axis.coord, Set.mem_ofPred_eq, Vertex.point, latticePoint] at h01 h02 h10 h12 h20 h21
  change (↑(T.corner 0).1 : ℝ) + ↑(T.corner 0).2 = ↑(T.edge 2).level at h02
  change (↑(T.corner 1).1 : ℝ) + ↑(T.corner 1).2 = ↑(T.edge 2).level at h12
  have h02' : (T.corner 0).1 + (T.corner 0).2 = (T.edge 2).level := by exact_mod_cast h02
  have h12' : (T.corner 1).1 + (T.corner 1).2 = (T.edge 2).level := by exact_mod_cast h12
  have h01' : (T.corner 0).2 = (T.edge 1).level := by exact_mod_cast h01
  have h10' : (T.corner 1).1 = (T.edge 0).level := by exact_mod_cast h10
  have h20' : (T.corner 2).1 = (T.edge 0).level := by exact_mod_cast h20
  have h21' : (T.corner 2).2 = (T.edge 1).level := by exact_mod_cast h21
  exact ⟨Prod.ext (by dsimp; omega) h01', Prod.ext h10' (by dsimp; omega), Prod.ext h20' h21'⟩

theorem positive_or_negative_size :
    (T.edge 2).level - (T.edge 0).level - (T.edge 1).level ≠ 0 := by
  intro h
  have ⟨h₀,_,h₂⟩ := T.coordinates
  have hh := T.corner_injective (show T.corner 0 = T.corner 2 by rw [h₀,h₂]; congr 1; omega)
  exact (by decide : (0 : Fin 3) ≠ 2) hh

end JunctionTriangle
end D5.S3.Geometry.Polygons.Roldan.FourPiece
