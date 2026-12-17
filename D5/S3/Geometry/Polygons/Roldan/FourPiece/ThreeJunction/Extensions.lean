/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/ThreeJunction/Extensions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The boundary extensions of a junction triangle. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeJunction.Pieces

/-! The boundary extensions of a junction triangle. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open Set

namespace JunctionTriangle

variable {n : ℤ} {p : Pieces4} {hp : Partitions n p} {T : JunctionTriangle hp}

theorem fin3_cases {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    ∀ a : Fin 3, a = i ∨ a = j ∨ a = k := by
  have h : ∀ i j k : Fin 3, j ≠ i → k ≠ i → j ≠ k → ∀ a : Fin 3, a = i ∨ a = j ∨ a = k := by decide
  exact h i j k hji hki hjk

theorem sum_gaps_permuted {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i)
    (hjk : j ≠ k) (z : Plane) : T.gap i z + T.gap j z + T.gap k z = T.length := by
  have h : ∀ i j k : Fin 3, j ≠ i → k ≠ i → j ≠ k →
      ∀ f : Fin 3 → ℝ, f i + f j + f k = f 0 + f 1 + f 2 := by
    intro a b c ha hb hc f
    fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
    all_goals
      ac_rfl
  rw [h i j k hji hki hjk (fun a => T.gap a z), T.gap_sum]

theorem labels_eq_of_edge_labels_eq {e f : FlatEdgeIndex p}
    (h : labels e.val = labels f.val) : e = f := by
  apply Subtype.ext
  have he := (mem_flatEdgePairs.mp e.property).1
  have hf := (mem_flatEdgePairs.mp f.property).1
  have h₀ : e.val.1 ∈ labels f.val := by rw [← h]; simp [labels]
  have h₁ : e.val.2 ∈ labels f.val := by rw [← h]; simp [labels]
  simp only [labels,Finset.mem_insert,Finset.mem_singleton] at h₀ h₁
  apply Prod.ext <;> rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;>
    first | assumption | omega

/-- The remaining edge at a degree-three corner ends on the boundary. -/
theorem third_edge (hn : 0 < n) (h4 : (junctionVertices n p 4).card = 0)
    {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    ∃ (e : FlatEdgeIndex p) (w : Vertex), e ≠ T.side j ∧ e ≠ T.side k ∧
      (hp.flatEdge e.property).joins (T.corner i) w ∧ w.point ∉ (hex n).strict := by
  classical
  let I := Finset.univ.filter fun e : FlatEdgeIndex p => (hp.flatEdge e.property).endpoint (T.corner i)
  have hdeg : I.card = 3 := by
    change incidentDegree hp (T.corner i) = 3
    rw [hp.incident_degree_at_node (T.node i),
      hp.interior_transition_count (T.strict i) (by rw [T.labels_card]; decide), T.labels_card]
  have hcard : ({T.side j,T.side k} : Finset (FlatEdgeIndex p)).card < I.card := by
    rw [hdeg, Finset.card_insert_of_notMem (by
      simpa only [Finset.mem_singleton] using T.side_injective.ne hjk), Finset.card_singleton]
    decide
  obtain ⟨e,hei,he⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have heJ : e ≠ T.side j := by intro h; exact he (by simp [h])
  have heK : e ≠ T.side k := by intro h; exact he (by simp [h])
  let E := hp.flatEdge e.property
  have hv : E.endpoint (T.corner i) := (Finset.mem_filter.mp hei).2
  obtain ⟨w,hw,hwi,hs⟩ := FlatEdge.other_endpoint E hv
  refine ⟨e,w,heJ,heK,⟨hv,hw,hwi.symm⟩,?_⟩
  intro hstrict
  have hIn : e ∈ innerEdges hp := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change E.first.point ∈ (hex n).strict ∧ E.last.point ∈ (hex n).strict
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact (hwi (hw.trans hv.symm)).elim
    · rw [← hv, ← hw]; exact ⟨T.strict i,hstrict⟩
    · rw [← hv, ← hw]; exact ⟨hstrict,T.strict i⟩
    · exact (hwi (hw.trans hv.symm)).elim
  have hjun : w ∈ junctions n p := by
    rcases hw with hw | hw
    · rw [hw]; exact (inner_endpoints_junctions hn hp hIn).1
    · rw [hw]; exact (inner_endpoints_junctions hn hp hIn).2
  have h4' : junctionVertices n p 4 = ∅ := Finset.card_eq_zero.mp h4
  have hjun' : w ∈ junctionVertices n p 3 := by simpa [junctions,h4'] using hjun
  obtain ⟨a,rfl⟩ := (T.junctions_exact _).mp hjun'
  have seq {b : Fin 3} (hb : (T.edge b).joins (T.corner i) (T.corner a)) :
      e = T.side b :=
    edge_eq_of_support_eq hp ((FlatEdge.support_of_joins ⟨hv,hw,hwi.symm⟩).trans
      (FlatEdge.support_of_joins hb).symm)
  rcases fin3_cases hji hki hjk a with ha | ha | ha
  · subst a; exact hwi rfl
  · subst a; exact heK (seq (T.joins k i j hki.symm hjk (fun h => hwi (congrArg T.corner h.symm))))
  · subst a; exact heJ (seq (T.joins j i k hji.symm hjk.symm (fun h => hwi (congrArg T.corner h.symm))))

private theorem third_edge_labels (L : Labels T)
    {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    {e : FlatEdgeIndex p} (heJ : e ≠ T.side j) (heK : e ≠ T.side k)
    (hv : (hp.flatEdge e.property).endpoint (T.corner i)) :
    labels e.val = {L.outside j,L.outside k} := by
  let E := hp.flatEdge e.property
  have hm : (T.corner i).point ∈ piece p e.val.1 ∩ piece p e.val.2 :=
    E.interface_eq.symm ▸ E.endpoint_mem hv
  have h₁ := mem_vertexLabels.mpr hm.1
  have h₂ := mem_vertexLabels.mpr hm.2
  rw [L.corner_labels hji hki hjk] at h₁ h₂
  simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
  have hn := ne_of_lt (mem_flatEdgePairs.mp e.property).1
  have badJ (h : labels e.val = {L.center,L.outside j}) : False :=
    heJ (labels_eq_of_edge_labels_eq (h.trans (L.side_labels j).symm))
  have badK (h : labels e.val = {L.center,L.outside k}) : False :=
    heK (labels_eq_of_edge_labels_eq (h.trans (L.side_labels k).symm))
  have eqLabels {a b : Fin 4} (ha : e.val.1 = a) (hb : e.val.2 = b) :
      labels e.val = {a,b} := by simp [labels,ha,hb]
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
  · exact (hn (h₁.trans h₂.symm)).elim
  · exact (badJ (eqLabels h₁ h₂)).elim
  · exact (badK (eqLabels h₁ h₂)).elim
  · exact (badJ ((eqLabels h₁ h₂).trans (Finset.pair_comm _ _))).elim
  · exact (hn (h₁.trans h₂.symm)).elim
  · exact eqLabels h₁ h₂
  · exact (badK ((eqLabels h₁ h₂).trans (Finset.pair_comm _ _))).elim
  · exact (eqLabels h₁ h₂).trans (Finset.pair_comm _ _)
  · exact (hn (h₁.trans h₂.symm)).elim

private theorem outside_separates {L : Labels T} {j k : Fin 3} (hjk : j ≠ k)
    {e : FlatEdgeIndex p} (he : labels e.val = {L.outside j,L.outside k}) :
    let E := hp.flatEdge e.property
    (piece p (L.outside j) ⊆ E.axis.lower E.level ∧
      piece p (L.outside k) ⊆ E.axis.upper E.level) ∨
    (piece p (L.outside j) ⊆ E.axis.upper E.level ∧
      piece p (L.outside k) ⊆ E.axis.lower E.level) := by
  have hj : L.outside j ∈ labels e.val := by simp [he]
  have hk : L.outside k ∈ labels e.val := by simp [he]
  simp only [labels,Finset.mem_insert,Finset.mem_singleton] at hj hk
  have hjk' := L.outside_injective.ne hjk
  dsimp
  rcases hj with hj | hj <;> rcases hk with hk | hk
  · exact (hjk' (hj.trans hk.symm)).elim
  · rw [hj,hk]; exact (hp.flatEdge e.property).separates
  · rw [hj,hk]
    exact (hp.flatEdge e.property).separates.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
  · exact (hjk' (hj.trans hk.symm)).elim

private theorem outside_mem_edge {L : Labels T} {j k : Fin 3}
    {e : FlatEdgeIndex p} (he : labels e.val = {L.outside j,L.outside k}) {z : Plane}
    (hz : z ∈ (hp.flatEdge e.property).support) :
    z ∈ piece p (L.outside j) ∧ z ∈ piece p (L.outside k) := by
  have h : z ∈ piece p e.val.1 ∩ piece p e.val.2 := (hp.flatEdge e.property).interface_eq.symm ▸ hz
  have hj : L.outside j ∈ labels e.val := by simp [he]
  have hk : L.outside k ∈ labels e.val := by simp [he]
  simp only [labels, Finset.mem_insert, Finset.mem_singleton] at hj hk
  exact ⟨hj.elim (fun x => x ▸ h.1) (fun x => x ▸ h.2),
    hk.elim (fun x => x ▸ h.1) (fun x => x ▸ h.2)⟩

/-- An actual boundary edge continues side `j` beyond corner `i`.
The gap at the corner opposite `k` selects the outward direction. -/
structure Extension (L : Labels T) (i j k : Fin 3) where
  edge : FlatEdgeIndex p
  boundary : Vertex
  joins : (hp.flatEdge edge.property).joins (T.corner i) boundary
  at_boundary : boundary.point ∉ (hex n).strict
  axis : (hp.flatEdge edge.property).axis = (T.edge j).axis
  level : (hp.flatEdge edge.property).level = (T.edge j).level
  labels_eq : labels edge.val = {L.outside j,L.outside k}
  outward : T.gap k boundary.point < 0
  gap_boundary : T.gap j boundary.point = 0
  outside_other : ∀ z ∈ piece p (L.outside k), 0 ≤ T.gap j z

theorem exists_extension (hn : 0 < n) (h4 : (junctionVertices n p 4).card = 0)
    (L : Labels T) {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    Nonempty (Extension L i j k) ∨ Nonempty (Extension L i k j) := by
  obtain ⟨e,w,heJ,heK,hjoin,hB⟩ := third_edge (T := T) hn h4 hji hki hjk
  let E := hp.flatEdge e.property
  have hlabels := third_edge_labels L hji hki hjk heJ heK hjoin.1
  have hw := outside_mem_edge hlabels (E.endpoint_mem hjoin.2.1)
  have hj := (L.gap_separates j).2 _ hw.1
  have hk := (L.gap_separates k).2 _ hw.2
  have haxis : ∃ a, E.axis = triangleAxis a := by
    cases h : E.axis
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨a,ha⟩ := haxis
  have hvL := FlatEdge.support_on_line E (E.endpoint_mem hjoin.1)
  have hwL := FlatEdge.support_on_line E (E.endpoint_mem hjoin.2.1)
  have hsimilar {a : Fin 3} (h : E.axis = triangleAxis a) :
      T.gap a w.point = T.gap a (T.corner i).point := by
    rw [h] at hvL hwL
    exact T.gap_eq_of_same_line a hwL hvL
  have gone (ha : E.axis = triangleAxis i) : False := by
    have hI := hsimilar ha
    rw [T.gap_corner, ite_eq_left rfl] at hI
    have hs := sum_gaps_permuted (T := T) hji hki hjk w.point
    have hj' : T.gap j w.point = 0 := by linarith
    have hk' : T.gap k w.point = 0 := by linarith
    have same (r : Fin 3) : T.gap r w.point = T.gap r (T.corner i).point := by
      rcases fin3_cases hji hki hjk r with rfl | rfl | rfl
      · exact hsimilar ha
      · simpa [T.gap_corner,hji] using hj'
      · simpa [T.gap_corner,hki] using hk'
    exact hjoin.2.2 (Vertex.point_injective (T.gap_injective (same 0) (same 1)).symm)
  have build {j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
      (ha : E.axis = triangleAxis j)
      (hlabels : labels e.val = {L.outside j,L.outside k})
      (hk : T.gap k w.point ≤ 0) : Nonempty (Extension L i j k) := by
    have ha' : E.axis = (T.edge j).axis := ha.trans (T.axis j).symm
    have hl : E.level = (T.edge j).level := by
      have hu := hvL
      rw [ha'] at hu
      have heq : (E.level : ℝ) = (T.edge j).level := hu.symm.trans (T.on_side hji.symm)
      exact_mod_cast heq
    have hj' : T.gap j w.point = 0 := by simpa [T.gap_corner,hji] using hsimilar ha
    have hk' : T.gap k w.point < 0 := by
      apply lt_of_le_of_ne hk
      intro hK
      have hI := sum_gaps_permuted (T := T) hji hki hjk w.point
      have same (r : Fin 3) : T.gap r w.point = T.gap r (T.corner i).point := by
        rcases fin3_cases hji hki hjk r with rfl | rfl | rfl
        · rw [T.gap_corner, ite_eq_left rfl]; linarith
        · simpa [T.gap_corner,hji] using hj'
        · simpa [T.gap_corner,hki] using hK
      exact hjoin.2.2 (Vertex.point_injective (T.gap_injective (same 0) (same 1)).symm)
    have hsep := outside_separates hjk hlabels
    change (piece p (L.outside j) ⊆ E.axis.lower E.level ∧
      piece p (L.outside k) ⊆ E.axis.upper E.level) ∨
      (piece p (L.outside j) ⊆ E.axis.upper E.level ∧
      piece p (L.outside k) ⊆ E.axis.lower E.level) at hsep
    rw [ha',hl] at hsep
    have hjc : (T.corner j).point ∈ piece p (L.outside k) := by
      apply mem_vertexLabels.mp (T.sideLabels_subset (i := k) hjk ?_)
      simp [L.side_labels]
    have hpos : ¬ T.gap j (T.corner j).point ≤ 0 := by
      rw [T.gap_corner, ite_eq_left rfl]
      exact T.length_pos.not_ge
    refine ⟨⟨e,w,hjoin,hB,ha',hl,hlabels,hk',hj',?_⟩⟩
    rcases T.gap_side_iff j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      rcases hsep with ⟨_,hh⟩ | ⟨_,hh⟩
    · rw [← h₂] at hh; exact (hpos (hh hjc)).elim
    · rw [← h₁] at hh; exact fun _ hz => hh hz
    · rw [← h₁] at hh; exact fun _ hz => hh hz
    · rw [← h₂] at hh; exact (hpos (hh hjc)).elim
  rcases fin3_cases hji hki hjk a with rfl | rfl | rfl
  · exact (gone ha).elim
  · exact Or.inl (build hji hki hjk ha hlabels hk)
  · exact Or.inr (build hki hji hjk.symm ha (by rw [hlabels,Finset.pair_comm]) hj)

private theorem chord_of_double_extension (hn : 0 < n) (L : Labels T)
    {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (A : Extension L i j k) (B : Extension L k j i) : HasFullChord n p := by
  let E := T.edge j
  have hi := T.on_side hji.symm
  have hk := T.on_side hjk.symm
  have hx := (T.gap_zero_iff j A.boundary.point).mp A.gap_boundary
  have hy := (T.gap_zero_iff j B.boundary.point).mp B.gap_boundary
  have hne : A.boundary.point ≠ B.boundary.point := by
    intro heq
    have ha := A.outward
    have hb := B.outward
    rw [← heq] at hb
    have hs := sum_gaps_permuted (T := T) hji hki hjk A.boundary.point
    linarith [A.gap_boundary,T.length_pos]
  have hj := ((hp.flatEdge A.edge.property).endpoint_at_node hn hp A.edge.property A.joins.2.1).1
  have hl := ((hp.flatEdge B.edge.property).endpoint_at_node hn hp B.edge.property B.joins.2.1).1
  obtain ⟨hlo,hhi⟩ := E.level_strict hp
  refine ⟨E.axis,E.level,hlo,hhi,?_⟩
  intro z hz
  have hseg := segment_spans_line hlo hhi hx hy hne
    ((mem_hexVertices hn).mp hj) ((mem_hexVertices hn).mp hl) A.at_boundary B.at_boundary hz
  have hz' := (along_segment_iff hx hy hz.2).mp hseg
  rcases Set.uIcc_subset_uIcc_union_uIcc (b := along E.axis (T.corner i).point) hz' with h | h
  · have hs := (along_segment_iff hx hi hz.2).mpr h
    rw [segment_symm, ← FlatEdge.support_of_joins A.joins] at hs
    exact (hp.flat_edges_cover_network hn z).mpr ⟨A.edge,hs⟩
  · rcases Set.uIcc_subset_uIcc_union_uIcc (b := along E.axis (T.corner k).point) h with h | h
    · have hs := (along_segment_iff hi hk hz.2).mpr h
      rw [← FlatEdge.support_of_joins (T.joins j i k hji.symm hjk.symm hki.symm)] at hs
      exact (hp.flat_edges_cover_network hn z).mpr ⟨T.side j,hs⟩
    · have hs := (along_segment_iff hk hy hz.2).mpr h
      rw [← FlatEdge.support_of_joins B.joins] at hs
      exact (hp.flat_edges_cover_network hn z).mpr ⟨B.edge,hs⟩

/-- The two cyclic assignments of boundary continuations. Every side is
continued at exactly one endpoint. -/
theorem cyclic_extensions (hn : 0 < n) (h4 : (junctionVertices n p 4).card = 0)
    (hC : ¬ HasFullChord n p) (L : Labels T) :
    (Nonempty (Extension L 0 1 2) ∧ Nonempty (Extension L 1 2 0) ∧
      Nonempty (Extension L 2 0 1)) ∨
    (Nonempty (Extension L 0 2 1) ∧ Nonempty (Extension L 1 0 2) ∧
      Nonempty (Extension L 2 1 0)) := by
  have h₀ := exists_extension hn h4 L (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have h₁ := exists_extension hn h4 L (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  have h₂ := exists_extension hn h4 L (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  have badAC : Nonempty (Extension L 0 1 2) → Nonempty (Extension L 2 1 0) → False := by
    rintro ⟨A⟩ ⟨C⟩
    exact hC (chord_of_double_extension hn L (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) A C)
  have badBC : Nonempty (Extension L 1 0 2) → Nonempty (Extension L 2 0 1) → False := by
    rintro ⟨B⟩ ⟨C⟩
    exact hC (chord_of_double_extension hn L (i := 1) (j := 0) (k := 2)
      (by decide) (by decide) (by decide) B C)
  have badAB : Nonempty (Extension L 0 2 1) → Nonempty (Extension L 1 2 0) → False := by
    rintro ⟨A⟩ ⟨B⟩
    exact hC (chord_of_double_extension hn L (i := 0) (j := 2) (k := 1)
      (by decide) (by decide) (by decide) A B)
  rcases h₀ with A | A <;> rcases h₁ with B | B <;> rcases h₂ with C | C
  all_goals
    first
    | exact Or.inl ⟨A,B,C⟩
    | exact Or.inr ⟨A,B,C⟩
    | exact (badAC A C).elim
    | exact (badBC B C).elim
    | exact (badAB A B).elim

end JunctionTriangle
end D5.S3.Geometry.Polygons.Roldan.FourPiece
