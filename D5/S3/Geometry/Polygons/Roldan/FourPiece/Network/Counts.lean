/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Network/Counts
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Incidence counts and the two possible graphs without a full chord. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.Network.FlatEdges

/-! Incidence counts and the two possible graphs without a full chord. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification (mem_real)
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (center_mem_iff)
open Set
open scoped BigOperators

theorem junction_three_node {n : ℤ} {p : Pieces4} {v : Vertex}
    (hv : v ∈ junctionVertices n p 3) :
    IsNetworkNode n p v ∧ v.point ∈ (hex n).strict ∧ (vertexLabels p v).card = 3 := by
  obtain ⟨hmem,hfull,hcard⟩ := Finset.mem_filter.mp hv
  exact ⟨⟨hmem,Or.inr (by omega)⟩,(hex_sectors_full_iff n v).mp hfull,hcard⟩

private theorem piece_has_strict_point {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    (i : Fin 4) : ∃ z ∈ piece p i, z ∈ (hex n).strict := by
  obtain ⟨c,hc⟩ := hp.nonempty i
  have hh : c ∈ (hex n).cells := hp.cover ▸ Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hc⟩
  exact ⟨c.center,center_mem_iff.mpr hc,
    ((hex n).whole_iff_center c).mp ((hex n).mem_cells c |>.mp hh)⟩

private theorem coord_in_strict_hex {n : ℤ} {z : Plane} (h : z ∈ (hex n).strict) (a : Axis) :
    -(n : ℝ) < a.coord z ∧ a.coord z < n := by
  rcases h with ⟨hx,hx',hy,hy',hs,hs'⟩
  cases a
  · simpa [hex, Axis.coord] using And.intro hx hx'
  · simpa [hex, Axis.coord] using And.intro hy hy'
  · simpa [hex, Axis.coord] using And.intro hs hs'

theorem FlatEdge.level_strict {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {e : Fin 4 × Fin 4} (E : FlatEdge p e) : -n < E.level ∧ E.level < n := by
  obtain ⟨x,hx,hx'⟩ := piece_has_strict_point hp e.1
  obtain ⟨y,hy,hy'⟩ := piece_has_strict_point hp e.2
  obtain ⟨hxlo,hxhi⟩ := coord_in_strict_hex hx' E.axis
  obtain ⟨hylo,hyhi⟩ := coord_in_strict_hex hy' E.axis
  have h : -(n : ℝ) < (E.level : ℝ) ∧ (E.level : ℝ) < n := by
    rcases E.separates with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨hxlo.trans_le (h₁ hx), lt_of_le_of_lt (h₂ hy) hyhi⟩
    · exact ⟨hylo.trans_le (h₂ hy), lt_of_le_of_lt (h₁ hx) hxhi⟩
  exact_mod_cast h

def along (a : Axis) (z : Plane) : ℝ :=
  if a = .x then z.2 else z.1

private theorem along_inj {a : Axis} {k : ℤ} {x y : Plane}
    (hx : x ∈ a.line k) (hy : y ∈ a.line k) (h : along a x = along a y) : x = y := by
  apply Prod.ext <;> cases a <;> simp [Axis.line, Axis.coord, along] at hx hy h ⊢ <;>
    linarith

private theorem along_combo (a : Axis) (s t : ℝ) (x y : Plane) :
    along a (s • x + t • y) = s * along a x + t * along a y := by
  cases a <;> rfl

private noncomputable def lineLow (a : Axis) (n k : ℤ) : ℝ :=
  max (-(n : ℝ)) (if a = .sum then (k : ℝ)-n else -(n : ℝ)-k)

private noncomputable def lineHigh (a : Axis) (n k : ℤ) : ℝ :=
  min (n : ℝ) (if a = .sum then (k : ℝ)+n else (n : ℝ)-k)

private theorem line_hex_bounds {n k : ℤ} {a : Axis} {z : Plane}
    (hz : z ∈ a.line k) (hlo : -n < k) (hhi : k < n) :
    (z ∈ (hex n).region ↔ lineLow a n k ≤ along a z ∧ along a z ≤ lineHigh a n k) ∧
    (z ∈ (hex n).strict ↔ lineLow a n k < along a z ∧ along a z < lineHigh a n k) := by
  have hlo' : (-(n:ℝ)) < k := by exact_mod_cast hlo
  have hhi' : (k:ℝ) < n := by exact_mod_cast hhi
  cases a <;>
    simp only [lineLow, lineHigh, along, Axis.line, Axis.coord, Bounds.region,
      Bounds.strict, hex, Int.cast_neg, Set.mem_ofPred_eq, between, max_le_iff, le_min_iff,
      max_lt_iff, lt_min_iff, reduceCtorEq, ite_true, ite_false, and_assoc] at hz ⊢
  all_goals
    constructor <;> constructor <;> intro h
    all_goals
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h
      try obtain ⟨h₄,h₅,h₆⟩ := h₄
      repeat' first | constructor | linarith

theorem segment_spans_line {n k : ℤ} {a : Axis} {x y : Plane}
    (hlo : -n < k) (hhi : k < n)
    (hx : x ∈ a.line k) (hy : y ∈ a.line k) (hne : x ≠ y)
    (hxH : x ∈ (hex n).region) (hyH : y ∈ (hex n).region)
    (hxb : x ∉ (hex n).strict) (hyb : y ∉ (hex n).strict) :
    (hex n).region ∩ a.line k ⊆ segment ℝ x y := by
  have bound {z : Plane} (hz : z ∈ a.line k) (hzH : z ∈ (hex n).region)
      (hzb : z ∉ (hex n).strict) : along a z = lineLow a n k ∨ along a z = lineHigh a n k := by
    have h₁ := (line_hex_bounds hz hlo hhi).1.mp hzH
    have h₂ := mt (line_hex_bounds hz hlo hhi).2.mpr hzb
    push Not at h₂
    by_cases he : along a z = lineLow a n k
    · exact Or.inl he
    · refine Or.inr (le_antisymm h₁.2 ?_)
      exact h₂ (lt_of_le_of_ne h₁.1 (Ne.symm he))
  rintro z ⟨hzH,hz⟩
  have hzbounds := (line_hex_bounds hz hlo hhi).1.mp hzH
  have hmem : along a z ∈ segment ℝ (along a x) (along a y) := by
    rcases bound hx hxH hxb with h₁ | h₁ <;> rcases bound hy hyH hyb with h₂ | h₂
    · exact False.elim (hne (along_inj hx hy (h₁.trans h₂.symm)))
    · rw [segment_eq_Icc (by linarith [hzbounds.1,hzbounds.2])]
      simpa [h₁,h₂] using hzbounds
    · rw [segment_symm, segment_eq_Icc (by linarith [hzbounds.1,hzbounds.2])]
      simpa [h₁,h₂] using hzbounds
    · exact False.elim (hne (along_inj hx hy (h₁.trans h₂.symm)))
  obtain ⟨s,t,hs,ht,hst,he⟩ := hmem
  have hline := segment_subset_line hx hy (show s • x + t • y ∈ segment ℝ x y from
    ⟨s,t,hs,ht,hst,rfl⟩)
  exact ⟨s,t,hs,ht,hst,along_inj hline hz ((along_combo a s t x y).trans he)⟩

/-- Any extracted edge with two boundary endpoints gives an actual full chord. -/
theorem FlatEdge.full_chord_of_boundary_endpoints {n : ℤ} {p : Pieces4}
    (hn : 0 < n) (hp : Partitions n p) {e : Fin 4 × Fin 4} (he : e ∈ flatEdgePairs p)
    (E : FlatEdge p e) (h₁ : E.first.point ∉ (hex n).strict)
    (h₂ : E.last.point ∉ (hex n).strict) : HasFullChord n p := by
  obtain ⟨hlo,hhi⟩ := E.level_strict hp
  have hsub : E.support ⊆ (hex n).region := by
    rw [FlatEdge.support, ← E.interface_eq]
    exact fun _ h => hp.piece_subset_hex hn _ h.1
  refine ⟨E.axis,E.level,hlo,hhi,?_⟩
  intro z hz
  have hz' := segment_spans_line hlo hhi E.first_on_line E.last_on_line
    (Vertex.point_injective.ne E.distinct) (hsub (left_mem_segment _ _ _))
    (hsub (right_mem_segment _ _ _)) h₁ h₂ hz
  have hz'' : z ∈ piece p e.1 ∩ piece p e.2 := E.interface_eq.symm ▸ hz'
  exact ⟨e.1,e.2,ne_of_lt (mem_flatEdgePairs.mp he).1,hz''.1,hz''.2⟩

abbrev FlatEdgeIndex (p : Pieces4) := {e // e ∈ flatEdgePairs p}

noncomputable def incidentDegree {n : ℤ} {p : Pieces4} (hp : Partitions n p) (v : Vertex) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : FlatEdgeIndex p => (hp.flatEdge e.property).endpoint v).card

theorem Partitions.incident_degree_at_node {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {v : Vertex} (hv : IsNetworkNode n p v) :
    incidentDegree hp v = (transitionRays p v).card := by
  classical
  unfold incidentDegree
  rw [← Fintype.card_subtype, ← Fintype.card_coe]
  exact Fintype.card_congr (hp.node_incidence hv).symm

private theorem Partitions.incident_degree_at_boundary {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) {v : Vertex} (hv : v ∈ hexVertices n)
    (hb : v.point ∉ (hex n).strict) :
    incidentDegree hp v = BoundaryEndsAt n p v := by
  rw [hp.incident_degree_at_node ⟨hv,Or.inl hb⟩, hp.boundary_transition_count hn hv hb]

private theorem Partitions.incident_degree_interior {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) {v : Vertex} (hv : v ∈ hexVertices n)
    (hs : v.point ∈ (hex n).strict) :
    incidentDegree hp v =
      (if v ∈ junctionVertices n p 3 then 3 else 0) +
      (if v ∈ junctionVertices n p 4 then 4 else 0) := by
  classical
  have hfull := (hex_sectors_full_iff n v).mpr hs
  have hle : (vertexLabels p v).card ≤ 4 := by
    simpa using Finset.card_le_univ (vertexLabels p v)
  by_cases h : 3 ≤ (vertexLabels p v).card
  · rw [hp.incident_degree_at_node ⟨hv,Or.inr h⟩,hp.interior_transition_count hs (by omega)]
    have h34 : (vertexLabels p v).card = 3 ∨ (vertexLabels p v).card = 4 := by omega
    rcases h34 with hh | hh <;> simp [junctionVertices,hv,hfull,hh]
  · have he : (Finset.univ.filter fun e : FlatEdgeIndex p =>
        (hp.flatEdge e.property).endpoint v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have hv' := (hp.flatEdge e.property).endpoint_at_node hn hp e.property (Finset.mem_filter.mp he).2
      exact hv'.2.elim (fun hb => hb hs) h
    unfold incidentDegree
    rw [he]
    have h3 : (vertexLabels p v).card ≠ 3 := by omega
    have h4 : (vertexLabels p v).card ≠ 4 := by omega
    simp [junctionVertices,h3,h4]

private theorem sum_degree_indicator (n : ℤ) (p : Pieces4) (d : ℕ) :
    (∑ v ∈ hexVertices n, if v ∈ junctionVertices n p d then d else 0) =
      d * (junctionVertices n p d).card := by
  rw [← Finset.sum_filter]
  have he : (hexVertices n).filter (fun v => v ∈ junctionVertices n p d) =
      junctionVertices n p d := by
    ext v
    simp [junctionVertices]
  rw [he]
  simp [mul_comm]

theorem Partitions.total_degree {n : ℤ} {p : Pieces4} (hn : 0 < n) (hp : Partitions n p) :
    ∑ v ∈ hexVertices n, incidentDegree hp v =
      BoundaryEnds n p + 3 * (junctionVertices n p 3).card + 4 * (junctionVertices n p 4).card := by
  calc
    _ = ∑ v ∈ hexVertices n, (BoundaryEndsAt n p v +
        (if v ∈ junctionVertices n p 3 then 3 else 0) +
        (if v ∈ junctionVertices n p 4 then 4 else 0)) := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hs : v.point ∈ (hex n).strict
      · have hfull := (hex_sectors_full_iff n v).mpr hs
        rw [hp.incident_degree_interior hn hv hs, BoundaryEndsAt, ite_eq_left hfull, zero_add]
      · have hfull := mt (hex_sectors_full_iff n v).mp hs
        rw [hp.incident_degree_at_boundary hn hv hs]
        have h3 : v ∉ junctionVertices n p 3 := by simp [junctionVertices,hfull]
        have h4 : v ∉ junctionVertices n p 4 := by simp [junctionVertices,hfull]
        simp [h3,h4]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_degree_indicator, sum_degree_indicator]
      rfl

private theorem FlatEdge.sum_endpoints_on {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e)
    (S : Finset Vertex) :
    (∑ v ∈ S, if E.endpoint v then 1 else 0) =
      (if E.first ∈ S then 1 else 0) + (if E.last ∈ S then 1 else 0) := by
  calc
    _ = ∑ v ∈ S, ((if v = E.first then 1 else 0) + (if v = E.last then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h₁ : v = E.first
      · subst v
        simp [FlatEdge.endpoint,E.distinct]
      · simp [FlatEdge.endpoint,h₁]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private theorem Partitions.sum_incident_degree_on {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    (S : Finset Vertex) :
    (∑ v ∈ S, incidentDegree hp v) =
      ∑ e : FlatEdgeIndex p, ((if (hp.flatEdge e.property).first ∈ S then 1 else 0) +
        (if (hp.flatEdge e.property).last ∈ S then 1 else 0)) := by
  classical
  calc
    _ = ∑ v ∈ S, ∑ e : FlatEdgeIndex p, if (hp.flatEdge e.property).endpoint v then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_boole,Nat.cast_id,incidentDegree]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      exact (hp.flatEdge e.property).sum_endpoints_on S

noncomputable def boundaryVertices (n : ℤ) : Finset Vertex := by
  classical
  exact (hexVertices n).filter fun v => v.point ∉ (hex n).strict

@[simp] theorem mem_boundaryVertices {n : ℤ} {v : Vertex} :
    v ∈ boundaryVertices n ↔ v ∈ hexVertices n ∧ v.point ∉ (hex n).strict := by
  classical
  simp [boundaryVertices]

theorem Partitions.boundary_degree_sum {n : ℤ} {p : Pieces4} (hn : 0 < n) (hp : Partitions n p) :
    ∑ v ∈ boundaryVertices n, incidentDegree hp v = BoundaryEnds n p := by
  classical
  unfold BoundaryEnds
  rw [← Finset.sum_filter_add_sum_filter_not (s := hexVertices n)
    (p := fun v => v.point ∉ (hex n).strict) (f := BoundaryEndsAt n p)]
  have he : (∑ v ∈ (hexVertices n).filter (fun v => ¬v.point ∉ (hex n).strict),
        BoundaryEndsAt n p v) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have hs : v.point ∈ (hex n).strict := not_not.mp (Finset.mem_filter.mp hv).2
    simp [BoundaryEndsAt,(hex_sectors_full_iff n v).mpr hs]
  rw [he,add_zero]
  apply Finset.sum_congr rfl
  intro v hv
  obtain ⟨hm,hs⟩ := mem_boundaryVertices.mp hv
  exact hp.incident_degree_at_boundary hn hm hs

noncomputable def innerEdges {n : ℤ} {p : Pieces4} (hp : Partitions n p) :
    Finset (FlatEdgeIndex p) := by
  classical
  exact Finset.univ.filter fun e =>
    (hp.flatEdge e.property).first.point ∈ (hex n).strict ∧
    (hp.flatEdge e.property).last.point ∈ (hex n).strict

/-- The endpoint-incidence equation for the actual extracted network in the
absence of a full chord. -/
theorem Partitions.no_chord_incidence {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) (hC : ¬ HasFullChord n p) :
    3 * (junctionVertices n p 3).card + 4 * (junctionVertices n p 4).card =
      BoundaryEnds n p + 2 * (innerEdges hp).card := by
  classical
  have hbound := (hp.boundary_degree_sum hn).symm.trans (hp.sum_incident_degree_on (boundaryVertices n))
  have htotal := hp.total_degree hn
  rw [hp.sum_incident_degree_on] at htotal
  have hedge (e : FlatEdgeIndex p) :
      (if (hp.flatEdge e.property).first ∈ hexVertices n then 1 else 0) +
        (if (hp.flatEdge e.property).last ∈ hexVertices n then 1 else 0) =
      2 * ((if (hp.flatEdge e.property).first ∈ boundaryVertices n then 1 else 0) +
        (if (hp.flatEdge e.property).last ∈ boundaryVertices n then 1 else 0)) +
      2 * (if e ∈ innerEdges hp then 1 else 0) := by
    let E := hp.flatEdge e.property
    have hfirst := (E.endpoint_at_node hn hp e.property (Or.inl rfl)).1
    have hlast := (E.endpoint_at_node hn hp e.property (Or.inr rfl)).1
    change (if E.first ∈ hexVertices n then 1 else 0) +
        (if E.last ∈ hexVertices n then 1 else 0) = _
    by_cases h₁ : E.first.point ∈ (hex n).strict <;> by_cases h₂ : E.last.point ∈ (hex n).strict
    all_goals
      try
        dsimp [E] at hfirst hlast h₁ h₂
        simp [innerEdges,E,hfirst,hlast,h₁,h₂]
    exact (hC (E.full_chord_of_boundary_endpoints hn hp e.property h₁ h₂)).elim
  have hR :
      (∑ e : FlatEdgeIndex p, (
        2 * ((if (hp.flatEdge e.property).first ∈ boundaryVertices n then 1 else 0) +
          (if (hp.flatEdge e.property).last ∈ boundaryVertices n then 1 else 0)) +
          2 * (if e ∈ innerEdges hp then 1 else 0))) =
      2 * BoundaryEnds n p + 2 * (innerEdges hp).card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hbound,
      Finset.sum_boole,Nat.cast_id]
    congr 2
    exact congrArg Finset.card (by ext e; simp)
  have hc := Finset.sum_congr (rfl : (Finset.univ : Finset (FlatEdgeIndex p)) = _) (fun e _ => hedge e)
  rw [htotal,hR] at hc
  omega

theorem odd_defect_one_no_chord_incidence {n : ℤ} {p : Pieces4} (hn : 3 ≤ n) (ho : Odd n)
    (hp : Partitions n p) (hd : defect p = 1) :
    3 * (junctionVertices n p 3).card + 4 * (junctionVertices n p 4).card =
      BoundaryEnds n p + 2 * (innerEdges hp).card := by
  apply hp.no_chord_incidence (by omega)
  rintro ⟨a,k,hlo,hhi,hc⟩
  exact odd_defect_one_no_full_chord (by omega) ho hp hd hlo hhi hc

theorem edge_eq_of_support_eq {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {e f : FlatEdgeIndex p} (h : (hp.flatEdge e.property).support = (hp.flatEdge f.property).support) :
    e = f := by
  by_contra hn
  let E := hp.flatEdge e.property
  let z := (1/2 : ℝ) • E.first.point + (1/2 : ℝ) • E.last.point
  have hz : z ∈ openSegment ℝ E.first.point E.last.point :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hz' : z ∈ E.support := openSegment_subset_segment _ _ _ hz
  obtain ⟨v,hv,hvE,_⟩ := hp.flat_edges_meet_at_endpoints e.property f.property
    (fun he => hn (Subtype.ext he)) hz' (h ▸ hz')
  rcases hvE with hvE | hvE
  · have hn' := Vertex.point_injective.ne E.distinct
    exact hn' (left_mem_openSegment_iff.mp (hv.symm.trans (congrArg Vertex.point hvE) ▸ hz))
  · have hn' := Vertex.point_injective.ne E.distinct
    exact hn' (right_mem_openSegment_iff.mp (hv.symm.trans (congrArg Vertex.point hvE) ▸ hz))

def junctions (n : ℤ) (p : Pieces4) : Finset Vertex :=
  junctionVertices n p 3 ∪ junctionVertices n p 4

private theorem card_junctions (n : ℤ) (p : Pieces4) :
    (junctions n p).card = (junctionVertices n p 3).card + (junctionVertices n p 4).card := by
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro v h₁ h₂
  have h₁' := (Finset.mem_filter.mp h₁).2.2
  have h₂' := (Finset.mem_filter.mp h₂).2.2
  omega

theorem inner_endpoints_junctions {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) {e : FlatEdgeIndex p} (he : e ∈ innerEdges hp) :
    (hp.flatEdge e.property).first ∈ junctions n p ∧
      (hp.flatEdge e.property).last ∈ junctions n p := by
  classical
  let E := hp.flatEdge e.property
  have hs : E.first.point ∈ (hex n).strict ∧ E.last.point ∈ (hex n).strict :=
    (Finset.mem_filter.mp he).2
  have step {v : Vertex} (hv : E.endpoint v) (hs : v.point ∈ (hex n).strict) :
      v ∈ junctions n p := by
    obtain ⟨hm,hd⟩ := E.endpoint_at_node hn hp e.property hv
    have hge := hd.resolve_left (not_not_intro hs)
    have hle : (vertexLabels p v).card ≤ 4 := by simpa using Finset.card_le_univ (vertexLabels p v)
    have h34 : (vertexLabels p v).card = 3 ∨ (vertexLabels p v).card = 4 := by omega
    simpa [junctions,junctionVertices,hm,(hex_sectors_full_iff n v).mpr hs] using h34
  exact ⟨step (Or.inl rfl) hs.1,step (Or.inr rfl) hs.2⟩

/-- There is at most one straight interface edge for any pair of junctions. -/
theorem Partitions.simple_graph_bound {n : ℤ} {p : Pieces4} (hn : 0 < n) (hp : Partitions n p) :
    2 * (innerEdges hp).card ≤
      ((junctionVertices n p 3).card + (junctionVertices n p 4).card) *
      ((junctionVertices n p 3).card + (junctionVertices n p 4).card - 1) := by
  classical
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
  simpa [Fintype.card_prod, Fintype.card_coe, Finset.offDiag_card, card_junctions,
    Nat.mul_sub_left_distrib, mul_comm, pow_two] using Fintype.card_le_of_injective f hf

private theorem card_edgePairs_le (p : Pieces4) : (flatEdgePairs p).card ≤ 6 := by
  let T := Finset.univ.filter (fun e : Fin 4 × Fin 4 => e.1 < e.2)
  have he : T.card = 6 := by decide
  rw [← he]
  apply Finset.card_le_card
  intro e h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_flatEdgePairs.mp h).1⟩

theorem Partitions.no_chord_edge_count {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) (hC : ¬ HasFullChord n p) :
    BoundaryEnds n p + (innerEdges hp).card = (flatEdgePairs p).card := by
  have htotal := hp.total_degree hn
  rw [hp.sum_incident_degree_on] at htotal
  have he : (∑ e : FlatEdgeIndex p,
      ((if (hp.flatEdge e.property).first ∈ hexVertices n then 1 else 0) +
        (if (hp.flatEdge e.property).last ∈ hexVertices n then 1 else 0))) =
      2 * (flatEdgePairs p).card := by
    trans ∑ _ : FlatEdgeIndex p, (2 : ℕ)
    · apply Finset.sum_congr rfl
      intro e _
      let E := hp.flatEdge e.property
      have h₁ := (E.endpoint_at_node hn hp e.property (Or.inl rfl)).1
      have h₂ := (E.endpoint_at_node hn hp e.property (Or.inr rfl)).1
      change (if E.first ∈ hexVertices n then 1 else 0) +
        (if E.last ∈ hexVertices n then 1 else 0) = _
      simp [h₁,h₂]
    · simp [mul_comm]
  rw [he] at htotal
  have hi := hp.no_chord_incidence hn hC
  omega

/-- In the no-chord case the boundary-end lower bound follows from the
incidence identity, simplicity, and the six possible pairs of labels. -/
theorem Partitions.boundary_ends_ge_three_without_chord {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) (hC : ¬ HasFullChord n p) :
    3 ≤ BoundaryEnds n p := by
  have ha := hp.angle_count hn
  have hi := hp.no_chord_incidence hn hC
  have hs := hp.simple_graph_bound hn
  have he := hp.no_chord_edge_count hn hC
  have hle := card_edgePairs_le p
  generalize BoundaryEnds n p = b at *
  generalize (junctionVertices n p 3).card = t at *
  generalize (junctionVertices n p 4).card = f at *
  generalize (innerEdges hp).card = e at *
  by_contra! hb
  have hf : f ≤ 3 := by omega
  have ht : t ≤ 6 := by omega
  interval_cases b <;> interval_cases f <;> interval_cases t <;> simp at hs <;> omega

theorem along_segment_iff {a : Axis} {k : ℤ} {x y z : Plane}
    (hx : x ∈ a.line k) (hy : y ∈ a.line k) (hz : z ∈ a.line k) :
    z ∈ segment ℝ x y ↔ along a z ∈ Set.uIcc (along a x) (along a y) := by
  rw [← segment_eq_uIcc]
  constructor
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    exact ⟨s,t,hs,ht,hst,(along_combo _ _ _ _ _).symm⟩
  · rintro ⟨s,t,hs,ht,hst,h⟩
    have hline := segment_subset_line hx hy (show s • x + t • y ∈ segment ℝ x y from
      ⟨s,t,hs,ht,hst,rfl⟩)
    exact ⟨s,t,hs,ht,hst,along_inj hline hz ((along_combo _ _ _ _ _).trans h)⟩

theorem FlatEdge.other_endpoint {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e)
    {v : Vertex} (h : E.endpoint v) :
    ∃ w : Vertex, E.endpoint w ∧ w ≠ v ∧ E.support = segment ℝ v.point w.point := by
  rcases h with rfl | rfl
  · exact ⟨E.last,Or.inr rfl,E.distinct.symm,rfl⟩
  · exact ⟨E.first,Or.inl rfl,E.distinct,segment_symm _ _ _⟩

theorem FlatEdge.support_on_line {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e) :
    E.support ⊆ E.axis.line E.level :=
  segment_subset_line E.first_on_line E.last_on_line

private theorem same_axis_of_rays {a b : Axis} {k l : ℤ} {v : Vertex} {d : Fin 6}
    (ha : raySegment v d ⊆ a.line k) (hb : raySegment v (d+3) ⊆ b.line l) :
    a = b := by
  have h₁ := line_gradient_iff a k v (v + ray d)
    (ha (left_mem_segment _ _ _)) (ha (right_mem_segment _ _ _))
  have h₂ := line_gradient_iff b l v (v + ray (d+3))
    (hb (left_mem_segment _ _ _)) (hb (right_mem_segment _ _ _))
  cases a <;> cases b <;> try rfl
  all_goals
    fin_cases d <;> simp [ray, Fin.reduceAdd] at h₁ h₂

/-- Two edges reaching the boundary in opposite directions from one
junction give a full chord in the actual network. -/
theorem Partitions.opposite_boundary_edges_chord {n : ℤ} {p : Pieces4}
    (hn : 0 < n) (hp : Partitions n p)
    {e f : FlatEdgeIndex p} {v : Vertex} {d : Fin 6}
    (he : (hp.flatEdge e.property).endpoint v)
    (hf : (hp.flatEdge f.property).endpoint v)
    (hd : raySegment v d ⊆ (hp.flatEdge e.property).support)
    (hd' : raySegment v (d+3) ⊆ (hp.flatEdge f.property).support)
    (heB : ∀ w, (hp.flatEdge e.property).endpoint w → w ≠ v → w.point ∉ (hex n).strict)
    (hfB : ∀ w, (hp.flatEdge f.property).endpoint w → w ≠ v → w.point ∉ (hex n).strict) :
    HasFullChord n p := by
  let E := hp.flatEdge e.property
  let F := hp.flatEdge f.property
  obtain ⟨x,hx,hxne,hxseg⟩ := E.other_endpoint he
  obtain ⟨y,hy,hyne,hyseg⟩ := F.other_endpoint hf
  have ha : E.axis = F.axis :=
    same_axis_of_rays (hd.trans E.support_on_line) (hd'.trans F.support_on_line)
  have hvL := E.support_on_line (E.endpoint_mem he)
  have hvL' := F.support_on_line (F.endpoint_mem hf)
  have hk : E.level = F.level := by
    rw [← ha] at hvL'
    have h : (E.level : ℝ) = F.level := hvL.symm.trans hvL'
    exact_mod_cast h
  have hxL := E.support_on_line (E.endpoint_mem hx)
  have hyL := F.support_on_line (F.endpoint_mem hy)
  rw [← ha, ← hk] at hyL
  have hne : x ≠ y := by
    intro h
    have hEF : E.support = F.support := hxseg.trans (h ▸ hyseg).symm
    have h' : d = d+3 := (E.endpoint_direction he).unique hd (hEF.symm ▸ hd')
    have hnn : ∀ d : Fin 6, d ≠ d+3 := by decide
    exact hnn d h'
  have hxH := (mem_hexVertices hn).mp (E.endpoint_at_node hn hp e.property hx).1
  have hyH := (mem_hexVertices hn).mp (F.endpoint_at_node hn hp f.property hy).1
  obtain ⟨hlo,hhi⟩ := E.level_strict hp
  refine ⟨E.axis,E.level,hlo,hhi,?_⟩
  intro z hz
  have hh := segment_spans_line hlo hhi hxL hyL
    (Vertex.point_injective.ne hne) hxH hyH (heB x hx hxne) (hfB y hy hyne) hz
  have hm := (along_segment_iff hxL hyL hz.2).mp hh
  rcases Set.uIcc_subset_uIcc_union_uIcc (b := along E.axis v.point) hm with h | h
  · have hs := (along_segment_iff hxL hvL hz.2).mpr h
    rw [segment_symm, ← hxseg] at hs
    exact (hp.flat_edges_cover_network hn z).mpr ⟨e,hs⟩
  · have hs := (along_segment_iff hvL hyL hz.2).mpr h
    rw [← hyseg] at hs
    exact (hp.flat_edges_cover_network hn z).mpr ⟨f,hs⟩

private theorem four_rays_opposite :
    ∀ S : Finset (Fin 6), S.card = 4 → ∃ d, d ∈ S ∧ d+3 ∈ S := by decide

theorem Partitions.four_junction_forces_inner_edge {n : ℤ} {p : Pieces4}
    (hn : 0 < n) (hp : Partitions n p) (hC : ¬ HasFullChord n p) :
    (junctionVertices n p 4).card = 0 ∨ 0 < (innerEdges hp).card := by
  classical
  by_contra! h
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
  obtain ⟨hm,hfull,hfour⟩ := Finset.mem_filter.mp hv
  have hs := (hex_sectors_full_iff n v).mp hfull
  have hdeg := (hp.interior_transition_count hs (by omega)).trans hfour
  obtain ⟨d,hd,hd'⟩ := four_rays_opposite _ hdeg
  obtain ⟨e,he,_⟩ := hp.transition_unique_flat_edge hd
  obtain ⟨f,hf,_⟩ := hp.transition_unique_flat_edge hd'
  have hend {e : FlatEdgeIndex p} {d : Fin 6}
      (he : raySegment v d ⊆ (hp.flatEdge e.property).support) :
      (hp.flatEdge e.property).endpoint v := by
    exact (hp.flatEdge e.property).endpoint_of_ray_at_node hp e.property ⟨hm,Or.inr (by omega)⟩ he
  have hbound {e : FlatEdgeIndex p} (he : (hp.flatEdge e.property).endpoint v)
      (w : Vertex) (hw : (hp.flatEdge e.property).endpoint w) (hn : w ≠ v) :
      w.point ∉ (hex n).strict := by
    intro hws
    have hi : e ∈ innerEdges hp := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases he with h₁ | h₁ <;> rcases hw with h₂ | h₂
      · exact (hn (h₂.trans h₁.symm)).elim
      · exact ⟨h₁ ▸ hs,h₂ ▸ hws⟩
      · exact ⟨h₂ ▸ hws,h₁ ▸ hs⟩
      · exact (hn (h₂.trans h₁.symm)).elim
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Finset.card_pos.mpr ⟨e,hi⟩) h.2))
  exact hC (hp.opposite_boundary_edges_chord hn (hend he) (hend hf) he hf
    (hbound (hend he)) (hbound (hend hf)))

/-- The two no-chord cardinality alternatives in Proposition 7.1 for the
extracted network. The degree counts are of actual interior lattice vertices. -/
theorem Partitions.graph_counts_without_chord {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) (hC : ¬ HasFullChord n p) :
    (BoundaryEnds n p = 4 ∧ (junctionVertices n p 3).card = 2 ∧
      (junctionVertices n p 4).card = 0 ∧ (innerEdges hp).card = 1) ∨
    (BoundaryEnds n p = 3 ∧ (junctionVertices n p 3).card = 3 ∧
      (junctionVertices n p 4).card = 0 ∧ (innerEdges hp).card = 3) :=
  junction_counts_without_chord (hp.angle_count hn) (hp.boundary_ends_ge_three_without_chord hn hC)
    (hp.no_chord_incidence hn hC) (hp.simple_graph_bound hn) (hp.four_junction_forces_inner_edge hn hC)

end D5.S3.Geometry.Polygons.Roldan.FourPiece
