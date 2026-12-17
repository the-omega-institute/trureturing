/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/TwoJunction/Incidence
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Edges, directions, and possible rays at the two junctions. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.Network.Counts

/-! Edges, directions, and possible rays at the two junctions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open Set

theorem FlatEdge.other_end_along_ray {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e)
    {v w : Vertex} (hv : E.endpoint v) (hw : E.endpoint w) (hne : w ≠ v)
    {d : Fin 6} (hd : raySegment v d ⊆ E.support) :
    ∃ m : ℤ, 0 < m ∧ w = v + m • ray d := by
  have hline {x : Vertex} (hx : E.endpoint x) : x.point ∈ E.axis.line E.level := by
    rcases hx with h | h <;> rw [h]
    · exact E.first_on_line
    · exact E.last_on_line
  have hs : E.support = segment ℝ v.point w.point := by
    rcases hv with h₁ | h₁ <;> rcases hw with h₂ | h₂
    · exact (hne (h₂.trans h₁.symm)).elim
    · rw [h₁,h₂]; rfl
    · rw [h₁,h₂,segment_symm]; rfl
    · exact (hne (h₂.trans h₁.symm)).elim
  obtain ⟨a,m,hm,ha⟩ := lattice_line_direction (hline hv) (hline hw) (Ne.symm hne)
  have hh := raySegment_subset_segment v a hm
  rw [← ha, ← hs] at hh
  have hda := (E.endpoint_direction hv).unique hd hh
  exact ⟨m,hm,hda ▸ ha⟩

theorem FlatEdge.reverse_ray {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e)
    {v w : Vertex} (hv : E.endpoint v) (hw : E.endpoint w) (hne : w ≠ v)
    {d : Fin 6} (hd : raySegment v d ⊆ E.support) :
    raySegment w (d+3) ⊆ E.support := by
  obtain ⟨m,hm,h⟩ := E.other_end_along_ray hv hw hne hd
  have he : w + m • ray (d+3) = v := by
    rw [ray_opposite_add,h,zsmul_neg,add_neg_cancel_right]
  have hs := raySegment_subset_segment w (d+3) hm
  rw [he] at hs
  exact hs.trans ((convex_segment _ _).segment_subset (E.endpoint_mem hw) (E.endpoint_mem hv))

/-- The unique internal edge joins the two degree-three vertices.
Every other segment has exactly one of these vertices as an endpoint. -/
structure TwoJunctionIncidence {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    (e : FlatEdgeIndex p) : Prop where
  first_junction : (hp.flatEdge e.property).first ∈ junctionVertices n p 3
  last_junction : (hp.flatEdge e.property).last ∈ junctionVertices n p 3
  exterior : ∀ f : FlatEdgeIndex p, f ≠ e →
    ∃ v w : Vertex, (hp.flatEdge e.property).endpoint v ∧
      (hp.flatEdge f.property).endpoint v ∧ (hp.flatEdge f.property).endpoint w ∧
      v ≠ w ∧ w.point ∉ (hex n).strict ∧
      (hp.flatEdge f.property).support = segment ℝ v.point w.point

theorem Partitions.two_junction_incidence {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) (hn : 0 < n) (hc : ¬ HasFullChord n p)
    (h3 : (junctionVertices n p 3).card = 2)
    (h4 : (junctionVertices n p 4).card = 0) (he : (innerEdges hp).card = 1) :
    ∃ e : FlatEdgeIndex p, TwoJunctionIncidence hp e := by
  classical
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp he
  let E := hp.flatEdge e.property
  have Ein : e ∈ innerEdges hp := he.symm ▸ Finset.mem_singleton_self e
  have Estrict : E.first.point ∈ (hex n).strict ∧ E.last.point ∈ (hex n).strict :=
    (Finset.mem_filter.mp Ein).2
  have hend {f : FlatEdgeIndex p} {v : Vertex} (hv : (hp.flatEdge f.property).endpoint v)
      (hs : v.point ∈ (hex n).strict) : v ∈ junctionVertices n p 3 := by
    obtain ⟨hm,hb | hd⟩ := (hp.flatEdge f.property).endpoint_at_node hn hp f.property hv
    · exact (hb hs).elim
    have hle : (vertexLabels p v).card ≤ 4 := by
      simpa using Finset.card_le_univ (vertexLabels p v)
    have hfull := (hex_sectors_full_iff n v).mpr hs
    have hcard : (vertexLabels p v).card = 3 := by
      by_contra h
      have hv4 : v ∈ junctionVertices n p 4 := Finset.mem_filter.mpr ⟨hm,hfull,by omega⟩
      have := Finset.card_pos.mpr ⟨_,hv4⟩
      omega
    exact Finset.mem_filter.mpr ⟨hm,hfull,hcard⟩
  have hEf := hend (f := e) (Or.inl rfl) Estrict.1
  have hEl := hend (f := e) (Or.inr rfl) Estrict.2
  have hJ : junctionVertices n p 3 = {E.first,E.last} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    · simp [h3, E.distinct]
  refine ⟨e,hEf,hEl,?_⟩
  intro f hf
  let F := hp.flatEdge f.property
  have hfout : ¬ (F.first.point ∈ (hex n).strict ∧ F.last.point ∈ (hex n).strict) := by
    intro hh
    have: f ∈ innerEdges hp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
    exact hf (Finset.mem_singleton.mp (he ▸ this))
  have locate {v : Vertex} (hv : F.endpoint v) (hs : v.point ∈ (hex n).strict) :
      E.endpoint v := by
    have hh := hend (f := f) hv hs
    rw [hJ] at hh
    simpa [FlatEdge.endpoint] using hh
  by_cases hs : F.first.point ∈ (hex n).strict
  · exact ⟨F.first,F.last,locate (Or.inl rfl) hs,Or.inl rfl,Or.inr rfl,F.distinct,
      fun h => hfout ⟨hs,h⟩,rfl⟩
  · have ht : F.last.point ∈ (hex n).strict := by
      by_contra h
      exact hc (F.full_chord_of_boundary_endpoints hn hp f.property hs h)
    exact ⟨F.last,F.first,locate (Or.inr rfl) ht,Or.inr rfl,Or.inl rfl,F.distinct.symm,
      hs,segment_symm _ _ _⟩

theorem TwoJunctionIncidence.other_end_boundary {n : ℤ} {p : Pieces4}
    {hp : Partitions n p} {e f : FlatEdgeIndex p} (h : TwoJunctionIncidence hp e)
    (hf : f ≠ e) {v w : Vertex}
    (hv : (hp.flatEdge e.property).endpoint v)
    (hvf : (hp.flatEdge f.property).endpoint v)
    (hwf : (hp.flatEdge f.property).endpoint w) (hwv : w ≠ v) :
    w.point ∉ (hex n).strict := by
  obtain ⟨u,t,_,hu,ht,hn,htb,_⟩ := h.exterior f hf
  have hvs : v.point ∈ (hex n).strict := by
    rcases hv with rfl | rfl
    · exact (junction_three_node h.first_junction).2.1
    · exact (junction_three_node h.last_junction).2.1
  let F := hp.flatEdge f.property
  change F.endpoint v at hvf
  change F.endpoint w at hwf
  change F.endpoint u at hu
  change F.endpoint t at ht
  have hvu : v = u := by
    rcases hvf with hvf | hvf <;> rcases hu with hu | hu
    · exact hvf.trans hu.symm
    · rcases ht with ht | ht
      · exact (htb (ht.trans hvf.symm ▸ hvs)).elim
      · exact (hn (hu.trans ht.symm)).elim
    · rcases ht with ht | ht
      · exact (hn (hu.trans ht.symm)).elim
      · exact (htb (ht.trans hvf.symm ▸ hvs)).elim
    · exact hvf.trans hu.symm
  suffices w = t from this ▸ htb
  rcases hwf with hwf | hwf <;> rcases ht with ht | ht
  · exact hwf.trans ht.symm
  · rcases hu with hu | hu
    · exact (hwv (hwf.trans (hvu.trans hu).symm)).elim
    · exact (hn (hu.trans ht.symm)).elim
  · rcases hu with hu | hu
    · exact (hn (hu.trans ht.symm)).elim
    · exact (hwv (hwf.trans (hvu.trans hu).symm)).elim
  · exact hwf.trans ht.symm

theorem TwoJunctionIncidence.opposite_boundary_impossible {n : ℤ} {p : Pieces4}
    {hp : Partitions n p} {e : FlatEdgeIndex p} (h : TwoJunctionIncidence hp e)
    (hn : 0 < n) (hc : ¬ HasFullChord n p) {v : Vertex}
    (hv : (hp.flatEdge e.property).endpoint v) {d : Fin 6}
    (hd : d ∈ transitionRays p v) (hd' : d+3 ∈ transitionRays p v) :
    raySegment v d ⊆ (hp.flatEdge e.property).support ∨
      raySegment v (d+3) ⊆ (hp.flatEdge e.property).support := by
  have hvj : v ∈ junctionVertices n p 3 := by
    rcases hv with rfl | rfl
    · exact h.first_junction
    · exact h.last_junction
  have hvn := (junction_three_node hvj).1
  obtain ⟨f,hf,_⟩ := hp.transition_unique_flat_edge hd
  obtain ⟨g,hg,_⟩ := hp.transition_unique_flat_edge hd'
  have hvf := (hp.flatEdge f.property).endpoint_of_ray_at_node hp f.property hvn hf
  have hvg := (hp.flatEdge g.property).endpoint_of_ray_at_node hp g.property hvn hg
  by_cases hfe : f = e
  · exact Or.inl (hfe ▸ hf)
  by_cases hge : g = e
  · exact Or.inr (hge ▸ hg)
  exact (hc (hp.opposite_boundary_edges_chord hn hvf hvg hf hg
    (fun _ hw hn => h.other_end_boundary hfe hv hvf hw hn)
    (fun _ hw hn => h.other_end_boundary hge hv hvg hw hn))).elim

theorem FlatEdge.support_from_ray {p : Pieces4} {f : Fin 4 × Fin 4} (F : FlatEdge p f)
    {v : Vertex} (hv : F.endpoint v) {d : Fin 6} (hd : raySegment v d ⊆ F.support)
    {z : Plane} (hz : z ∈ F.support) :
    ∃ t : ℝ, 0 ≤ t ∧ z = v.point + t • (ray d).point := by
  obtain ⟨w,hw,hn,hs⟩ := F.other_endpoint hv
  obtain ⟨m,hm,he⟩ := F.other_end_along_ray hv hw hn hd
  rw [hs,he,point_add_zsmul] at hz
  obtain ⟨a,b,_,hb,hab,rfl⟩ := hz
  refine ⟨b * (m : ℝ),mul_nonneg hb (by exact_mod_cast hm.le),?_⟩
  rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, smul_smul]

private theorem ray_line_zsmul {a : Axis} {k : ℤ} {v : Vertex} {d : Fin 6}
    (hv : v.point ∈ a.line k) (hd : (v + ray d).point ∈ a.line k)
    (x : Vertex) (hx : x.point ∈ a.line k) (m : ℤ) :
    (x + m • ray d).point ∈ a.line k := by
  have hh := point_add_zsmul v (ray d) 1
  simp only [Int.cast_one, one_smul] at hh
  rw [hh] at hd
  rw [point_add_zsmul]
  have hd0 : a.coord (ray d).point = 0 := by
    cases a <;> simp [Axis.line, Axis.coord] at hv hd ⊢ <;> linarith
  cases a <;> simp [Axis.line, Axis.coord, smul_eq_mul] at hx hd0 ⊢
  · rw [hd0,mul_zero,add_zero,hx]
  · rw [hd0,mul_zero,add_zero,hx]
  · linear_combination hx + (m : ℝ) * hd0

theorem TwoJunctionIncidence.double_extension_chord {n : ℤ} {p : Pieces4}
    {hp : Partitions n p} {e : FlatEdgeIndex p} (h : TwoJunctionIncidence hp e)
    (hn : 0 < n) {d : Fin 6}
    (hd : raySegment (hp.flatEdge e.property).first d ⊆ (hp.flatEdge e.property).support)
    (hx : d+3 ∈ transitionRays p (hp.flatEdge e.property).first)
    (hy : d ∈ transitionRays p (hp.flatEdge e.property).last) :
    HasFullChord n p := by
  let E := hp.flatEdge e.property
  let v := E.first
  let w := E.last
  have hv : E.endpoint v := Or.inl rfl
  have hw : E.endpoint w := Or.inr rfl
  have hd' := E.reverse_ray hv hw E.distinct.symm hd
  have hne : d ≠ d+3 := by fin_cases d <;> decide
  obtain ⟨f,hf,_⟩ := hp.transition_unique_flat_edge hx
  obtain ⟨g,hg,_⟩ := hp.transition_unique_flat_edge hy
  have hfne : f ≠ e := by
    intro he
    rw [he] at hf
    exact hne ((E.endpoint_direction hv).unique hd hf)
  have hgne : g ≠ e := by
    intro he
    rw [he] at hg
    exact hne ((E.endpoint_direction hw).unique hg hd')
  let F := hp.flatEdge f.property
  let G := hp.flatEdge g.property
  have hvF := F.endpoint_of_ray_at_node hp f.property (junction_three_node h.first_junction).1 hf
  have hwG := G.endpoint_of_ray_at_node hp g.property (junction_three_node h.last_junction).1 hg
  obtain ⟨x,hxF,hxv,hF⟩ := F.other_endpoint hvF
  obtain ⟨y,hyG,hyw,hG⟩ := G.other_endpoint hwG
  have hxb := h.other_end_boundary hfne hv hvF hxF hxv
  have hyb := h.other_end_boundary hgne hw hwG hyG hyw
  obtain ⟨l,hl,hxe⟩ := F.other_end_along_ray hvF hxF hxv hf
  obtain ⟨m,hm,hwe⟩ := E.other_end_along_ray hv hw E.distinct.symm hd
  obtain ⟨r,hr,hye⟩ := G.other_end_along_ray hwG hyG hyw hg
  change x = v + l • ray (d+3) at hxe
  change y = w + r • ray d at hye
  rw [ray_opposite_add, zsmul_neg, ← neg_zsmul] at hxe
  have hxy : x ≠ y := by
    intro he
    have hxy := hxe.symm.trans (he.trans (hye.trans (congrArg (· + r • ray d) hwe)))
    have hx := congrArg Prod.fst hxy
    have hy := congrArg Prod.snd hxy
    fin_cases d <;> norm_num [ray,zsmul_eq_mul] at hx hy <;> omega
  have hline : (v + ray d).point ∈ E.axis.line E.level :=
    segment_subset_line E.first_on_line E.last_on_line (hd (right_mem_segment _ _ _))
  have hxL : x.point ∈ E.axis.line E.level := by
    rw [hxe]
    exact ray_line_zsmul E.first_on_line hline v E.first_on_line (-l)
  have hyL : y.point ∈ E.axis.line E.level := by
    rw [hye]
    exact ray_line_zsmul E.first_on_line hline w E.last_on_line r
  have hxH := (mem_hexVertices hn).mp (F.endpoint_at_node hn hp f.property hxF).1
  have hyH := (mem_hexVertices hn).mp (G.endpoint_at_node hn hp g.property hyG).1
  obtain ⟨hlo,hhi⟩ := E.level_strict hp
  refine ⟨E.axis,E.level,hlo,hhi,?_⟩
  intro z hz
  have hseg := segment_spans_line hlo hhi hxL hyL (Vertex.point_injective.ne hxy)
    hxH hyH hxb hyb hz
  have hi := (along_segment_iff hxL hyL hz.2).mp hseg
  apply (hp.flat_edges_cover_network hn z).mpr
  rcases Set.uIcc_subset_uIcc_union_uIcc (b := along E.axis v.point) hi with hi | hi
  · refine ⟨f,?_⟩
    rw [hF,segment_symm]
    exact (along_segment_iff hxL E.first_on_line hz.2).mpr hi
  · rcases Set.uIcc_subset_uIcc_union_uIcc (b := along E.axis w.point) hi with hi | hi
    · exact ⟨e,(along_segment_iff E.first_on_line E.last_on_line hz.2).mpr hi⟩
    · exact ⟨g,hG.symm ▸ (along_segment_iff E.last_on_line hyL hz.2).mpr hi⟩

/-- The same double-extension obstruction with the other endpoint first. -/
theorem TwoJunctionIncidence.no_double_extension {n : ℤ} {p : Pieces4}
    {hp : Partitions n p} {e : FlatEdgeIndex p} (h : TwoJunctionIncidence hp e)
    (hn : 0 < n) (hc : ¬ HasFullChord n p) {v w : Vertex}
    (hv : (hp.flatEdge e.property).endpoint v)
    (hw : (hp.flatEdge e.property).endpoint w) (hvw : v ≠ w)
    {d : Fin 6} (hd : raySegment v d ⊆ (hp.flatEdge e.property).support) :
    ¬(d+3 ∈ transitionRays p v ∧ d ∈ transitionRays p w) := by
  rintro ⟨hx,hy⟩
  have hd' := (hp.flatEdge e.property).reverse_ray hv hw hvw.symm hd
  rcases hv with hf | hl <;> rcases hw with hf' | hl'
  · exact hvw (hf.trans hf'.symm)
  · exact hc (h.double_extension_chord hn (hf ▸ hd) (hf ▸ hx) (hl' ▸ hy))
  · have he : ∀ a : Fin 6, a+3+3 = a := by decide
    rw [← he d] at hy
    exact hc (h.double_extension_chord hn (hf' ▸ hd') (hf' ▸ hy) (hl ▸ hx))
  · exact hvw (hl.trans hl'.symm)

private theorem consecutive_sectors_of_no_transition {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) {v : Vertex} (hv : v.point ∈ (hex n).strict)
    {d : Fin 6} {i : Fin 4} (hi : d-1 ∈ sectors (p i) v)
    (hd : d ∉ transitionRays p v) : d ∈ sectors (p i) v := by
  obtain ⟨j,hj⟩ := hp.sector_has_label
    (show d ∈ sectors (hex n).cells v by rw [(hex_sectors_full_iff n v).mpr hv]; simp)
  by_cases hij : j = i
  · exact hij ▸ hj
  · exact (hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,i,hij,hj,hi⟩)).elim

private theorem sectors_card_le_three_of_junction {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) {v : Vertex} (hv : v ∈ junctionVertices n p 3) (i : Fin 4) :
    (sectors (p i) v).card ≤ 3 := by
  classical
  by_cases h : (sectors (p i) v).Nonempty
  · rcases (sector_pattern _ (sectors_closed (hp.convex i) v) h).1 with hfull | ⟨d,hblock⟩
    · have hsub : vertexLabels p v ⊆ {i} := by
        intro j hj
        by_contra hn
        have hne := (Finset.mem_filter.mp hj).2
        rw [full_piece_other_empty hp hfull (Ne.symm (Finset.notMem_singleton.mp hn))] at hne
        exact Finset.not_nonempty_empty hne
      have hcard := Finset.card_le_card hsub
      rw [(junction_three_node hv).2.2, Finset.card_singleton] at hcard
      omega
    · rcases hblock with h₁ | h₂ | h₃
      · rw [h₁]; simp
      · rw [h₂]; exact (Finset.card_insert_le _ _).trans (by simp)
      · rw [h₃]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem three_rays_no_large_gap {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) {v : Vertex} (hv : v ∈ junctionVertices n p 3) (d : Fin 6) :
    d ∈ transitionRays p v ∨ d+1 ∈ transitionRays p v ∨ d+2 ∈ transitionRays p v := by
  classical
  by_contra! h
  have hs := (junction_three_node hv).2.1
  obtain ⟨i,hi⟩ := hp.sector_has_label
    (show d-1 ∈ sectors (hex n).cells v by rw [(hex_sectors_full_iff n v).mpr hs]; simp)
  have ha := consecutive_sectors_of_no_transition hp hs hi h.1
  have hb := consecutive_sectors_of_no_transition hp hs
    (show d+1-1 ∈ sectors (p i) v by simpa using ha) h.2.1
  have hc := consecutive_sectors_of_no_transition hp hs
    (show d+2-1 ∈ sectors (p i) v by
      have he : ∀ d : Fin 6, d+2-1 = d+1 := by decide
      simpa only [he] using hb) h.2.2
  have hsub : ({d-1,d,d+1,d+2} : Finset (Fin 6)) ⊆ sectors (p i) v := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  have he : ∀ d : Fin 6, ({d-1,d,d+1,d+2} : Finset (Fin 6)).card = 4 := by decide
  rw [he] at hcard
  have := sectors_card_le_three_of_junction hp hv i
  omega

def YRays (S : Finset (Fin 6)) : Prop :=
  S = {0,2,4} ∨ S = {1,3,5}

instance (S : Finset (Fin 6)) : Decidable (YRays S) := by
  unfold YRays
  infer_instance

private theorem three_rays_y_or_opposite :
    ∀ S : Finset (Fin 6), S.card = 3 →
      (∀ d : Fin 6, d ∈ S ∨ d+1 ∈ S ∨ d+2 ∈ S) →
      YRays S ∨ ∃ d : Fin 6, d ∈ S ∧ d+3 ∈ S := by decide

theorem TwoJunctionIncidence.y_or_through {n : ℤ} {p : Pieces4}
    {hp : Partitions n p} {e : FlatEdgeIndex p} (h : TwoJunctionIncidence hp e)
    (hn : 0 < n) (hc : ¬ HasFullChord n p) {v : Vertex}
    (hv : (hp.flatEdge e.property).endpoint v) {d : Fin 6}
    (hd : raySegment v d ⊆ (hp.flatEdge e.property).support) :
    YRays (transitionRays p v) ∨ d+3 ∈ transitionRays p v := by
  have hvj : v ∈ junctionVertices n p 3 := by
    rcases hv with rfl | rfl
    · exact h.first_junction
    · exact h.last_junction
  obtain ⟨_,hs,hcard⟩ := junction_three_node hvj
  have hdg := (hp.interior_transition_count hs (by omega)).trans hcard
  rcases three_rays_y_or_opposite _ hdg (three_rays_no_large_gap hp hvj) with hy | ⟨a,ha,ha'⟩
  · exact Or.inl hy
  · right
    have he : ∀ a : Fin 6, a+3+3 = a := by decide
    rcases h.opposite_boundary_impossible hn hc hv ha ha' with h₁ | h₂
    · rwa [(hp.flatEdge e.property).endpoint_direction hv |>.unique hd h₁]
    · rwa [(hp.flatEdge e.property).endpoint_direction hv |>.unique hd h₂,he]

def InterfaceNetwork (p : Pieces4) : Set Plane :=
  {z | ∃ i j : Fin 4, i ≠ j ∧ z ∈ piece p i ∧ z ∈ piece p j}

def rayTrace (v : Vertex) (S : Finset (Fin 6)) : Set Plane :=
  {z | ∃ d ∈ S, ∃ t : ℝ, 0 ≤ t ∧ z = v.point + t • (ray d).point}

def twoJunctionTrace (v w : Vertex) (S T : Finset (Fin 6)) : Set Plane :=
  segment ℝ v.point w.point ∪ rayTrace v S ∪ rayTrace w T

theorem TwoJunctionIncidence.network_subset_trace {n : ℤ} {p : Pieces4}
    {hp : Partitions n p} {e : FlatEdgeIndex p} (h : TwoJunctionIncidence hp e)
    (hn : 0 < n) {v w : Vertex}
    (hv : (hp.flatEdge e.property).endpoint v) (hw : (hp.flatEdge e.property).endpoint w)
    (hne : v ≠ w) {d : Fin 6}
    (hd : raySegment v d ⊆ (hp.flatEdge e.property).support) :
    InterfaceNetwork p ⊆ twoJunctionTrace v w
      ((transitionRays p v).erase d) ((transitionRays p w).erase (d+3)) := by
  classical
  let E := hp.flatEdge e.property
  have hr := E.reverse_ray hv hw hne.symm hd
  have hseg : E.support = segment ℝ v.point w.point := by
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact (hne (hv.trans hw.symm)).elim
    · rw [hv,hw]; rfl
    · rw [hv,hw,segment_symm]; rfl
    · exact (hne (hv.trans hw.symm)).elim
  intro z hz
  obtain ⟨f,hf⟩ := (hp.flat_edges_cover_network hn z).mp hz
  by_cases hfe : f = e
  · rw [hfe,hseg] at hf
    exact Or.inl (Or.inl hf)
  obtain ⟨u,_,hu,huf,_,_,_,_⟩ := h.exterior f hfe
  let F := hp.flatEdge f.property
  obtain ⟨a,ha,_⟩ := F.endpoint_direction huf
  have hat : a ∈ transitionRays p u := (hp.transition_iff_segment_interface u a).mpr
    ⟨f.val.1,f.val.2,ne_of_lt (mem_flatEdgePairs.mp f.property).1,F.interface_eq.symm ▸ ha⟩
  obtain ⟨t,ht,hz⟩ := F.support_from_ray huf ha hf
  have huu : u = v ∨ u = w := by
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact (hne (hv.trans hw.symm)).elim
    · exact hu.imp (·.trans hv.symm) (·.trans hw.symm)
    · exact hu.symm.imp (·.trans hv.symm) (·.trans hw.symm)
    · exact (hne (hv.trans hw.symm)).elim
  rcases huu with rfl | rfl
  · have had : a ≠ d := by
      intro he
      subst a
      exact hfe ((hp.transition_unique_flat_edge hat).unique ha hd)
    exact Or.inl (Or.inr ⟨a,Finset.mem_erase.mpr ⟨had,hat⟩,t,ht,hz⟩)
  · have had : a ≠ d+3 := by
      intro he
      subst a
      exact hfe ((hp.transition_unique_flat_edge hat).unique ha hr)
    exact Or.inr ⟨a,Finset.mem_erase.mpr ⟨had,hat⟩,t,ht,hz⟩

end D5.S3.Geometry.Polygons.Roldan.FourPiece
