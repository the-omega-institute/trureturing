/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Network/FlatEdges
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Interface edges and their endpoint incidences. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.Network.Transitions

/-! Interface edges and their endpoint incidences. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification (mem_real closed_real)
open Set
open scoped BigOperators

theorem Vertex.point_injective : Function.Injective Vertex.point := by
  intro v w h
  have hx : (v.1 : ℝ) = w.1 := congrArg Prod.fst h
  have hy : (v.2 : ℝ) = w.2 := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)

theorem ray_nonzero (a : Fin 6) : ray a ≠ 0 := by
  fin_cases a <;> decide

theorem ray_injective : Function.Injective ray := by
  intro a b h
  fin_cases a <;> fin_cases b <;> (first | rfl | contradiction)

theorem point_add_ray_ne (v : Vertex) (a : Fin 6) :
    (v + ray a).point ≠ v.point := by
  intro h
  exact ray_nonzero a (add_left_cancel (Vertex.point_injective h |>.trans (add_zero v).symm))

private theorem coord_vertex_combo (a : Axis) (u v : ℝ) (p q : Plane) :
    a.coord (u • p + v • q) = u * a.coord p + v * a.coord q := by
  cases a <;> simp [Axis.coord, smul_eq_mul]
  ring

theorem segment_subset_line {a : Axis} {k : ℤ} {x y : Plane}
    (hx : x ∈ a.line k) (hy : y ∈ a.line k) : segment ℝ x y ⊆ a.line k := by
  rintro _ ⟨u,v,_,_,huv,rfl⟩
  change a.coord x = (k : ℝ) at hx
  change a.coord y = (k : ℝ) at hy
  change a.coord (u • x + v • y) = (k : ℝ)
  rw [coord_vertex_combo, hx, hy, ← add_mul, huv, one_mul]

theorem line_gradient_iff (a : Axis) (k : ℤ) (v w : Vertex) :
    v.point ∈ a.line k → w.point ∈ a.line k →
      match a with
      | .x => v.1 = w.1
      | .y => v.2 = w.2
      | .sum => v.1+v.2 = w.1+w.2 := by
  cases a <;> simp only [Axis.line, Axis.coord, Vertex.point, latticePoint, mem_ofPred_eq] <;>
    intro h₁ h₂ <;> exact_mod_cast h₁.trans h₂.symm

theorem lattice_line_direction {a : Axis} {k : ℤ} {v w : Vertex}
    (hv : v.point ∈ a.line k) (hw : w.point ∈ a.line k) (hne : v ≠ w) :
    ∃ (d : Fin 6) (m : ℤ), 0 < m ∧ w = v + m • ray d := by
  rcases v with ⟨x,y⟩
  rcases w with ⟨u,v⟩
  have h := line_gradient_iff a k (x,y) (u,v) hv hw
  simp only [ne_eq, Prod.mk.injEq] at hne
  cases a
  · change x = u at h
    rcases lt_or_gt_of_ne (show y ≠ v by omega) with hlt | hlt
    · refine ⟨1,v-y,by omega,?_⟩
      simp [ray, Prod.ext_iff]; omega
    · refine ⟨4,y-v,by omega,?_⟩
      simp [ray, Prod.ext_iff]; omega
  · change y = v at h
    rcases lt_or_gt_of_ne (show x ≠ u by omega) with hlt | hlt
    · refine ⟨0,u-x,by omega,?_⟩
      simp [ray, Prod.ext_iff]; omega
    · refine ⟨3,x-u,by omega,?_⟩
      simp [ray, Prod.ext_iff]; omega
  · change x+y = u+v at h
    rcases lt_or_gt_of_ne (show x ≠ u by omega) with hlt | hlt
    · refine ⟨5,u-x,by omega,?_⟩
      simp [ray, Prod.ext_iff]; omega
    · refine ⟨2,x-u,by omega,?_⟩
      simp [ray, Prod.ext_iff]; omega

theorem point_add_zsmul (v w : Vertex) (m : ℤ) :
    (v + m • w).point = v.point + (m : ℝ) • w.point := by
  apply Prod.ext <;> simp [Vertex.point, latticePoint, zsmul_eq_mul]

theorem raySegment_subset_segment (v : Vertex) (d : Fin 6) {m : ℤ} (hm : 0 < m) :
    raySegment v d ⊆ segment ℝ v.point (v + m • ray d).point := by
  apply (convex_segment (𝕜 := ℝ) _ _).segment_subset (left_mem_segment _ _ _)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  refine ⟨1-1/(m:ℝ),1/(m:ℝ),sub_nonneg.mpr (by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < m)]
    simpa using hmr), by positivity, by ring,?_⟩
  apply Prod.ext <;> simp [Vertex.point, latticePoint] <;> field_simp <;> ring

theorem ray_opposite_add (a : Fin 6) : ray (a+3) = -ray a := by
  fin_cases a <;> decide

private theorem lattice_openSegment_two_rays {a : Axis} {k : ℤ} {v w z : Vertex}
    (hv : v.point ∈ a.line k) (hw : w.point ∈ a.line k) (hvz : v ≠ z)
    (hz : z.point ∈ openSegment ℝ v.point w.point) :
    ∃ d, raySegment z d ⊆ segment ℝ v.point w.point ∧
      raySegment z (d+3) ⊆ segment ℝ v.point w.point := by
  have hzLine := segment_subset_line hv hw (openSegment_subset_segment _ _ _ hz)
  have hv' := Vertex.point_injective.ne hvz
  have hwz : w ≠ z := by
    intro e
    subst w
    exact hv' (right_mem_openSegment_iff.mp hz)
  obtain ⟨d,m,hm,hvEq⟩ := lattice_line_direction hzLine hv (Ne.symm hvz)
  obtain ⟨e,l,hl,hwEq⟩ := lattice_line_direction hzLine hw (Ne.symm hwz)
  have hleft : raySegment z d ⊆ segment ℝ v.point w.point := by
    apply (raySegment_subset_segment z d hm).trans
    rw [← hvEq]
    exact (convex_segment (𝕜 := ℝ) _ _).segment_subset
      (openSegment_subset_segment _ _ _ hz) (left_mem_segment _ _ _)
  have hright : raySegment z e ⊆ segment ℝ v.point w.point := by
    apply (raySegment_subset_segment z e hl).trans
    rw [← hwEq]
    exact (convex_segment (𝕜 := ℝ) _ _).segment_subset
      (openSegment_subset_segment _ _ _ hz) (right_mem_segment _ _ _)
  have hdir : e = d+3 := by
    obtain ⟨u,t,hu,ht,hut,hcombo⟩ := hz
    rw [hvEq,hwEq,point_add_zsmul,point_add_zsmul,smul_add,smul_add,
      add_add_add_comm,← add_smul,hut,one_smul] at hcombo
    have hcombo := add_left_cancel (hcombo.trans (add_zero z.point).symm)
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have hl0 : (0:ℝ) < l := by exact_mod_cast hl
    have hM := mul_pos hu hm0
    have hL := mul_pos ht hl0
    have hX := congrArg Prod.fst hcombo
    have hY := congrArg Prod.snd hcombo
    fin_cases d <;> fin_cases e <;> try decide
    all_goals
      norm_num [ray, Vertex.point, latticePoint, smul_eq_mul] at hX hY
      first | (linarith only [hM,hL,hX,hY]) | (simp [ne_of_gt hu, ne_of_gt ht, ne_of_gt hm, ne_of_gt hl] at hX hY)
  exact ⟨d,hleft,hdir ▸ hright⟩

private theorem opposite_sector_card :
    ∀ (S : Finset (Fin 6)) (d : Fin 6), SectorClosed S →
      occupiedRay S d → occupiedRay S (d+3) → 3 ≤ S.card := by
  decide

private theorem sector_opposite_full {S T : Finset (Fin 6)} {d : Fin 6}
    (hS : SectorClosed S) (hT : SectorClosed T) (hd : Disjoint S T)
    (h₁ : (d ∈ S ∧ d-1 ∈ T) ∨ (d ∈ T ∧ d-1 ∈ S))
    (h₂ : (d+3 ∈ S ∧ d+3-1 ∈ T) ∨ (d+3 ∈ T ∧ d+3-1 ∈ S)) :
    S ∪ T = Finset.univ := by
  have hSc := opposite_sector_card S d hS
    (by rcases h₁ with h | h; exact Or.inl h.1; exact Or.inr h.2)
    (by rcases h₂ with h | h; exact Or.inl h.1; exact Or.inr h.2)
  have hTc := opposite_sector_card T d hT
    (by rcases h₁ with h | h; exact Or.inr h.2; exact Or.inl h.1)
    (by rcases h₂ with h | h; exact Or.inr h.2; exact Or.inl h.1)
  have hle : (S ∪ T).card ≤ 6 := by simpa using Finset.card_le_univ (S ∪ T)
  apply Finset.eq_univ_of_card
  rw [Fintype.card_fin, Finset.card_union_of_disjoint hd]
  rw [Finset.card_union_of_disjoint hd] at hle
  omega

private theorem interface_ray_sectors {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {i j : Fin 4} (hij : i ≠ j) {v : Vertex} {d : Fin 6}
    (h : raySegment v d ⊆ piece p i ∩ piece p j) :
    (d ∈ sectors (p i) v ∧ d-1 ∈ sectors (p j) v) ∨
      (d ∈ sectors (p j) v ∧ d-1 ∈ sectors (p i) v) := by
  have hmid := h (show rayMidpoint v d ∈ raySegment v d from
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩)
  obtain ⟨c,hc,hcm⟩ := mem_real.mp hmid.1
  obtain ⟨e,he,hem⟩ := mem_real.mp hmid.2
  rcases (rayMidpoint_mem_iff v d c).mp hcm with rfl | rfl <;>
    rcases (rayMidpoint_mem_iff v d e).mp hem with rfl | rfl
  · exact False.elim (Finset.disjoint_left.mp (hp.disjoint hij) hc he)
  · exact Or.inl ⟨mem_sectors.mpr hc,mem_sectors.mpr he⟩
  · exact Or.inr ⟨mem_sectors.mpr he,mem_sectors.mpr hc⟩
  · exact False.elim (Finset.disjoint_left.mp (hp.disjoint hij) hc he)

theorem Partitions.open_interface_vertex {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) {i j : Fin 4} (hij : i ≠ j)
    {a : Axis} {k : ℤ} {v w z : Vertex} (hne : v ≠ w)
    (hv : v.point ∈ a.line k) (hw : w.point ∈ a.line k)
    (hseg : piece p i ∩ piece p j = segment ℝ v.point w.point)
    (hz : z.point ∈ openSegment ℝ v.point w.point) :
    z.point ∈ (hex n).strict ∧ vertexLabels p z = {i,j} := by
  have hvz : v ≠ z := by
    intro h
    subst z
    exact hne (Vertex.point_injective (left_mem_openSegment_iff.mp hz))
  obtain ⟨d,h₁,h₂⟩ := lattice_openSegment_two_rays hv hw hvz hz
  rw [← hseg] at h₁ h₂
  have hfull := sector_opposite_full (sectors_closed (hp.convex i) z)
    (sectors_closed (hp.convex j) z) (hp.sectors_disjoint z hij)
    (interface_ray_sectors hp hij h₁) (interface_ray_sectors hp hij h₂)
  refine ⟨(hex_sectors_full_iff n z).mp ?_,?_⟩
  · apply Finset.univ_subset_iff.mp
    rw [← hfull, Finset.union_subset_iff]
    exact ⟨piece_sectors_subset_hex hp z i,piece_sectors_subset_hex hp z j⟩
  · have hz' : z.point ∈ piece p i ∩ piece p j := by
      rw [hseg]
      exact openSegment_subset_segment _ _ _ hz
    ext t
    rw [mem_vertexLabels]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      obtain ⟨r,hr⟩ := (vertex_mem_realization_iff (p t) z).mp ht
      have hru : r ∈ sectors (p i) z ∪ sectors (p j) z := by simp [hfull]
      rcases Finset.mem_union.mp hru with h | h
      · exact Or.inl (hp.sector_label_unique hr h)
      · exact Or.inr (hp.sector_label_unique hr h)
    · rintro (rfl | rfl)
      · exact hz'.1
      · exact hz'.2

theorem Partitions.open_interface_only_two {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) {i j : Fin 4} (hij : i ≠ j)
    {a : Axis} {k : ℤ} {v w : Vertex} (hne : v ≠ w)
    (hv : v.point ∈ a.line k) (hw : w.point ∈ a.line k)
    (hseg : piece p i ∩ piece p j = segment ℝ v.point w.point)
    {z : Plane} (hz : z ∈ openSegment ℝ v.point w.point)
    {t : Fin 4} (ht : z ∈ piece p t) :
    t = i ∨ t = j := by
  by_cases hl : IsLatticePoint z
  · obtain ⟨x,y,rfl⟩ := hl
    have hh := (hp.open_interface_vertex hij hne hv hw hseg (z := (x,y)) hz).2
    have ht' : t ∈ vertexLabels p (x,y) := mem_vertexLabels.mpr ht
    simpa [hh] using ht'
  · by_contra! h
    have hz' : z ∈ piece p i ∩ piece p j := by
      rw [hseg]
      exact openSegment_subset_segment _ _ _ hz
    rcases triple_interface (hp.disjoint hij) (hp.disjoint (Ne.symm h.1))
        (hp.disjoint (Ne.symm h.2)) (hp.convex i) (hp.convex j) (hp.convex t) with he | he
    · change piece p i ∩ piece p j ∩ piece p t = ∅ at he
      exact (show z ∈ (∅ : Set Plane) from he ▸ ⟨hz',ht⟩)
    · obtain ⟨u,hu,he⟩ := he
      change piece p i ∩ piece p j ∩ piece p t = {u} at he
      have he' : z = u := Set.mem_singleton_iff.mp (he ▸ ⟨hz',ht⟩)
      exact hl (he'.symm ▸ hu)

theorem Partitions.strict_interface_endpoint {n : ℤ} {p : Pieces4}
    (hn : 0 < n) (hp : Partitions n p) {i j : Fin 4}
    {a : Axis} {k : ℤ} {x y : Plane}
    (hx : x ∈ (hex n).strict) (hxLine : x ∈ a.line k)
    (hseg : piece p i ∩ piece p j = segment ℝ x y)
    (hsep : (piece p i ⊆ a.lower k ∧ piece p j ⊆ a.upper k) ∨
      (piece p i ⊆ a.upper k ∧ piece p j ⊆ a.lower k)) :
    ∃ t, t ≠ i ∧ t ≠ j ∧ x ∈ piece p t := by
  let other := (Finset.univ.filter fun t : Fin 4 => t ≠ i ∧ t ≠ j).biUnion p
  have cover : realization (p i) ∪ realization (p j) ∪ realization other = (hex n).region := by
    rw [← hp.realization_cover hn]
    ext z
    simp only [piece, Set.mem_iUnion, Set.mem_union, mem_real, other, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨c,hc,hz⟩ | ⟨c,hc,hz⟩) | ⟨c,⟨t,_,hc⟩,hz⟩)
      · exact ⟨i,c,hc,hz⟩
      · exact ⟨j,c,hc,hz⟩
      · exact ⟨t,c,hc,hz⟩
    · rintro ⟨t,c,hc,hz⟩
      by_cases hti : t = i
      · subst t
        exact Or.inl (Or.inl ⟨c,hc,hz⟩)
      by_cases htj : t = j
      · subst t
        exact Or.inl (Or.inr ⟨c,hc,hz⟩)
      exact Or.inr ⟨c,⟨t,⟨hti,htj⟩,hc⟩,hz⟩
  obtain ⟨c,hc,hxc⟩ := mem_real.mp (interior_interface_endpoint cover hx hxLine hseg hsep)
  obtain ⟨t,ht,hc'⟩ := Finset.mem_biUnion.mp hc
  obtain ⟨hti,htj⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨t,hti,htj,mem_real.mpr ⟨c,hc',hxc⟩⟩

/-- An edge carries the exact intersection of its two labels and a separating
lattice line. Its endpoints are distinct lattice vertices. -/
structure FlatEdge (p : Pieces4) (labels : Fin 4 × Fin 4) where
  axis : Axis
  level : ℤ
  first : Vertex
  last : Vertex
  distinct : first ≠ last
  first_on_line : first.point ∈ axis.line level
  last_on_line : last.point ∈ axis.line level
  interface_eq : piece p labels.1 ∩ piece p labels.2 = segment ℝ first.point last.point
  separates : (piece p labels.1 ⊆ axis.lower level ∧ piece p labels.2 ⊆ axis.upper level) ∨
    (piece p labels.1 ⊆ axis.upper level ∧ piece p labels.2 ⊆ axis.lower level)

noncomputable def flatEdgePairs (p : Pieces4) : Finset (Fin 4 × Fin 4) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧
    ¬ (piece p e.1 ∩ piece p e.2).Subsingleton

@[simp] theorem mem_flatEdgePairs {p : Pieces4} {e : Fin 4 × Fin 4} :
    e ∈ flatEdgePairs p ↔ e.1 < e.2 ∧ ¬(piece p e.1 ∩ piece p e.2).Subsingleton := by
  classical
  simp [flatEdgePairs]

private theorem FlatEdge.exists_of_pair {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {e : Fin 4 × Fin 4} (he : e ∈ flatEdgePairs p) : Nonempty (FlatEdge p e) := by
  have ⟨hlt,hn⟩ := mem_flatEdgePairs.mp he
  rcases hp.flat_interfaces (ne_of_lt hlt) with h | h | h
  · exact False.elim (hn (h.symm ▸ Set.subsingleton_empty))
  · obtain ⟨z,_,hz⟩ := h
    exact False.elim (hn (hz.symm ▸ Set.subsingleton_singleton))
  · obtain ⟨a,k,x,y,hne,⟨u,v,rfl⟩,⟨s,t,rfl⟩,hx,hy,heq,hsep⟩ := h
    exact ⟨a,k,(u,v),(s,t),fun he => hne (congrArg Vertex.point he),hx,hy,heq,hsep⟩

noncomputable def Partitions.flatEdge {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {e : Fin 4 × Fin 4} (he : e ∈ flatEdgePairs p) : FlatEdge p e :=
  Classical.choice (FlatEdge.exists_of_pair hp he)

theorem FlatEdge.open_only_two {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {e : Fin 4 × Fin 4} (he : e ∈ flatEdgePairs p) (E : FlatEdge p e)
    {z : Plane} (hz : z ∈ openSegment ℝ E.first.point E.last.point)
    {t : Fin 4} (ht : z ∈ piece p t) : t = e.1 ∨ t = e.2 :=
  hp.open_interface_only_two (ne_of_lt (mem_flatEdgePairs.mp he).1)
    E.distinct E.first_on_line E.last_on_line E.interface_eq hz ht

def FlatEdge.support {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e) : Set Plane :=
  segment ℝ E.first.point E.last.point

def FlatEdge.endpoint {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e) (v : Vertex) : Prop :=
  v = E.first ∨ v = E.last

instance {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e) (v : Vertex) :
    Decidable (E.endpoint v) := by
  unfold FlatEdge.endpoint
  infer_instance

theorem FlatEdge.endpoint_mem {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e)
    {v : Vertex} (h : E.endpoint v) : v.point ∈ E.support := by
  rcases h with rfl | rfl
  · exact left_mem_segment _ _ _
  · exact right_mem_segment _ _ _

theorem FlatEdge.endpoint_at_node {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) {e : Fin 4 × Fin 4} (he : e ∈ flatEdgePairs p)
    (E : FlatEdge p e) {v : Vertex} (hv : E.endpoint v) :
    v ∈ hexVertices n ∧ (v.point ∉ (hex n).strict ∨
      3 ≤ (vertexLabels p v).card) := by
  have hm : v.point ∈ piece p e.1 ∩ piece p e.2 := E.interface_eq.symm ▸ E.endpoint_mem hv
  refine ⟨(mem_hexVertices hn).mpr (hp.piece_subset_hex hn _ hm.1),?_⟩
  by_cases h : v.point ∈ (hex n).strict
  · right
    have hthird : ∃ t, t ≠ e.1 ∧ t ≠ e.2 ∧ v.point ∈ piece p t := by
      rcases hv with rfl | rfl
      · exact hp.strict_interface_endpoint hn h E.first_on_line E.interface_eq E.separates
      · exact hp.strict_interface_endpoint hn h E.last_on_line
          (E.interface_eq.trans (segment_symm _ _ _)) E.separates
    obtain ⟨t,ht1,ht2,ht⟩ := hthird
    have hsub : ({t,e.1,e.2} : Finset (Fin 4)) ⊆ vertexLabels p v := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact mem_vertexLabels.mpr ht
      · exact mem_vertexLabels.mpr hm.1
      · exact mem_vertexLabels.mpr hm.2
    have hcard := Finset.card_le_card hsub
    have hne : e.1 ≠ e.2 := ne_of_lt (mem_flatEdgePairs.mp he).1
    simpa [ht1,ht2,hne] using hcard
  · exact Or.inl h

private theorem edge_pair_eq {e f : Fin 4 × Fin 4}
    (he : e.1 < e.2) (hf : f.1 < f.2)
    (h₁ : f.1 = e.1 ∨ f.1 = e.2) (h₂ : f.2 = e.1 ∨ f.2 = e.2) : f = e := by
  apply Prod.ext <;> omega

/-- The finite collection of positive-length pairwise interfaces covers the
entire network, including every singleton interface. -/
theorem Partitions.flat_edges_cover_network {n : ℤ} {p : Pieces4}
    (hn : 0 < n) (hp : Partitions n p) (z : Plane) :
    (∃ i j : Fin 4, i ≠ j ∧ z ∈ piece p i ∧ z ∈ piece p j) ↔
      ∃ e : {e // e ∈ flatEdgePairs p}, z ∈ (hp.flatEdge e.property).support := by
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    have by_pair (u v : Fin 4) (hlt : u < v) (hn : ¬(piece p u ∩ piece p v).Subsingleton)
        (h : z ∈ piece p u ∩ piece p v) :
        ∃ e : {e // e ∈ flatEdgePairs p}, z ∈ (hp.flatEdge e.property).support := by
      let he : (u,v) ∈ flatEdgePairs p := mem_flatEdgePairs.mpr ⟨hlt,hn⟩
      refine ⟨⟨(u,v),he⟩,?_⟩
      rw [FlatEdge.support, ← (hp.flatEdge he).interface_eq]
      exact h
    by_cases hedge : ¬(piece p i ∩ piece p j).Subsingleton
    · rcases lt_or_gt_of_ne hij with h | h
      · exact by_pair i j h hedge ⟨hi,hj⟩
      · exact by_pair j i h (by rwa [Set.inter_comm]) ⟨hj,hi⟩
    have hl : IsLatticePoint z := by
      rcases hp.flat_interfaces hij with h | h | h
      · exact False.elim (show z ∈ (∅ : Set Plane) from h ▸ ⟨hi,hj⟩)
      · obtain ⟨x,hx,he⟩ := h
        have ez : z = x := Set.mem_singleton_iff.mp (he ▸ ⟨hi,hj⟩)
        exact ez.symm ▸ hx
      · obtain ⟨a,k,x,y,hxy,_,_,_,_,he,_⟩ := h
        have hs : (piece p i ∩ piece p j).Subsingleton := not_not.mp hedge
        rw [he] at hs
        exact False.elim (hxy (hs (left_mem_segment _ _ _) (right_mem_segment _ _ _)))
    obtain ⟨x,y,rfl⟩ := hl
    let v : Vertex := (x,y)
    have hv : v ∈ hexVertices n := (mem_hexVertices hn).mpr (hp.piece_subset_hex hn _ hi)
    have hk : 2 ≤ (vertexLabels p v).card := by
      have h : ({i,j} : Finset (Fin 4)) ⊆ vertexLabels p v := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact mem_vertexLabels.mpr hi
        · exact mem_vertexLabels.mpr hj
      simpa [hij] using Finset.card_le_card h
    have hpos : 0 < (transitionRays p v).card := by
      by_cases hs : v.point ∈ (hex n).strict
      · rw [hp.interior_transition_count hs hk]
        omega
      · rw [hp.boundary_transition_count hn hv hs, BoundaryEndsAt,
          ite_eq_right (mt (hex_sectors_full_iff n v).mp hs)]
        omega
    obtain ⟨d,hd⟩ := Finset.card_pos.mp hpos
    obtain ⟨t,u,htu,hseg⟩ := (hp.transition_iff_segment_interface v d).mp hd
    have h0 := hseg (left_mem_segment ℝ v.point (v + ray d).point)
    have h1 := hseg (right_mem_segment ℝ v.point (v + ray d).point)
    have hne : ¬(piece p t ∩ piece p u).Subsingleton := by
      intro h
      exact point_add_ray_ne v d (h h1 h0)
    rcases lt_or_gt_of_ne htu with h | h
    · exact by_pair t u h hne h0
    · exact by_pair u t h (by rwa [Set.inter_comm]) ⟨h0.2,h0.1⟩
  · rintro ⟨⟨e,he⟩,hz⟩
    have h : z ∈ piece p e.1 ∩ piece p e.2 := (hp.flatEdge he).interface_eq.symm ▸ hz
    exact ⟨e.1,e.2,ne_of_lt (mem_flatEdgePairs.mp he).1,h.1,h.2⟩

/-- Two distinct edges can meet only at a common endpoint. -/
theorem Partitions.flat_edges_meet_at_endpoints {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) {e f : Fin 4 × Fin 4} (he : e ∈ flatEdgePairs p) (hf : f ∈ flatEdgePairs p)
    (hn : e ≠ f) {z : Plane}
    (hzE : z ∈ (hp.flatEdge he).support) (hzF : z ∈ (hp.flatEdge hf).support) :
    ∃ v : Vertex, v.point = z ∧ (hp.flatEdge he).endpoint v ∧ (hp.flatEdge hf).endpoint v := by
  let E := hp.flatEdge he
  let F := hp.flatEdge hf
  have hEnd {g g' : Fin 4 × Fin 4} (hg : g ∈ flatEdgePairs p) (hg' : g' ∈ flatEdgePairs p)
      (hgg' : g' ≠ g) (G : FlatEdge p g) (G' : FlatEdge p g')
      (h : z ∈ G.support) (h' : z ∈ G'.support) : z = G.first.point ∨ z = G.last.point := by
    rw [FlatEdge.support, ← insert_endpoints_openSegment] at h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have hm : z ∈ piece p g'.1 ∩ piece p g'.2 := G'.interface_eq.symm ▸ h'
      exact (hgg' (edge_pair_eq (mem_flatEdgePairs.mp hg).1 (mem_flatEdgePairs.mp hg').1
        (G.open_only_two hp hg h hm.1) (G.open_only_two hp hg h hm.2))).elim
  rcases hEnd he hf (Ne.symm hn) E F hzE hzF with hz | hz
  · refine ⟨E.first,hz.symm,Or.inl rfl,?_⟩
    rcases hEnd hf he hn F E hzF hzE with h | h
    · exact Or.inl (Vertex.point_injective (hz.symm.trans h))
    · exact Or.inr (Vertex.point_injective (hz.symm.trans h))
  · refine ⟨E.last,hz.symm,Or.inr rfl,?_⟩
    rcases hEnd hf he hn F E hzF hzE with h | h
    · exact Or.inl (Vertex.point_injective (hz.symm.trans h))
    · exact Or.inr (Vertex.point_injective (hz.symm.trans h))

private theorem ray_direction_unique {a b : Fin 6} {t : ℝ} (ht : 0 < t)
    (h : t • (ray a).point = (ray b).point) : a = b := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals norm_num [ray, Vertex.point, latticePoint, smul_eq_mul] at hx
  all_goals norm_num [ray, Vertex.point, latticePoint, smul_eq_mul] at hy
  all_goals linarith

private theorem ray_subset_from_endpoint {v w : Vertex} {a : Axis} {k : ℤ}
    (hv : v.point ∈ a.line k) (hw : w.point ∈ a.line k) (hne : v ≠ w) :
    ∃! d, raySegment v d ⊆ segment ℝ v.point w.point := by
  obtain ⟨d,m,hm,hwEq⟩ := lattice_line_direction hv hw hne
  refine ⟨d,hwEq ▸ raySegment_subset_segment v d hm,?_⟩
  intro e he
  obtain ⟨s,t,_,ht,hst,heq⟩ := he (right_mem_segment _ _ _)
  have ht' : 0 < t := by
    refine lt_of_le_of_ne ht ?_
    intro h
    have hs : s = 1 := by linarith
    rw [← h,hs,one_smul,zero_smul,add_zero] at heq
    exact point_add_ray_ne v e heq.symm
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hh : (t * (m : ℝ)) • (ray d).point = (ray e).point := by
    apply Prod.ext
    · have hh := congrArg Prod.fst heq
      rw [hwEq,point_add_zsmul] at hh
      change s*v.point.1 + t*(v.point.1 + (m:ℝ)*(ray d).point.1) =
        (v + ray e).point.1 at hh
      change (t*(m:ℝ)) * (ray d).point.1 = (ray e).point.1
      have hv' : (v + ray e).point.1 = v.point.1 + (ray e).point.1 := by
        simp [Vertex.point,latticePoint]
      rw [hv'] at hh
      nlinarith [congrArg (fun u : ℝ => u * v.point.1) hst]
    · have hh := congrArg Prod.snd heq
      rw [hwEq,point_add_zsmul] at hh
      change s*v.point.2 + t*(v.point.2 + (m:ℝ)*(ray d).point.2) =
        (v + ray e).point.2 at hh
      change (t*(m:ℝ)) * (ray d).point.2 = (ray e).point.2
      have hv' : (v + ray e).point.2 = v.point.2 + (ray e).point.2 := by
        simp [Vertex.point,latticePoint]
      rw [hv'] at hh
      nlinarith [congrArg (fun u : ℝ => u * v.point.2) hst]
  exact (ray_direction_unique (mul_pos ht' hM) hh).symm

theorem FlatEdge.endpoint_direction {p : Pieces4} {e : Fin 4 × Fin 4} (E : FlatEdge p e)
    {v : Vertex} (hv : E.endpoint v) : ∃! d, raySegment v d ⊆ E.support := by
  rcases hv with rfl | rfl
  · exact ray_subset_from_endpoint E.first_on_line E.last_on_line E.distinct
  · rw [FlatEdge.support, segment_symm]
    exact ray_subset_from_endpoint E.last_on_line E.first_on_line (Ne.symm E.distinct)

def IsNetworkNode (n : ℤ) (p : Pieces4) (v : Vertex) : Prop :=
  v ∈ hexVertices n ∧ (v.point ∉ (hex n).strict ∨ 3 ≤ (vertexLabels p v).card)

theorem FlatEdge.endpoint_of_ray_at_node {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) {e : Fin 4 × Fin 4} (he : e ∈ flatEdgePairs p)
    (E : FlatEdge p e) {v : Vertex} (hv : IsNetworkNode n p v)
    {d : Fin 6} (hd : raySegment v d ⊆ E.support) : E.endpoint v := by
  by_contra! h
  have hv₁ : E.first.point ≠ v.point := fun he => h (Or.inl (Vertex.point_injective he.symm))
  have hv₂ : E.last.point ≠ v.point := fun he => h (Or.inr (Vertex.point_injective he.symm))
  have hz : v.point ∈ openSegment ℝ E.first.point E.last.point :=
    mem_openSegment_of_ne_left_right hv₁ hv₂ (hd (left_mem_segment _ _ _))
  obtain ⟨hstrict,hl⟩ := hp.open_interface_vertex (ne_of_lt (mem_flatEdgePairs.mp he).1)
    E.distinct E.first_on_line E.last_on_line E.interface_eq hz
  rcases hv.2 with h | h
  · exact h hstrict
  · have hcard : (vertexLabels p v).card ≤ 2 := by
      rw [hl]
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega

theorem Partitions.transition_unique_flat_edge {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {v : Vertex} {d : Fin 6} (hd : d ∈ transitionRays p v) :
    ∃! e : {e // e ∈ flatEdgePairs p}, raySegment v d ⊆ (hp.flatEdge e.property).support := by
  obtain ⟨i,j,hij,hseg⟩ := (hp.transition_iff_segment_interface v d).mp hd
  have edge_of {i j : Fin 4} (hij : i < j)
      (hs : raySegment v d ⊆ piece p i ∩ piece p j) :
      ∃! e : {e // e ∈ flatEdgePairs p}, raySegment v d ⊆ (hp.flatEdge e.property).support := by
    have he : (i,j) ∈ flatEdgePairs p := mem_flatEdgePairs.mpr ⟨hij,fun h =>
      point_add_ray_ne v d (h (hs (right_mem_segment _ _ _)) (hs (left_mem_segment _ _ _)))⟩
    refine ⟨⟨(i,j),he⟩,?_,?_⟩
    · change raySegment v d ⊆ (hp.flatEdge he).support
      rw [FlatEdge.support, ← (hp.flatEdge he).interface_eq]
      exact hs
    intro ⟨f,hf⟩ hf'
    have hF : raySegment v d ⊆ piece p f.1 ∩ piece p f.2 :=
      (hp.flatEdge hf).interface_eq.symm ▸ hf'
    have hi := interface_ray_sectors hp (ne_of_lt hij) hs
    have hk := interface_ray_sectors hp (ne_of_lt (mem_flatEdgePairs.mp hf).1) hF
    apply Subtype.ext
    apply edge_pair_eq (e := (i,j)) hij (mem_flatEdgePairs.mp hf).1
    · rcases hi with h | h <;> rcases hk with g | g
      · exact Or.inl (hp.sector_label_unique g.1 h.1)
      · exact Or.inr (hp.sector_label_unique g.2 h.2)
      · exact Or.inr (hp.sector_label_unique g.1 h.1)
      · exact Or.inl (hp.sector_label_unique g.2 h.2)
    · rcases hi with h | h <;> rcases hk with g | g
      · exact Or.inr (hp.sector_label_unique g.2 h.2)
      · exact Or.inl (hp.sector_label_unique g.1 h.1)
      · exact Or.inl (hp.sector_label_unique g.2 h.2)
      · exact Or.inr (hp.sector_label_unique g.1 h.1)
  rcases lt_or_gt_of_ne hij with h | h
  · exact edge_of h hseg
  · exact edge_of h (by rwa [Set.inter_comm])

/-- At a graph node, transition rays correspond bijectively to the incident
positive-length pairwise interfaces. -/
noncomputable def Partitions.node_incidence {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) {v : Vertex} (hv : IsNetworkNode n p v) :
    {d // d ∈ transitionRays p v} ≃
      {e : {e // e ∈ flatEdgePairs p} // (hp.flatEdge e.property).endpoint v} := by
  classical
  let E (d : {d // d ∈ transitionRays p v}) :=
    (hp.transition_unique_flat_edge d.property).exists.choose
  have hE (d : {d // d ∈ transitionRays p v}) :
      raySegment v d.val ⊆ (hp.flatEdge (E d).property).support :=
    (hp.transition_unique_flat_edge d.property).exists.choose_spec
  let f (d : {d // d ∈ transitionRays p v}) :
      {e : {e // e ∈ flatEdgePairs p} // (hp.flatEdge e.property).endpoint v} :=
    ⟨E d, (hp.flatEdge (E d).property).endpoint_of_ray_at_node hp (E d).property hv (hE d)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro d₁ d₂ h
    have hEq : E d₁ = E d₂ := congrArg Subtype.val h
    have hend := (f d₁).property
    have hh₂ : raySegment v d₂.val ⊆ (hp.flatEdge (E d₁).property).support := by
      rw [hEq]
      exact hE d₂
    exact Subtype.ext ((ExistsUnique.unique ((hp.flatEdge (E d₁).property).endpoint_direction hend))
      (hE d₁) hh₂)
  · rintro ⟨e,he⟩
    obtain ⟨d,hd,_⟩ := (hp.flatEdge e.property).endpoint_direction he
    have hdd : d ∈ transitionRays p v := (hp.transition_iff_segment_interface v d).mpr
      ⟨e.val.1,e.val.2,ne_of_lt (mem_flatEdgePairs.mp e.property).1,
        (hp.flatEdge e.property).interface_eq.symm ▸ hd⟩
    refine ⟨⟨d,hdd⟩,Subtype.ext ?_⟩
    exact (hp.transition_unique_flat_edge hdd).unique (hE ⟨d,hdd⟩) hd

end D5.S3.Geometry.Polygons.Roldan.FourPiece
