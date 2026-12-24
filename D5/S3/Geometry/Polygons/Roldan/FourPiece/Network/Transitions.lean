/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Network/Transitions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Sector transitions and the induced lattice rays. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.Network.AngleCount

/-! Sector transitions and the induced lattice rays. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification (mem_real)
open Set
open scoped BigOperators

def blockStarts (S : Finset (Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter fun a => a ∈ S ∧ a-1 ∉ S

private theorem card_blockStarts :
    ∀ S : Finset (Fin 6), SectorClosed S → S ≠ Finset.univ →
      (blockStarts S).card = if S.Nonempty then 1 else 0 := by
  decide

def transitionRays (p : Pieces4) (v : Vertex) : Finset (Fin 6) :=
  Finset.univ.filter fun a => ∃ i j : Fin 4, i ≠ j ∧
    a ∈ sectors (p i) v ∧ a-1 ∈ sectors (p j) v

theorem Partitions.sector_label_unique {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {v : Vertex} {a : Fin 6} {i j : Fin 4} (hi : a ∈ sectors (p i) v)
    (hj : a ∈ sectors (p j) v) : i = j := by
  by_contra hn
  exact Finset.disjoint_left.mp (hp.sectors_disjoint v hn) hi hj

theorem Partitions.sector_has_label {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {v : Vertex} {a : Fin 6} (ha : a ∈ sectors (hex n).cells v) :
    ∃ i, a ∈ sectors (p i) v := by
  rw [← hp.sectors_union] at ha
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
  exact ⟨i,hi⟩

private theorem Partitions.transitionRays_eq_sdiff {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) (v : Vertex) :
    transitionRays p v =
      (Finset.univ.biUnion fun i => blockStarts (sectors (p i) v)) \
        blockStarts (sectors (hex n).cells v) := by
  ext a
  simp only [transitionRays, blockStarts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    refine ⟨⟨i,⟨hi,?_⟩⟩,?_⟩
    · intro hi'
      exact hij (hp.sector_label_unique hi' hj)
    · exact fun h => h.2 (piece_sectors_subset_hex hp v j hj)
  · rintro ⟨⟨i,hi,hin⟩,h⟩
    have hh := piece_sectors_subset_hex hp v i hi
    have hprev : a-1 ∈ sectors (hex n).cells v := by
      by_contra hn
      exact h ⟨hh,hn⟩
    obtain ⟨j,hj⟩ := hp.sector_has_label hprev
    exact ⟨i,j,fun e => hin (e ▸ hj),hi,hj⟩

private theorem Partitions.card_transitionRays_of_proper {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) (v : Vertex) (hproper : ∀ i, sectors (p i) v ≠ Finset.univ) :
    (transitionRays p v).card =
      (vertexLabels p v).card - (blockStarts (sectors (hex n).cells v)).card := by
  rw [hp.transitionRays_eq_sdiff v, Finset.card_sdiff_of_subset]
  · rw [Finset.card_biUnion]
    · congr 1
      calc
        _ = ∑ i : Fin 4, if (sectors (p i) v).Nonempty then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          exact card_blockStarts _ (sectors_closed (hp.convex i) v) (hproper i)
        _ = _ := by rw [Finset.sum_boole, Nat.cast_id, vertexLabels]
    · intro i _ j _ hij
      change Disjoint (blockStarts (sectors (p i) v)) (blockStarts (sectors (p j) v))
      rw [Finset.disjoint_left]
      intro a ha hb
      have hi := (Finset.mem_filter.mp ha).2.1
      have hj := (Finset.mem_filter.mp hb).2.1
      exact hij (hp.sector_label_unique hi hj)
  · intro a ha
    have hh := (Finset.mem_filter.mp ha).2
    obtain ⟨i,hi⟩ := hp.sector_has_label hh.1
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi,fun h => hh.2 (piece_sectors_subset_hex hp v i h)⟩⟩

/-- The number of actual label transitions at a boundary vertex is one
less than the number of pieces meeting it. -/
theorem Partitions.boundary_transition_count {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) {v : Vertex} (hv : v ∈ hexVertices n)
    (hb : v.point ∉ (hex n).strict) :
    (transitionRays p v).card = BoundaryEndsAt n p v := by
  have hb' : sectors (hex n).cells v ≠ Finset.univ := mt (hex_sectors_full_iff n v).mp hb
  have hf : ∀ i, sectors (p i) v ≠ Finset.univ := by
    intro i hi
    have h := piece_sectors_subset_hex hp v i
    rw [hi] at h
    exact hb' (Finset.univ_subset_iff.mp h)
  have hc : Convex ℝ (realization (hex n).cells) := by
    rw [Bounds.realization_cells _ (hex_strict_nonempty hn)]
    exact (hex n).convex
  have hne := (vertex_mem_realization_iff _ _).mp (mem_latticeVertices.mp hv)
  rw [hp.card_transitionRays_of_proper v hf,
    card_blockStarts _ (sectors_closed hc v) hb', BoundaryEndsAt]
  simp [hne,hb']

/-- The number of label transitions at an interior network vertex
is the number of pieces meeting it. -/
theorem Partitions.interior_transition_count {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) {v : Vertex} (hv : v.point ∈ (hex n).strict)
    (hk : 2 ≤ (vertexLabels p v).card) :
    (transitionRays p v).card = (vertexLabels p v).card := by
  have hf : ∀ i, sectors (p i) v ≠ Finset.univ := by
    intro i hi
    have hsub : vertexLabels p v ⊆ {i} := by
      intro j hj
      by_contra hn
      have h := (Finset.mem_filter.mp hj).2
      simp [full_piece_other_empty hp hi (Ne.symm (Finset.notMem_singleton.mp hn))] at h
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  rw [hp.card_transitionRays_of_proper v hf, (hex_sectors_full_iff n v).mpr hv]
  simp [blockStarts]

def raySegment (v : Vertex) (a : Fin 6) : Set Plane :=
  segment ℝ v.point (v + ray a).point

noncomputable def rayMidpoint (v : Vertex) (a : Fin 6) : Plane :=
  ((1/2 : ℝ) • v.point + (1/2 : ℝ) • (v + ray a).point)

private theorem mem_cell_at_half (c : Cell) (x y : ℤ) :
    ((x : ℝ)/2,(y : ℝ)/2) ∈ c.region ↔
      2*c.x ≤ x ∧ x ≤ 2*(c.x+1) ∧ 2*c.y ≤ y ∧ y ≤ 2*(c.y+1) ∧
      2*(c.x+c.y+c.bit) ≤ x+y ∧ x+y ≤ 2*(c.x+c.y+c.bit+1) := by
  have hcast :
      ((2*c.x : ℤ) : ℝ) ≤ x ∧ (x : ℝ) ≤ ((2*(c.x+1) : ℤ) : ℝ) ∧
      ((2*c.y : ℤ) : ℝ) ≤ y ∧ (y : ℝ) ≤ ((2*(c.y+1) : ℤ) : ℝ) ∧
      ((2*(c.x+c.y+c.bit) : ℤ) : ℝ) ≤ ((x+y : ℤ) : ℝ) ∧
      ((x+y : ℤ) : ℝ) ≤ ((2*(c.x+c.y+c.bit+1) : ℤ) : ℝ) ↔
      2*c.x ≤ x ∧ x ≤ 2*(c.x+1) ∧ 2*c.y ≤ y ∧ y ≤ 2*(c.y+1) ∧
      2*(c.x+c.y+c.bit) ≤ x+y ∧ x+y ≤ 2*(c.x+c.y+c.bit+1) := by
    exact_mod_cast Iff.rfl
  rw [← hcast]
  simp only [Cell.region, Cell.bounds, Bounds.region, Set.mem_ofPred_eq, between,
    Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨ha,hb⟩ := h₁
    obtain ⟨hc,hd⟩ := h₂
    obtain ⟨he,hf⟩ := h₃
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨ha,hb,hc,hd,he,hf⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

private theorem rayMidpoint_coords (v : Vertex) (a : Fin 6) :
    rayMidpoint v a =
      (((2*v.1+(ray a).1 : ℤ) : ℝ)/2, ((2*v.2+(ray a).2 : ℤ) : ℝ)/2) := by
  apply Prod.ext <;> simp [rayMidpoint, Vertex.point, latticePoint] <;> ring

theorem rayMidpoint_mem_iff (v : Vertex) (a : Fin 6) (c : Cell) :
    rayMidpoint v a ∈ c.region ↔ c = sectorCell v a ∨ c = sectorCell v (a-1) := by
  rw [rayMidpoint_coords, mem_cell_at_half]
  rcases v with ⟨x,y⟩
  rcases c with ⟨u,w,b⟩
  fin_cases a <;> cases b <;>
    simp [ray, sectorCell, Lattice.incidentCell, Cell.bit, Cell.mk.injEq, Fin.reduceSub] <;> omega

/-- A transition occurs precisely when the midpoint of that elementary ray
is in the actual interface of two distinct pieces. -/
theorem Partitions.transition_iff_midpoint_interface {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) (v : Vertex) (a : Fin 6) :
    a ∈ transitionRays p v ↔ ∃ i j : Fin 4, i ≠ j ∧
      rayMidpoint v a ∈ piece p i ∧ rayMidpoint v a ∈ piece p j := by
  simp only [transitionRays, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    exact ⟨i,j,hij,
      mem_real.mpr ⟨_,mem_sectors.mp hi,(rayMidpoint_mem_iff _ _ _).mpr (Or.inl rfl)⟩,
      mem_real.mpr ⟨_,mem_sectors.mp hj,(rayMidpoint_mem_iff _ _ _).mpr (Or.inr rfl)⟩⟩
  · rintro ⟨i,j,hij,hi,hj⟩
    obtain ⟨c,hc,hc'⟩ := mem_real.mp hi
    obtain ⟨d,hd,hd'⟩ := mem_real.mp hj
    rcases (rayMidpoint_mem_iff v a c).mp hc' with rfl | rfl <;>
      rcases (rayMidpoint_mem_iff v a d).mp hd' with rfl | rfl
    · exact False.elim (Finset.disjoint_left.mp (hp.disjoint hij) hc hd)
    · exact ⟨i,j,hij,mem_sectors.mpr hc,mem_sectors.mpr hd⟩
    · exact ⟨j,i,Ne.symm hij,mem_sectors.mpr hd,mem_sectors.mpr hc⟩
    · exact False.elim (Finset.disjoint_left.mp (hp.disjoint hij) hc hd)

theorem Partitions.transition_iff_segment_interface {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) (v : Vertex) (a : Fin 6) :
    a ∈ transitionRays p v ↔ ∃ i j : Fin 4, i ≠ j ∧ raySegment v a ⊆ piece p i ∩ piece p j := by
  constructor
  · simp only [transitionRays, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i,j,hij,hi,hj⟩
    refine ⟨i,j,hij,(hp.convex i |>.inter (hp.convex j)).segment_subset ?_ ?_⟩
    · exact ⟨mem_vertexLabels.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,hi⟩),
        mem_vertexLabels.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a-1,hj⟩)⟩
    · exact ⟨occupiedRay_mem (Or.inl hi),occupiedRay_mem (Or.inr hj)⟩
  · rintro ⟨i,j,hij,hseg⟩
    have hmid : rayMidpoint v a ∈ raySegment v a :=
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
    exact (hp.transition_iff_midpoint_interface v a).mpr
      ⟨i,j,hij,(hseg hmid).1,(hseg hmid).2⟩

end D5.S3.Geometry.Polygons.Roldan.FourPiece
