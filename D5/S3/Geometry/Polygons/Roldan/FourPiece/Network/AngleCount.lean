/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Network/AngleCount
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Angle counts at boundary ends and interior junctions. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.Network.Turning

/-! Angle counts at boundary ends and interior junctions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces (latticePoint)
open Set
open scoped BigOperators

def hexVertices (n : ℤ) : Finset Vertex := latticeVertices (hex n).cells

def vertexLabels (p : Pieces4) (v : Vertex) : Finset (Fin 4) :=
  Finset.univ.filter fun i => (sectors (p i) v).Nonempty

@[simp] theorem mem_vertexLabels {p : Pieces4} {v : Vertex} {i : Fin 4} :
    i ∈ vertexLabels p v ↔ v.point ∈ piece p i := by
  simp [vertexLabels, piece, vertex_mem_realization_iff]

def BoundaryEndsAt (n : ℤ) (p : Pieces4) (v : Vertex) : ℕ :=
  if sectors (hex n).cells v = Finset.univ then 0 else (vertexLabels p v).card - 1

def BoundaryEnds (n : ℤ) (p : Pieces4) : ℕ :=
  ∑ v ∈ hexVertices n, BoundaryEndsAt n p v

def junctionVertices (n : ℤ) (p : Pieces4) (degree : ℕ) : Finset Vertex :=
  (hexVertices n).filter fun v => sectors (hex n).cells v = Finset.univ ∧
    (vertexLabels p v).card = degree

theorem hex_strict_nonempty {n : ℤ} (hn : 0 < n) : (hex n).strict.Nonempty := by
  refine ⟨(0,0),?_⟩
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  simp [hex, Bounds.strict, hr]

@[simp] theorem mem_hexVertices {n : ℤ} (hn : 0 < n) {v : Vertex} :
    v ∈ hexVertices n ↔ v.point ∈ (hex n).region := by
  rw [hexVertices, mem_latticeVertices, Bounds.realization_cells _ (hex_strict_nonempty hn)]

theorem hex_sectors_full_iff (n : ℤ) (v : Vertex) :
    sectors (hex n).cells v = Finset.univ ↔ v.point ∈ (hex n).strict := by
  rcases v with ⟨x,y⟩
  have hstrict : (Vertex.point (x,y)) ∈ (hex n).strict ↔
      -n < x ∧ x < n ∧ -n < y ∧ y < n ∧ -n < x+y ∧ x+y < n := by
    simp only [Vertex.point, latticePoint, Bounds.strict, hex, Set.mem_ofPred_eq]
    exact_mod_cast Iff.rfl
  rw [hstrict]
  constructor
  · intro h
    have h0 : (0 : Fin 6) ∈ sectors (hex n).cells (x,y) := by simp [h]
    have h3 : (3 : Fin 6) ∈ sectors (hex n).cells (x,y) := by simp [h]
    simp [sectorCell, Lattice.incidentCell, hex, Bounds.whole, Cell.bit] at h0 h3
    omega
  · intro h
    ext i
    fin_cases i <;> simp [sectorCell, Lattice.incidentCell, hex, Bounds.whole, Cell.bit] <;> omega

theorem Partitions.sectors_union {n : ℤ} {p : Pieces4} (hp : Partitions n p) (v : Vertex) :
    Finset.univ.biUnion (fun i => sectors (p i) v) = sectors (hex n).cells v := by
  ext a
  rw [mem_sectors, ← hp.cover]
  simp

theorem Partitions.sectors_disjoint {n : ℤ} {p : Pieces4} (hp : Partitions n p) (v : Vertex) :
    Pairwise fun i j => Disjoint (sectors (p i) v) (sectors (p j) v) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro a ha hb
  exact Finset.disjoint_left.mp (hp.disjoint hij) (mem_sectors.mp ha) (mem_sectors.mp hb)

theorem Partitions.sum_sector_cards {n : ℤ} {p : Pieces4} (hp : Partitions n p) (v : Vertex) :
    ∑ i, (sectors (p i) v).card = (sectors (hex n).cells v).card := by
  rw [← hp.sectors_union v]
  exact (Finset.card_biUnion (fun i _ j _ hij => hp.sectors_disjoint v hij)).symm

private theorem block_card_le_three {S : Finset (Fin 6)} (hc : SectorClosed S)
    (hne : S.Nonempty) (hf : S ≠ Finset.univ) : S.card ≤ 3 := by
  rcases (sector_pattern S hc hne).1.resolve_left hf with ⟨a, rfl | rfl | rfl⟩
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))

theorem piece_sectors_subset_hex {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    (v : Vertex) (i : Fin 4) : sectors (p i) v ⊆ sectors (hex n).cells v := by
  rw [← hp.sectors_union v]
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩

private theorem label_count_pos {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {v : Vertex} (hv : v ∈ hexVertices n) : 0 < (vertexLabels p v).card := by
  have he := (vertex_mem_realization_iff (hex n).cells v).mp (mem_latticeVertices.mp hv)
  rw [← hp.sectors_union v] at he
  obtain ⟨a,ha⟩ := he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hi⟩⟩

private theorem sum_local_turn_of_proper {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    (v : Vertex) (hproper : ∀ i, sectors (p i) v ≠ Finset.univ) :
    (∑ i, sectorTurn (sectors (p i) v)) + (sectors (hex n).cells v).card =
      3 * (vertexLabels p v).card := by
  rw [← hp.sum_sector_cards v, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin 4, if (sectors (p i) v).Nonempty then 3 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hne : (sectors (p i) v).Nonempty
      · have hle := block_card_le_three (sectors_closed (hp.convex i) v) hne (hproper i)
        rw [sectorTurn, ite_eq_left ⟨hne,hproper i⟩, ite_eq_left hne]
        omega
      · have he := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [sectorTurn, he]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [vertexLabels, mul_comm]

theorem full_piece_other_empty {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    {v : Vertex} {i : Fin 4} (hi : sectors (p i) v = Finset.univ) {j : Fin 4}
    (hij : i ≠ j) : sectors (p j) v = ∅ := by
  have h : Disjoint (sectors (p i) v) (sectors (p j) v) := hp.sectors_disjoint v hij
  rw [hi, Finset.disjoint_left] at h
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun a => h (a := a) (Finset.mem_univ a))

/-- At a lattice vertex, the turn of the pieces is the turn of the hexagon
plus three units for each boundary end and each unit of junction excess. -/
theorem Partitions.local_angle_count {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) {v : Vertex} (hv : v ∈ hexVertices n) :
    ∑ i, sectorTurn (sectors (p i) v) =
      sectorTurn (sectors (hex n).cells v) + 3 * (BoundaryEndsAt n p v +
        (if v ∈ junctionVertices n p 3 then 1 else 0) +
        (if v ∈ junctionVertices n p 4 then 2 else 0)) := by
  have hk := label_count_pos hp hv
  have hle : (vertexLabels p v).card ≤ 4 := by
    simpa using Finset.card_le_univ (vertexLabels p v)
  by_cases hh : sectors (hex n).cells v = Finset.univ
  · have hturn : sectorTurn Finset.univ = 0 := by simp [sectorTurn]
    by_cases hf : ∃ i, sectors (p i) v = Finset.univ
    · obtain ⟨i,hi⟩ := hf
      have hl : vertexLabels p v = {i} := by
        ext j
        by_cases hij : i = j
        · subst j
          simp [vertexLabels,hi]
        · simp [vertexLabels,full_piece_other_empty hp hi hij, Ne.symm hij]
      have hsum : ∑ j, sectorTurn (sectors (p j) v) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_cases hij : i = j
        · subst j
          simp [sectorTurn,hi]
        · simp [sectorTurn,full_piece_other_empty hp hi hij]
      simp [hsum, hturn, hh, BoundaryEndsAt, junctionVertices, hl]
    · push Not at hf
      have hsum := sum_local_turn_of_proper hp v hf
      have hhcard : (sectors (hex n).cells v).card = 6 := by simp [hh]
      rw [hhcard] at hsum
      have hcases : (vertexLabels p v).card = 2 ∨ (vertexLabels p v).card = 3 ∨
          (vertexLabels p v).card = 4 := by omega
      rcases hcases with h | h | h <;>
        simp only [hh, hturn, BoundaryEndsAt, junctionVertices, Finset.mem_filter,
          hv, h, true_and, ite_true, Nat.reduceEqDiff, ite_false] <;> omega
  · have hf : ∀ i, sectors (p i) v ≠ Finset.univ := by
      intro i hi
      have h := piece_sectors_subset_hex hp v i
      rw [hi] at h
      exact hh (Finset.univ_subset_iff.mp h)
    have hsum := sum_local_turn_of_proper hp v hf
    have hne := (vertex_mem_realization_iff (hex n).cells v).mp (mem_latticeVertices.mp hv)
    have hc : Convex ℝ (realization (hex n).cells) := by
      rw [Bounds.realization_cells _ (hex_strict_nonempty hn)]
      exact (hex n).convex
    have hcard := block_card_le_three (sectors_closed hc v) hne hh
    have hturn : sectorTurn (sectors (hex n).cells v) =
        3 - (sectors (hex n).cells v).card := by simp [sectorTurn,hne,hh]
    simp [hturn, hh, BoundaryEndsAt, junctionVertices]
    omega

/-- The four-piece instance of the turning identity in Lemma 3.1. -/
theorem Partitions.angle_count {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (hp : Partitions n p) :
    BoundaryEnds n p + (junctionVertices n p 3).card +
      2 * (junctionVertices n p 4).card = 6 := by
  have hpturn (i : Fin 4) : ∑ v ∈ hexVertices n, sectorTurn (sectors (p i) v) = 6 := by
    rw [← convex_cell_total_turn (hp.nonempty i) (hp.convex i)]
    symm
    apply Finset.sum_subset
    · intro v hv
      exact (mem_hexVertices hn).mpr (hp.piece_subset_hex hn i (mem_latticeVertices.mp hv))
    · intro v _ hv
      have hne : ¬ (sectors (p i) v).Nonempty := by
        intro h
        exact hv (mem_latticeVertices.mpr ((vertex_mem_realization_iff _ _).mpr h))
      simp [sectorTurn, hne]
  have hhexturn : ∑ v ∈ hexVertices n, sectorTurn (sectors (hex n).cells v) = 6 := by
    have hn' : (hex n).cells.Nonempty :=
      ⟨⟨0,0,false⟩,by simp [hex, Bounds.whole, Cell.bit]; omega⟩
    have hc : Convex ℝ (realization (hex n).cells) := by
      rw [Bounds.realization_cells _ (hex_strict_nonempty hn)]
      exact (hex n).convex
    exact convex_cell_total_turn hn' hc
  have htotal : ∑ v ∈ hexVertices n,
      ∑ i, sectorTurn (sectors (p i) v) = 24 := by
    rw [Finset.sum_comm]
    simp [hpturn]
  have hthree :
      (∑ v ∈ hexVertices n, if v ∈ junctionVertices n p 3 then 1 else 0) =
        (junctionVertices n p 3).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp [junctionVertices]
  have hfour :
      (∑ v ∈ hexVertices n, if v ∈ junctionVertices n p 4 then 2 else 0) =
        2 * (junctionVertices n p 4).card := by
    calc
      _ = ∑ v ∈ hexVertices n, (2 : ℕ) * (if v ∈ junctionVertices n p 4 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        split <;> simp_all
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
        congr 2
        ext v
        simp [junctionVertices]
  have h := Finset.sum_congr (rfl : hexVertices n = hexVertices n)
    (fun _ hv => hp.local_angle_count hn hv)
  rw [htotal, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hhexturn, hthree, hfour] at h
  change 24 = 6 + 3 * (BoundaryEnds n p + _ + _) at h
  omega

end D5.S3.Geometry.Polygons.Roldan.FourPiece
