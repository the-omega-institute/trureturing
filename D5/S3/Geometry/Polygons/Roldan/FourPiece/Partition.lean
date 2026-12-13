/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Partition
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Indexed lattice partitions, area additivity, and the even and unit cases. -/

import D5.S3.Geometry.Polygons.Roldan.ChordSymmetry
import D5.S3.Geometry.Polygons.Roldan.FourPiece.Arithmetic

/-! Indexed lattice partitions, area additivity, and the even and unit cases. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord

/-- A family of whole-cell pieces indexed by its labels. -/
abbrev IndexedPieces (ι : Type*) := ι → Finset Cell

/-- The four labelled pieces in Roldán's question. -/
abbrev Pieces4 := IndexedPieces (Fin 4)

variable {ι : Type*}

def piece (p : IndexedPieces ι) (i : ι) : Set Plane := realization (p i)

/-- Nonempty convex unions of disjoint elementary triangles covering the hexagon.
Shared edges and vertices are allowed. -/
structure Partitions [Fintype ι] (n : ℤ) (p : IndexedPieces ι) : Prop where
  cover : Finset.univ.biUnion p = (hex n).cells
  disjoint : Pairwise (fun i j => Disjoint (p i) (p j))
  nonempty : ∀ i, (p i).Nonempty
  convex : ∀ i, Convex ℝ (piece p i)

def Noncongruent (p : IndexedPieces ι) : Prop :=
  Pairwise (fun i j => ¬ Congruent (piece p i) (piece p j))

def area (p : IndexedPieces ι) (i : ι) : ℤ := (p i).card

section

variable [Fintype ι]

noncomputable def areas (p : IndexedPieces ι) : Finset ℤ := Finset.univ.image (area p)

theorem area_mem (p : IndexedPieces ι) (i : ι) : area p i ∈ areas p :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

variable [Nonempty ι]

theorem areas_nonempty (p : IndexedPieces ι) : (areas p).Nonempty :=
  Finset.univ_nonempty.image _

noncomputable def leastArea (p : IndexedPieces ι) : ℤ := (areas p).min' (areas_nonempty p)

noncomputable def greatestArea (p : IndexedPieces ι) : ℤ := (areas p).max' (areas_nonempty p)

noncomputable def defect (p : IndexedPieces ι) : ℤ := greatestArea p - leastArea p

theorem least_le_area (p : IndexedPieces ι) (i : ι) : leastArea p ≤ area p i :=
  Finset.min'_le _ _ (area_mem p i)

theorem area_le_greatest (p : IndexedPieces ι) (i : ι) : area p i ≤ greatestArea p :=
  Finset.le_max' _ _ (area_mem p i)

theorem area_le_area_add_defect (p : IndexedPieces ι) (i j : ι) :
    area p i ≤ area p j + defect p := by
  have h₁ := area_le_greatest p i
  have h₂ := least_le_area p j
  unfold defect
  omega

theorem leastArea_attained (p : IndexedPieces ι) : ∃ i, area p i = leastArea p := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem (areas p) (areas_nonempty p))
  exact ⟨i, hi⟩

theorem greatestArea_attained (p : IndexedPieces ι) : ∃ i, area p i = greatestArea p := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem (areas p) (areas_nonempty p))
  exact ⟨i, hi⟩

end

section

variable [Fintype ι]

theorem Partitions.area_pos {n : ℤ} {p : IndexedPieces ι} (hp : Partitions n p) (i : ι) :
    0 < area p i := by
  unfold area
  exact_mod_cast Finset.card_pos.mpr (hp.nonempty i)

theorem Partitions.area_sum {n : ℤ} {p : IndexedPieces ι} (hn : 0 ≤ n) (hp : Partitions n p) :
    ∑ i, area p i = 6*n^2 := by
  rw [← hex_area hn]
  change (∑ i, ((p i).card : ℤ)) = (((hex n).cells).card : ℤ)
  exact_mod_cast (Finset.card_biUnion (s := Finset.univ)
    (fun i _ j _ hij => hp.disjoint hij)).symm.trans (congrArg Finset.card hp.cover)

/-- Sum the three pairwise area differences from the given piece. -/
theorem Partitions.area_mean_bound {n : ℤ} {p : Pieces4}
    (hp : Partitions n p) (i : Fin 4) :
    |4 * area p i - 6 * n^2| ≤ 3 * defect p := by
  have hn : 0 < n := by
    obtain ⟨c,hc⟩ := hp.nonempty i
    have hmem : c ∈ (hex n).cells :=
      hp.cover ▸ Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hc⟩
    have hw := ((hex n).mem_cells c).mp hmem
    have hlo : -n ≤ c.x := hw.1
    have hhi : c.x + 1 ≤ n := hw.2.1
    omega
  let others : Finset (Fin 4) := Finset.univ.erase i
  have hcard : others.card = 3 := by
    simp [others, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hsplit : (∑ j ∈ others, area p j) + area p i = 6*n^2 :=
    (Finset.sum_erase_add Finset.univ (area p) (Finset.mem_univ i)).trans (hp.area_sum hn.le)
  have hupper : (∑ j ∈ others, (area p i - area p j)) ≤ ∑ _ ∈ others, defect p := by
    apply Finset.sum_le_sum
    intro j _
    have h := area_le_area_add_defect p i j
    omega
  have hlower : (∑ _ ∈ others, -defect p) ≤ ∑ j ∈ others, (area p i - area p j) := by
    apply Finset.sum_le_sum
    intro j _
    have h := area_le_area_add_defect p j i
    omega
  simp only [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
    Nat.cast_ofNat] at hupper hlower
  rw [abs_le]
  omega

theorem Partitions.small_defect_area_bounds {n : ℤ} {p : Pieces4} (hn : 2 ≤ n)
    (hp : Partitions n p) (hd : defect p < n) (i : Fin 4) :
    n^2 < area p i ∧ area p i < 3 * n^2 := by
  have h := abs_le.mp (hp.area_mean_bound i)
  have hn₂ : 2 * n ≤ n^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n - 2 by omega)]
  omega

theorem Partitions.realization_cover {n : ℤ} {p : IndexedPieces ι} (hn : 0 < n)
    (hp : Partitions n p) : (⋃ i, piece p i) = (hex n).region := by
  have hstrict : (hex n).strict.Nonempty := by
    refine ⟨(0,0), ?_⟩
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    simp [hex, Bounds.strict, hnr]
  rw [← Bounds.realization_cells _ hstrict, ← hp.cover]
  ext z
  simp only [piece, realization, Set.mem_iUnion, Finset.mem_biUnion,
    Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨i, c, hc, hz⟩
    exact ⟨c, ⟨i, hc⟩, hz⟩
  · rintro ⟨c, ⟨i, hc⟩, hz⟩
    exact ⟨i, c, hc, hz⟩

theorem Partitions.flat_interfaces {n : ℤ} {p : IndexedPieces ι} (hp : Partitions n p)
    {i j : ι} (hij : i ≠ j) :
    let S := piece p i ∩ piece p j
    S = ∅ ∨ (∃ z : Plane, IsLatticePoint z ∧ S = {z}) ∨
      ∃ (a : Axis) (k : ℤ) (x y : Plane),
        x ≠ y ∧ IsLatticePoint x ∧ IsLatticePoint y ∧
        x ∈ a.line k ∧ y ∈ a.line k ∧ S = segment ℝ x y ∧
        ((piece p i ⊆ a.lower k ∧ piece p j ⊆ a.upper k) ∨
         (piece p i ⊆ a.upper k ∧ piece p j ⊆ a.lower k)) :=
  flat_interface (hp.disjoint hij) (hp.convex i) (hp.convex j)

end

private theorem sum_between {p : Pieces4} (hd : defect p = 1) :
    4*leastArea p < ∑ i, area p i ∧ ∑ i, area p i < 4*(leastArea p+1) := by
  obtain ⟨i, hi⟩ := leastArea_attained p
  obtain ⟨j, hj⟩ := greatestArea_attained p
  have htop : greatestArea p = leastArea p + 1 := by
    unfold defect at hd
    omega
  have h₁ : ∑ _ : Fin 4, leastArea p < ∑ k, area p k :=
    Finset.sum_lt_sum (fun k _ => least_le_area p k)
      ⟨j, Finset.mem_univ _, by omega⟩
  have h₂ : ∑ k, area p k < ∑ _ : Fin 4, greatestArea p :=
    Finset.sum_lt_sum (fun k _ => area_le_greatest p k)
      ⟨i, Finset.mem_univ _, by omega⟩
  constructor
  · simpa using h₁
  · simpa [htop] using h₂

theorem no_defect_one_even {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (he : Even n) (hp : Partitions n p) : defect p ≠ 1 := by
  intro hd
  obtain ⟨hlo,hhi⟩ := sum_between hd
  rw [hp.area_sum hn.le] at hlo hhi
  obtain ⟨k, rfl⟩ := he
  have heq : 6*(k+k)^2 = 4*(6*k^2) := by ring
  rw [heq] at hlo hhi
  omega

theorem odd_defect_one_exact_areas {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (ho : Odd n) (hp : Partitions n p) (hd : defect p = 1) (i : Fin 4) :
    2*area p i = 3*n^2-1 ∨ 2*area p i = 3*n^2+1 := by
  obtain ⟨hlo,hhi⟩ := sum_between hd
  rw [hp.area_sum hn.le] at hlo hhi
  have ha := least_le_area p i
  have hb := area_le_greatest p i
  unfold defect at hd
  obtain ⟨k, rfl⟩ := ho
  have heq : 3*(2*k+1)^2 = 2*(6*k^2+6*k+1)+1 := by ring
  have hsum : 6*(2*k+1)^2 = 4*(6*k^2+6*k+1)+2 := by ring
  rw [heq]
  rw [hsum] at hlo hhi
  omega

/-- The exact odd-side obstruction for a piece with the area of a chord cap. -/
theorem odd_defect_one_no_cap_area {n : ℤ} {p : Pieces4} (hn : 0 < n)
    (ho : Odd n) (hp : Partitions n p) (hd : defect p = 1) (i : Fin 4) (x : ℤ) :
    area p i ≠ x^2 - n^2 := by
  intro hcap
  rcases odd_defect_one_exact_areas hn ho hp hd i with h | h
  · exact (chord_not_unit n x).2 (by rw [hcap] at h; linarith)
  · exact (chord_not_unit n x).1 (by rw [hcap] at h; linarith)

private def translate (v : Plane) : Plane ≃ Plane where
  toFun p := p + v
  invFun p := p - v
  left_inv p := add_sub_cancel_right p v
  right_inv p := sub_add_cancel p v

private theorem lower_cell_congruent (x y : ℤ) :
    Congruent (Cell.region ⟨0,0,false⟩) (Cell.region ⟨x,y,false⟩) := by
  let f := translate ((x : ℝ), (y : ℝ))
  refine ⟨f, image_eq_of_mem f ?_, ?_⟩
  · intro p
    simp only [f, translate, Equiv.coe_fn_mk, Prod.fst_add, Prod.snd_add,
      Cell.region, Cell.bounds, Cell.bit, Bounds.region, Set.mem_ofPred_eq, between]
    push_cast
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
  · intro p q
    change normSq (p + ((x : ℝ),(y : ℝ)) - (q + ((x : ℝ),(y : ℝ)))) = normSq (p-q)
    congr 1
    abel

private theorem upper_cell_congruent (x y : ℤ) :
    Congruent (Cell.region ⟨0,0,false⟩) (Cell.region ⟨x,y,true⟩) := by
  let f := (Symmetry.negate.plane).trans (translate (((x : ℝ)+1), ((y : ℝ)+1)))
  refine ⟨f, image_eq_of_mem f ?_, ?_⟩
  · intro p
    change (-p.1 + ((x : ℝ)+1), -p.2 + ((y : ℝ)+1)) ∈ (Cell.mk x y true).region ↔
      p ∈ (Cell.mk 0 0 false).region
    simp only [Cell.region, Cell.bounds,
      Cell.bit, Bounds.region, Set.mem_ofPred_eq, between]
    push_cast
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
  · intro p q
    simp [f, translate, Symmetry.plane, normSq]
    ring

theorem cells_congruent (c d : Cell) : Congruent c.region d.region := by
  have h : ∀ t : Cell, Congruent (Cell.region ⟨0,0,false⟩) t.region := by
    rintro ⟨x,y,u⟩
    cases u
    · exact lower_cell_congruent x y
    · exact upper_cell_congruent x y
  exact congruent_trans (congruent_symm (h c)) (h d)

theorem singletons_congruent {p : Pieces4} {i j : Fin 4}
    (hi : area p i = 1) (hj : area p j = 1) : Congruent (piece p i) (piece p j) := by
  unfold area at hi hj
  have hi' : (p i).card = 1 := by exact_mod_cast hi
  have hj' : (p j).card = 1 := by exact_mod_cast hj
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hi'
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hj'
  simpa only [piece, hc, hd, realization, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    using cells_congruent c d

theorem no_pairwise_noncongruent_unit {p : Pieces4} (hp : Partitions 1 p)
    (hnc : Noncongruent p) : False := by
  have hs := hp.area_sum (by decide)
  rw [Fin.sum_univ_four] at hs
  norm_num at hs
  have h₀ := hp.area_pos 0
  have h₁ := hp.area_pos 1
  have h₂ := hp.area_pos 2
  have h₃ := hp.area_pos 3
  have h (i j : Fin 4) (hij : i ≠ j) : area p i ≠ 1 ∨ area p j ≠ 1 := by
    by_contra! hh
    exact hnc hij (singletons_congruent hh.1 hh.2)
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  omega

end D5.S3.Geometry.Polygons.Roldan.FourPiece
