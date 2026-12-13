/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/JunctionRegions
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Defect-one exclusions for normalized junction regions. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.ChordCase
import D5.S3.Geometry.Polygons.Roldan.YBound

/-! Defect-one exclusions for normalized junction regions. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.TwoChord (Symmetry image_eq_of_mem congruent_trans congruent_symm)
open _root_.D5.S3.Geometry.Polygons.Roldan.YBound
open Set

private def cycle (p : Pieces4) : Pieces4 := mapped .mirror (mapped .swap p)

private theorem cycle_area (p : Pieces4) (i : Fin 4) : area (cycle p) i = area p i :=
  (mapped_area .mirror _ i).trans (mapped_area .swap _ i)

private theorem cycle_piece (p : Pieces4) (i : Fin 4) :
    piece (cycle p) i = (Symmetry.swap.plane.trans Symmetry.mirror.plane) '' piece p i := by
  rw [cycle, mapped_piece, mapped_piece, Set.image_image]
  rfl

private theorem cycle_mem (n : ℤ) (z : Plane) :
    (Symmetry.swap.plane.trans Symmetry.mirror.plane) z ∈ (hex n).region ↔
      z ∈ (hex n).region := by
  rw [Equiv.trans_apply, Symmetry.mirror.mem_hex, Symmetry.swap.mem_hex]

theorem piece_congruent_mapped (g : Symmetry) (p : Pieces4) (i : Fin 4) :
    Congruent (piece p i) (piece (mapped g p) i) := by
  rw [mapped_piece]
  exact g.congruent_image _

private theorem noncongruent_mapped {p : Pieces4} (h : Noncongruent p) (g : Symmetry) :
    Noncongruent (mapped g p) := by
  intro i j hne hc
  exact h hne (congruent_trans (piece_congruent_mapped g p i)
    (congruent_trans hc (congruent_symm (piece_congruent_mapped g p j))))

private theorem wedge_piece_area {p : Pieces4} {i : Fin 4} {n a b : ℤ}
    (h : piece p i = (thirdWedge n a b).region) (ha : InteriorApex n a b) :
    area p i = wedgeArea n a b := by
  rw [area_of_region h]
  rcases ha with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact thirdWedge_area h₁.le h₂.le h₃.le h₄.le h₆.le h₅.le

def z3 (z : Plane) : ℝ := -z.1-z.2

private theorem first_piece_area {p : Pieces4} {i : Fin 4} {n a b : ℤ}
    (h : piece p i = (firstWedge n b (a+b)).region) (ha : InteriorApex n a b) :
    area p i = wedgeArea n b (-a-b) := by
  have hr : piece (cycle (cycle p)) i = (thirdWedge n b (-a-b)).region := by
    rw [cycle_piece, cycle_piece, h, Set.image_image]
    let r := Symmetry.swap.plane.trans Symmetry.mirror.plane
    change (r.trans r) '' _ = _
    apply image_eq_of_mem
    intro z
    have ht : (r.trans r) z = (z.2, -z.1-z.2) := by
      apply Prod.ext <;> simp [r, Symmetry.plane, Equiv.prodComm] <;> ring
    rw [ht]
    rcases ha with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    have hnr : (0 : ℝ) ≤ n := by exact_mod_cast (show 0 ≤ n by omega)
    have hb : -(n : ℝ) ≤ b := by exact_mod_cast h₃.le
    have hs : (a:ℝ)+b ≤ n := by exact_mod_cast h₆.le
    simp only [firstWedge, thirdWedge, hex, Bounds.region, between, Set.mem_ofPred_eq]
    push_cast
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
        by linarith,by linarith⟩
  rw [← cycle_area p i, ← cycle_area (cycle p) i]
  rcases ha with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact wedge_piece_area hr ⟨h₃,h₄,by omega,by omega,by omega,by omega⟩

private theorem second_piece_area {p : Pieces4} {i : Fin 4} {n a b : ℤ}
    (h : piece p i = (secondWedge n a (a+b)).region) (ha : InteriorApex n a b) :
    area p i = wedgeArea n (-a-b) a := by
  have hr : piece (cycle p) i = (thirdWedge n (-a-b) a).region := by
    rw [cycle_piece,h]
    apply image_eq_of_mem
    intro z
    change (-z.2-z.1,z.1) ∈ (thirdWedge n (-a-b) a).region ↔
      z ∈ (secondWedge n a (a+b)).region
    rcases ha with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    have hb : (a : ℝ) ≤ n := by exact_mod_cast h₂.le
    have hs : -(n : ℝ) ≤ (a:ℝ)+b := by exact_mod_cast h₅.le
    simp only [secondWedge, thirdWedge, hex, Bounds.region, between, Set.mem_ofPred_eq]
    push_cast
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
        by linarith,by linarith⟩
  rw [← cycle_area p i]
  rcases ha with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact wedge_piece_area hr ⟨by omega,by omega,h₁,h₂,by omega,by omega⟩

/-- Normalized outer regions in the two-Y case. -/
def TwoYRegions (n : ℤ) (p : Pieces4) : Prop :=
  ∃ (i j : Fin 4) (a b k : ℤ), i ≠ j ∧ 1 ≤ k ∧
    InteriorApex n a b ∧ InteriorApex n (a+k) b ∧
    piece p i = (secondWedge n a (a+b)).region ∧
    piece (mapped .negate p) j = (secondWedge n (-a-k) (-a-k-b)).region

theorem no_close_two_y_regions {n : ℤ} {p : Pieces4}
    (hnc : Noncongruent p) (h : TwoYRegions n p)
    (hd : defect p = 1 ∨ (defect p < n ∧ ∀ i, n^2 < area p i)) : False := by
  obtain ⟨i,j,a,b,k,hij,_,h₁,h₂,hi,hj⟩ := h
  have hn : 1 ≤ n := by
    rcases h₁ with ⟨hlo,hhi,_,_,_,_⟩
    omega
  have h₂' : InteriorApex n (-a-k) (-b) := by
    rcases h₂ with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  have ai := second_piece_area hi h₁
  have aj := second_piece_area (b := -b) hj h₂'
  rw [mapped_area] at aj
  have ei : area p i = profile n (n+a) (n+a+b) := by
    rw [ai, profile_swap]
    unfold wedgeArea profile
    ring_nf
  have ej : area p j = profile n (n-a-k) (n-a-b-k) := by
    rw [aj, profile_swap]
    unfold wedgeArea profile
    ring_nf
  have hle := area_le_area_add_defect p i j
  have hge := area_le_area_add_defect p j i
  rw [ei, ej] at hle hge
  have hu : 1 ≤ n+a := by rcases h₁ with ⟨h₁,_,_,_,_,_⟩; omega
  have hv : 1 ≤ n+a+b := by rcases h₁ with ⟨_,_,_,_,h₁,_⟩; omega
  have hu' : 1 ≤ n-a-k := by rcases h₂ with ⟨_,h₂,_,_,_,_⟩; omega
  have hv' : 1 ≤ n-a-b-k := by rcases h₂ with ⟨_,_,_,_,_,h₂⟩; omega
  have hcross : (n+a)+(n-a-k) = (n+a+b)+(n-a-b-k) := by ring
  have ⟨ea, eb⟩ : n+a = n-a-b-k ∧ n+a+b = n-a-k := by
    rcases hd with hd | ⟨hd, harea⟩
    · exact two_y_close_forces_alignment hn hu hv hu' hv' hcross (by omega) (by omega)
    · exact two_y_small_defect_alignment hn hu hv hu' hv' hcross
        (ei ▸ harea i) (ej ▸ harea j) (by omega) (by omega)
  have hc : Congruent (piece p i) (piece (mapped .negate p) j) := by
    rw [hi,hj]
    let g := Symmetry.mirror.plane.trans Symmetry.negate.plane
    have he : g '' (secondWedge n a (a+b)).region =
        (secondWedge n (-a-k) (-a-k-b)).region := by
      apply image_eq_of_mem
      intro z
      have ht : g z = (z.1+z.2,-z.2) := by
        apply Prod.ext
        · simp [g, Symmetry.plane]
          ring
        · simp [g, Symmetry.plane]
      rw [ht]
      have ha : (a : ℝ) = -(a:ℝ)-b-k := by exact_mod_cast (show a = -a-b-k by omega)
      simp only [secondWedge, hex, Bounds.region, between, Set.mem_ofPred_eq]
      push_cast
      constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
          by linarith,by linarith⟩
    refine ⟨g,he,fun x y => ?_⟩
    simp [g, Symmetry.plane, normSq]
    ring
  exact hnc hij (congruent_trans hc (congruent_symm (piece_congruent_mapped .negate p j)))

theorem no_defect_one_two_y_regions {n : ℤ} {p : Pieces4} (_hn : 1 ≤ n)
    (hnc : Noncongruent p) (h : TwoYRegions n p) : defect p ≠ 1 :=
  fun hd => no_close_two_y_regions hnc h (Or.inl hd)

def wheelSector (n a b : ℤ) : Set Plane :=
  (hex n).region ∩ {z | z.1 ≤ a * (-1 : ℝ) ∧ -(b : ℝ) ≤ z.2}

private theorem wheel_area {p : Pieces4} {i : Fin 4} {n a b : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b < n)
    (h : piece p i = wheelSector n a b) : area p i = outer n a b := by
  have hr : piece (mapped .swap p) i = (thirdWedge n (-b) (-a)).region := by
    rw [mapped_piece,h]
    apply image_eq_of_mem
    intro z
    change (z.2,z.1) ∈ (thirdWedge n (-b) (-a)).region ↔ z ∈ wheelSector n a b
    have ha' : (a : ℝ) ≤ n := by exact_mod_cast (show a ≤ n by omega)
    have ha₀ : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ n := by exact_mod_cast (show b ≤ n by omega)
    simp only [wheelSector, thirdWedge, hex, Bounds.region, between,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Int.cast_neg, mul_neg, mul_one]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩
      exact ⟨⟨⟨h₃,by linarith⟩,⟨by linarith,h₂⟩,by linarith,by linarith⟩,h₄,h₁⟩
    · rintro ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩,hi,hj⟩
      exact ⟨⟨hj,h₄⟩,⟨h₁,hi⟩,by linarith,by linarith⟩
  rw [← mapped_area .swap p i, wedge_piece_area hr
    ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩]
  simp only [wedgeArea, outer, neg_neg, max_eq_left hb, max_eq_right (show -a ≤ 0 by omega)]
  ring

def wheelSecond (n b c : ℤ) : Set Plane :=
  (hex n).region ∩ {z | z.2 ≤ -(b : ℝ) ∧ -(c : ℝ) ≤ z3 z}

def wheelThird (n c a : ℤ) : Set Plane :=
  (hex n).region ∩ {z | z3 z ≤ -(c : ℝ) ∧ -(a : ℝ) ≤ z.1}

theorem pinwheel_exterior {n a b c : ℤ} (hs : 0 < a+b+c) (z : Plane)
    (hz : z ∈ (hex n).region)
    (he : ¬ (-(a : ℝ) ≤ z.1 ∧ -(b : ℝ) ≤ z.2 ∧ -(c : ℝ) ≤ z3 z)) :
    z ∈ wheelSector n a b ∨ z ∈ wheelSecond n b c ∨ z ∈ wheelThird n c a := by
  have hs' : (0 : ℝ) < (a : ℝ)+b+c := by exact_mod_cast hs
  have he' : ¬ (0 ≤ z.1+a ∧ 0 ≤ z.2+b ∧ 0 ≤ z3 z+c) := by
    rintro ⟨h₁,h₂,h₃⟩
    exact he ⟨by linarith,by linarith,by linarith⟩
  rcases pinwheel_sign_transition he' (by unfold z3; linarith) with h | h | h
  · left
    refine ⟨hz,?_⟩
    change z.1 ≤ (a : ℝ)*(-1) ∧ -(b : ℝ) ≤ z.2
    constructor <;> linarith [h.1,h.2]
  · right; left
    refine ⟨hz,?_⟩
    change z.2 ≤ -(b : ℝ) ∧ -(c : ℝ) ≤ z3 z
    constructor <;> linarith [h.1,h.2]
  · right; right
    refine ⟨hz,?_⟩
    change z3 z ≤ -(c : ℝ) ∧ -(a : ℝ) ≤ z.1
    constructor <;> linarith [h.1,h.2]

private theorem wheel_cycle_first (n a b : ℤ) :
    (Symmetry.swap.plane.trans Symmetry.mirror.plane) '' wheelSector n a b =
      wheelSecond n a b := by
  apply image_eq_of_mem
  intro z
  simp only [wheelSector, wheelSecond, Set.mem_inter_iff, Set.mem_ofPred_eq, cycle_mem]
  change (_ ∧ z.1 ≤ -(a : ℝ) ∧ -(b : ℝ) ≤ -(-z.2-z.1)-z.1) ↔
    (_ ∧ z.1 ≤ (a : ℝ)*(-1) ∧ -(b : ℝ) ≤ z.2)
  simp only [mul_neg, mul_one]
  rw [show -(-z.2-z.1)-z.1 = z.2 by ring]

private theorem wheel_cycle_second (n a b : ℤ) :
    (Symmetry.swap.plane.trans Symmetry.mirror.plane) '' wheelSecond n a b =
      wheelThird n a b := by
  apply image_eq_of_mem
  intro z
  simp only [wheelSecond, wheelThird, Set.mem_inter_iff, Set.mem_ofPred_eq, cycle_mem]
  change (_ ∧ -(-z.2-z.1)-z.1 ≤ -(a : ℝ) ∧ -(b : ℝ) ≤ -z.2-z.1) ↔
    (_ ∧ z.2 ≤ -(a : ℝ) ∧ -(b : ℝ) ≤ z3 z)
  rw [show -(-z.2-z.1)-z.1 = z.2 by ring, show -z.2-z.1 = z3 z by unfold z3; ring]

private theorem wheel_cycle_third (n a b : ℤ) :
    (Symmetry.swap.plane.trans Symmetry.mirror.plane) '' wheelThird n a b =
      wheelSector n a b := by
  apply image_eq_of_mem
  intro z
  simp only [wheelThird, wheelSector, Set.mem_inter_iff, Set.mem_ofPred_eq, cycle_mem]
  change (_ ∧ -z.2-z.1 ≤ (a : ℝ)*(-1) ∧ -(b : ℝ) ≤ z.1) ↔
    (_ ∧ z3 z ≤ -(a : ℝ) ∧ -(b : ℝ) ≤ z.1)
  simp only [mul_neg, mul_one]
  rw [show -z.2-z.1 = z3 z by unfold z3; ring]

/-- The outer regions of a pinwheel, in one of the two cyclic orientations. -/
def PinwheelRegions (n : ℤ) (p : Pieces4) : Prop :=
  ∃ (i j k : Fin 4) (a b c : ℤ), i ≠ j ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b < n ∧ b+c < n ∧ c+a < n ∧
    piece p i = wheelSector n a b ∧ piece p j = wheelSecond n b c ∧
    piece p k = wheelThird n c a

theorem no_close_pinwheel_regions {n : ℤ} {p : Pieces4}
    (hnc : Noncongruent p) (h : PinwheelRegions n p) (hd : defect p < 2*n) : False := by
  obtain ⟨i,j,k,a,b,c,hij,ha,hb,hc,hab,hbc,hca,hi,hj,hk⟩ := h
  have ai := wheel_area ha hb hab hi
  have aj : area p j = outer n b c := by
    have hm : piece (cycle (cycle p)) j = wheelSector n b c := by
      rw [cycle_piece,cycle_piece,hj,wheel_cycle_second,wheel_cycle_third]
    rw [← cycle_area p j, ← cycle_area (cycle p) j]
    exact wheel_area hb hc hbc hm
  have ak : area p k = outer n c a := by
    have hm : piece (cycle p) k = wheelSector n c a := by
      rw [cycle_piece,hk,wheel_cycle_third]
    rw [← cycle_area p k]
    exact wheel_area hc ha hca hm
  have near (i j : Fin 4) : area p i < area p j + 2*n := by
    have h := area_le_area_add_defect p i j
    omega
  obtain ⟨rfl,rfl⟩ := pinwheel_alignment_of_close_areas ha hb hc hab.le hbc.le hca.le
    (ai ▸ aj ▸ near i j) (ai ▸ ak ▸ near i k) (aj ▸ ak ▸ near j k)
    (aj ▸ ai ▸ near j i) (ak ▸ ai ▸ near k i) (ak ▸ aj ▸ near k j)
  have hm : piece (cycle p) i = piece p j := by
    rw [cycle_piece,hi,hj,wheel_cycle_first]
  have hg : Congruent (piece p i) (piece (cycle p) i) :=
    congruent_trans (piece_congruent_mapped .swap p i)
      (piece_congruent_mapped .mirror (mapped .swap p) i)
  exact hnc hij (hm ▸ hg)

theorem no_defect_one_pinwheel_regions {n : ℤ} {p : Pieces4} (hn : 2 ≤ n)
    (hnc : Noncongruent p) (h : PinwheelRegions n p) : defect p ≠ 1 :=
  fun hd => no_close_pinwheel_regions hnc h (by omega)

private theorem reflect_y_wedges (n a : ℤ) :
    Congruent (firstWedge n 0 a).region (thirdWedge n a 0).region := by
  let g := Symmetry.mirror.plane.trans Symmetry.negate.plane
  refine ⟨g,image_eq_of_mem g ?_,?_⟩
  · intro z
    change (-(-z.1-z.2),-z.2) ∈ (thirdWedge n a 0).region ↔ z ∈ (firstWedge n 0 a).region
    simp only [firstWedge, thirdWedge, hex, Bounds.region, between, Set.mem_ofPred_eq,
      Int.cast_neg, Int.cast_zero]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro x y
    simp [g, Symmetry.plane, normSq]
    ring

private theorem reflect_x_wedges (n b : ℤ) :
    Congruent (secondWedge n 0 b).region (thirdWedge n 0 b).region := by
  let g₀ := Symmetry.mirror.plane.trans Symmetry.negate.plane
  let g := (Symmetry.swap.plane.trans g₀).trans Symmetry.swap.plane
  refine ⟨g,image_eq_of_mem g ?_,?_⟩
  · intro z
    change (-z.1,-(-z.2-z.1)) ∈ (thirdWedge n 0 b).region ↔ z ∈ (secondWedge n 0 b).region
    simp only [secondWedge, thirdWedge, hex, Bounds.region, between, Set.mem_ofPred_eq,
      Int.cast_neg, Int.cast_zero]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro x y
    simp [g,g₀, Symmetry.plane, Equiv.prodComm, normSq]
    ring

private theorem reflect_origin_wedges (n : ℤ) :
    Congruent (firstWedge n 0 0).region (secondWedge n 0 0).region := by
  let g := Symmetry.swap.plane.trans Symmetry.negate.plane
  refine ⟨g,image_eq_of_mem g ?_,?_⟩
  · intro z
    change (-z.2,-z.1) ∈ (secondWedge n 0 0).region ↔ z ∈ (firstWedge n 0 0).region
    simp only [firstWedge, secondWedge, hex, Bounds.region, between, Set.mem_ofPred_eq,
      Int.cast_neg, Int.cast_zero]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · intro x y
    simp [g, Symmetry.plane, Equiv.prodComm, normSq]
    ring

/-- The two intact class-A wedges of the Y-and-T form in the closed fundamental sector. -/
def YTRegions (n : ℤ) (p : Pieces4) : Prop :=
  ∃ (i j : Fin 4) (a b : ℤ), i ≠ j ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+b < n ∧
    ((piece p i = (firstWedge n b (a+b)).region ∧ piece p j = (thirdWedge n a b).region) ∨
      (piece p i = (secondWedge n a (a+b)).region ∧ piece p j = (thirdWedge n a b).region) ∨
      (piece p i = (firstWedge n b (a+b)).region ∧ piece p j = (secondWedge n a (a+b)).region))

theorem no_close_yt_regions {n : ℤ} {p : Pieces4}
    (hnc : Noncongruent p) (h : YTRegions n p) (hd : defect p < max 2 n) : False := by
  obtain ⟨i,j,a,b,hij,ha,hb,hdist,hpair⟩ := h
  have hap : InteriorApex n a b := ⟨by omega,by omega,by omega,by omega,by omega,hdist⟩
  let f₁ := wedgeArea n b (-a-b)
  let f₂ := wedgeArea n (-a-b) a
  let f₃ := wedgeArea n a b
  have he₁ : f₃-f₁ = b*(6*n-4*a-3*b) := by
    simp only [f₃,f₁,wedgeArea,max_eq_right (show -a ≤ 0 by omega),
      max_eq_left hb,max_eq_right (show -b ≤ 0 by omega),
      max_eq_right (show -a-b ≤ 0 by omega)]
    ring
  have he₂ : f₂-f₃ = 2*a*(3*n+b) := by
    simp only [f₂,f₃,wedgeArea,max_eq_right (show -a ≤ 0 by omega),
      max_eq_left hb,max_eq_left ha,max_eq_left (show 0 ≤ -(-a-b) by omega)]
    ring
  have hbzero (h : f₃-f₁ = 0) : b = 0 := by
    rw [he₁] at h
    rcases mul_eq_zero.mp h with h | h <;> omega
  have hazero (h : f₂-f₃ = 0) : a = 0 := by
    rw [he₂] at h
    rcases mul_eq_zero.mp h with h | h
    · omega
    · omega
  obtain ⟨g₁,g₂⟩ := y_gaps_ge ha hb hdist
  rw [← he₁] at g₁
  rw [← he₂] at g₂
  have hij' := area_le_area_add_defect p i j
  have hji' := area_le_area_add_defect p j i
  rcases hpair with ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
  · have ai : area p i = f₁ := first_piece_area hi hap
    have aj : area p j = f₃ := wedge_piece_area hj hap
    have hb0 : b = 0 := hbzero (by omega)
    subst b
    exact hnc hij (by simpa [hi,hj] using reflect_y_wedges n a)
  · have ai : area p i = f₂ := second_piece_area hi hap
    have aj : area p j = f₃ := wedge_piece_area hj hap
    have ha0 : a = 0 := hazero (by omega)
    subst a
    exact hnc hij (by simpa [hi,hj] using reflect_x_wedges n b)
  · have ai : area p i = f₁ := first_piece_area hi hap
    have aj : area p j = f₂ := second_piece_area hj hap
    have ha0 : a = 0 := hazero (by omega)
    have hb0 : b = 0 := hbzero (by omega)
    subst a
    subst b
    exact hnc hij (by simpa [hi,hj] using reflect_origin_wedges n)

theorem no_defect_one_yt_regions {n : ℤ} {p : Pieces4} (_hn : 1 ≤ n)
    (hnc : Noncongruent p) (h : YTRegions n p) : defect p ≠ 1 :=
  fun hd => no_close_yt_regions hnc h (hd ▸ lt_of_lt_of_le (by decide) (le_max_left 2 n))

def oriented (p : Pieces4) (g : List Symmetry) : Pieces4 :=
  g.foldl (fun q s => mapped s q) p

theorem oriented_defect (p : Pieces4) (g : List Symmetry) :
    defect (oriented p g) = defect p := by
  induction g generalizing p with
  | nil => rfl
  | cons s g ih =>
    change defect (oriented (mapped s p) g) = defect p
    exact (ih _).trans (mapped_defect s p)

theorem oriented_noncongruent {p : Pieces4} (h : Noncongruent p) (g : List Symmetry) :
    Noncongruent (oriented p g) := by
  induction g generalizing p with
  | nil => exact h
  | cons s g ih => exact ih (noncongruent_mapped h s)

def HasFullChord (n : ℤ) (p : Pieces4) : Prop :=
  ∃ (a : Axis) (k : ℤ), -n < k ∧ k < n ∧ ChordInNetwork n p a k

end D5.S3.Geometry.Polygons.Roldan.FourPiece
