/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/Pinwheel
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The central triangle and outer regions of a pinwheel. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.JunctionRegions

/-! The central triangle and outer regions of a pinwheel. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open _root_.D5.S3.Geometry.Polygons.Roldan.Classification
open Set

/-- The central triangle in the orientation (z_i ≥ -b_i). Its supporting
coordinate bounds include the actual opposite vertices. -/
def centralTriangle (a b c : ℤ) : Bounds := ⟨-a,b+c,-b,a+c,-a-b,c⟩

theorem central_triangle_area {a b c : ℤ} (hs : 0 ≤ a+b+c) :
    (centralTriangle a b c).area = (a+b+c)^2 := by
  rw [Bounds.area_strips]
  change (∑ x ∈ Finset.Ico (-a) (b+c),
    ((Finset.Ico ((centralTriangle a b c).stripLo x)
      ((centralTriangle a b c).stripHi x)).card : ℤ)) = _
  have h := sum_odd_strips (k := -a) (n := b+c) (by omega)
  rw [show b+c-(-a) = a+b+c by omega] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.mem_Ico.mp hx
  simp only [centralTriangle, Bounds.stripLo, Bounds.stripHi]
  rw [max_eq_left (by omega), min_eq_right (by omega), Int.card_Ico_of_le _ _ (by omega)]
  ring

/-- The three vertices opposite the supports on (z_1,z_2,z_3), respectively. -/
def centralCorners (n a b c : ℤ) : Prop :=
  latticePoint (b+c) (-b) ∈ (hex n).strict ∧
  latticePoint (-a) (a+c) ∈ (hex n).strict ∧
  latticePoint (-a) (-b) ∈ (hex n).strict

private theorem pinwheel_offsets_of_large_triangle {n a b c : ℤ} {p : Pieces4} {r : Fin 4}
    (hn : 0 ≤ n) (hbig : n^2 < area p r)
    (hs : 0 < a+b+c) (htri : piece p r = (centralTriangle a b c).region)
    (hcorner : centralCorners n a b c) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ a+b < n ∧ b+c < n ∧ c+a < n := by
  have ha := area_of_region htri
  rw [central_triangle_area hs.le] at ha
  have hs' : n < a+b+c := by
    by_contra! h
    have hmul : 0 ≤ (n-(a+b+c))*(n+(a+b+c)) := mul_nonneg (by omega) (by omega)
    nlinarith only [ha,hbig,hmul]
  obtain ⟨h₁,h₂,h₃⟩ := hcorner
  have hbc : b+c < n := by
    exact_mod_cast (show (↑(b+c) : ℝ) < n from h₁.2.1)
  have hac : a+c < n := by
    exact_mod_cast (show (↑(a+c) : ℝ) < n from h₂.2.2.2.1)
  have hab : a+b < n := by
    have hx := h₃.2.2.2.2.1
    have hy : (-(n:ℝ)) < -(a:ℝ)-b := by
      simpa [hex, latticePoint, sub_eq_add_neg] using hx
    exact_mod_cast (show (a:ℝ)+b < n by linarith)
  omega

theorem pinwheel_offsets_of_triangle {n a b c : ℤ} {p : Pieces4} {r : Fin 4}
    (hn : 2 ≤ n) (ho : Odd n) (hp : Partitions n p) (hd : defect p = 1)
    (hs : 0 < a+b+c) (htri : piece p r = (centralTriangle a b c).region)
    (hcorner : centralCorners n a b c) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ a+b < n ∧ b+c < n ∧ c+a < n :=
  pinwheel_offsets_of_large_triangle (by omega) (odd_defect_one_area_bounds hn ho hp hd r).1
    hs htri hcorner

/-- These are the possible counts if the network has no chord, once the
angle identity and the simple-graph incidence relation have been proved. -/
theorem junction_counts_without_chord {boundary threes fours inner : ℕ}
    (hangle : boundary + threes + 2*fours = 6) (hboundary : 3 ≤ boundary)
    (hend : 3*threes+4*fours = boundary+2*inner)
    (hsimple : 2*inner ≤ (threes+fours)*(threes+fours-1))
    (hfour : fours = 0 ∨ 0 < inner) :
    (boundary = 4 ∧ threes = 2 ∧ fours = 0 ∧ inner = 1) ∨
      (boundary = 3 ∧ threes = 3 ∧ fours = 0 ∧ inner = 3) := by
  have h₃ : threes ≤ 3 := by omega
  have h₄ : fours ≤ 1 := by omega
  interval_cases threes <;> interval_cases fours <;> omega

theorem central_triangle_region (a b c : ℤ) :
    (centralTriangle a b c).region =
      {z | -(a : ℝ) ≤ z.1 ∧ -(b : ℝ) ≤ z.2 ∧ -(c : ℝ) ≤ z3 z} := by
  ext z
  simp only [centralTriangle, Bounds.region, between, Set.mem_ofPred_eq, z3]
  push_cast
  constructor
  · rintro ⟨⟨h₁,_⟩,⟨h₂,_⟩,_,h₃⟩
    exact ⟨h₁,h₂,by linarith⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,by linarith⟩,⟨h₂,by linarith⟩,by linarith,by linarith⟩

theorem pinwheel_regions_cover {n a b c : ℤ} (hs : 0 < a+b+c)
    (hsub : (centralTriangle a b c).region ⊆ (hex n).region) :
    (centralTriangle a b c).region ∪
      (wheelSector n a b ∪ (wheelSecond n b c ∪ wheelThird n c a)) =
      (hex n).region := by
  ext z
  constructor
  · rintro (h | h | h | h)
    · exact hsub h
    · exact h.1
    · exact h.1
    · exact h.1
  · intro hz
    by_cases h : z ∈ (centralTriangle a b c).region
    · exact Or.inl h
    · rw [central_triangle_region a b c] at h
      exact Or.inr (pinwheel_exterior hs z hz h)

theorem pinwheel_outer_interiors_disjoint (n a b c : ℤ) :
    Disjoint (interior (wheelSector n a b)) (interior (wheelSecond n b c)) ∧
    Disjoint (interior (wheelSecond n b c)) (interior (wheelThird n c a)) ∧
    Disjoint (interior (wheelThird n c a)) (interior (wheelSector n a b)) := by
  have h₁ : wheelSector n a b ⊆ Axis.upper .y (-b) := by
    rintro z ⟨_,_,h⟩
    simpa [Axis.upper, Axis.coord] using h
  have h₂ : wheelSecond n b c ⊆ Axis.lower .y (-b) := by
    rintro z ⟨_,h,_⟩
    simpa [Axis.lower, Axis.coord] using h
  have h₃ : wheelSecond n b c ⊆ Axis.lower .sum c := by
    rintro z ⟨_,_,h⟩
    change z.1+z.2 ≤ (c : ℝ)
    unfold z3 at h
    linarith
  have h₄ : wheelThird n c a ⊆ Axis.upper .sum c := by
    rintro z ⟨_,h,_⟩
    change (c : ℝ) ≤ z.1+z.2
    unfold z3 at h
    linarith
  have h₅ : wheelThird n c a ⊆ Axis.upper .x (-a) := by
    rintro z ⟨_,_,h⟩
    simpa [Axis.upper, Axis.coord] using h
  have h₆ : wheelSector n a b ⊆ Axis.lower .x (-a) := by
    rintro z ⟨_,h,_⟩
    simpa [Axis.lower, Axis.coord] using h
  refine ⟨?_,?_,?_⟩
  · exact (strictSide_excludes .y (-b) true).mono
      (interior_of_side (b := true) h₁) (interior_subset.trans h₂)
  · exact (strictSide_excludes .sum c false).mono
      (interior_of_side (b := false) h₃) (interior_subset.trans h₄)
  · exact (strictSide_excludes .x (-a) true).mono
      (interior_of_side (b := true) h₅) (interior_subset.trans h₆)

/-- The normalized pinwheel geometry before applying the area bound to its
offsets. -/
def PinwheelTriangleRegions (n : ℤ) (p : Pieces4) : Prop :=
  ∃ (r i j k : Fin 4) (a b c : ℤ), i ≠ j ∧ 0 < a+b+c ∧ centralCorners n a b c ∧
    piece p r = (centralTriangle a b c).region ∧
    piece p i = wheelSector n a b ∧ piece p j = wheelSecond n b c ∧ piece p k = wheelThird n c a

theorem pinwheel_regions_of_large_triangle_regions {n : ℤ} {p : Pieces4}
    (harea : ∀ i, n^2 < area p i)
    (h : PinwheelTriangleRegions n p) : PinwheelRegions n p := by
  obtain ⟨r,i,j,k,a,b,c,hij,hs,hcorner,ht,hi,hj,hk⟩ := h
  have hn : 0 ≤ n := by
    have hlo : -(n : ℝ) < (latticePoint (b + c) (-b)).1 := by
      simpa only [hex, Int.cast_neg] using hcorner.1.1
    have hhi : (latticePoint (b + c) (-b)).1 < (n : ℝ) := hcorner.1.2.1
    exact_mod_cast (show (0 : ℝ) ≤ n by linarith)
  obtain ⟨ha,hb,hc,hab,hbc,hca⟩ := pinwheel_offsets_of_large_triangle hn (harea r) hs ht hcorner
  exact ⟨i,j,k,a,b,c,hij,ha.le,hb.le,hc.le,hab,hbc,hca,hi,hj,hk⟩

theorem pinwheel_regions_of_triangle_regions {n : ℤ} {p : Pieces4}
    (hn : 2 ≤ n) (ho : Odd n) (hp : Partitions n p) (hd : defect p = 1)
    (h : PinwheelTriangleRegions n p) : PinwheelRegions n p :=
  pinwheel_regions_of_large_triangle_regions
    (fun i => (odd_defect_one_area_bounds hn ho hp hd i).1) h

theorem oriented_partitions {n : ℤ} {p : Pieces4} (hp : Partitions n p)
    (g : List D5.S3.Geometry.Polygons.Roldan.TwoChord.Symmetry) : Partitions n (oriented p g) := by
  induction g generalizing p with
  | nil => exact hp
  | cons s g ih => exact ih (hp.mapped s)

end D5.S3.Geometry.Polygons.Roldan.FourPiece
