/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison/VisibilityGeometry
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: none
   digest: Rational orientation and contact certificates for the real segment disjointness graphs. -/

import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

namespace VisibilityGeometry

abbrev Vertex := Fin 10
abbrev PointIndex := Fin 5
abbrev QPoint := ℚ × ℚ
abbrev RPoint := ℝ × ℝ

/-- The ten unordered pairs, represented by their increasing endpoint indices. -/
def endpoints : Vertex → PointIndex × PointIndex :=
  ![(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

private theorem endpoints_ordered : ∀ e : Vertex, (endpoints e).1 < (endpoints e).2 := by
  decide

private theorem endpoints_injective : Function.Injective endpoints := by
  decide

private theorem endpoints_complete :
    ∀ a b : PointIndex, a < b → ∃ e : Vertex, endpoints e = (a,b) := by
  decide

def pointsAQ : PointIndex → QPoint := ![(0,0), (1,1), (2,4), (3,9), (4,16)]
def pointsBQ : PointIndex → QPoint := ![(0,0), (0,3), (1,1), (1,2), (3,1)]

def toReal (p : QPoint) : RPoint := (p.1, p.2)

def pointsA (i : PointIndex) : RPoint := toReal (pointsAQ i)
def pointsB (i : PointIndex) : RPoint := toReal (pointsBQ i)

def closedSegment (p : PointIndex → RPoint) (e : Vertex) : Set RPoint :=
  segment ℝ (p (endpoints e).1) (p (endpoints e).2)

def edgesA : List (Vertex × Vertex) :=
  [(0,7),(0,8),(0,9),(1,9),(2,4),(3,4),(3,5),(3,7),(4,9),(6,7)]

def edgesB : List (Vertex × Vertex) :=
  [(0,7),(0,8),(0,9),(1,5),(1,6),(1,9),(2,6),(2,8),(3,4),(3,5),(3,7),(4,9),
   (5,8),(6,7)]

def AdjA (i j : Vertex) : Prop := (i,j) ∈ edgesA ∨ (j,i) ∈ edgesA
def AdjB (i j : Vertex) : Prop := (i,j) ∈ edgesB ∨ (j,i) ∈ edgesB

instance (i j : Vertex) : Decidable (AdjA i j) := by unfold AdjA; infer_instance
instance (i j : Vertex) : Decidable (AdjB i j) := by unfold AdjB; infer_instance

private theorem toReal_injective : Function.Injective toReal := by
  intro p q h
  apply Prod.ext
  · exact Rat.cast_injective (congrArg Prod.fst h)
  · exact Rat.cast_injective (congrArg Prod.snd h)

private theorem pointsA_injective : Function.Injective pointsA := by
  have h : Function.Injective pointsAQ := by decide
  exact fun _ _ he => h (toReal_injective he)

private theorem pointsB_injective : Function.Injective pointsB := by
  have h : Function.Injective pointsBQ := by decide
  exact fun _ _ he => h (toReal_injective he)

/-- Signed twice-area of a triangle. -/
def orientation {K : Type*} [CommRing K] (a b c : K × K) : K :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem orientation_cast (a b c : QPoint) :
    orientation (toReal a) (toReal b) (toReal c) = ((orientation a b c : ℚ) : ℝ) := by
  simp [orientation, toReal]

private theorem orientation_eq_zero_of_collinear (a b c : RPoint)
    (h : Collinear ℝ ({a,b,c} : Set RPoint)) (hab : a ≠ b) :
    orientation a b c = 0 := by
  have hc := h.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := b) (p₃ := c)
    (by simp) (by simp) (by simp) hab
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc
  rw [← ht, AffineMap.lineMap_apply_module, orientation]
  simp [smul_eq_mul]
  ring

private theorem not_collinear_of_orientation_ne_zero (a b c : QPoint)
    (h : orientation a b c ≠ 0) (hab : toReal a ≠ toReal b) :
    ¬ Collinear ℝ ({toReal a, toReal b, toReal c} : Set RPoint) := by
  intro hc
  have hzero := orientation_eq_zero_of_collinear _ _ _ hc hab
  rw [orientation_cast] at hzero
  exact h (Rat.cast_eq_zero.mp hzero)

private theorem pointsA_no_three_collinear (i j k : PointIndex)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({pointsA i, pointsA j, pointsA k} : Set RPoint) := by
  have h : ∀ i j k : PointIndex, i ≠ j → i ≠ k → j ≠ k →
      orientation (pointsAQ i) (pointsAQ j) (pointsAQ k) ≠ 0 := by decide +kernel
  exact not_collinear_of_orientation_ne_zero _ _ _ (h i j k hij hik hjk)
    (fun he => hij (pointsA_injective he))

private theorem pointsB_no_three_collinear (i j k : PointIndex)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({pointsB i, pointsB j, pointsB k} : Set RPoint) := by
  have h : ∀ i j k : PointIndex, i ≠ j → i ≠ k → j ≠ k →
      orientation (pointsBQ i) (pointsBQ j) (pointsBQ k) ≠ 0 := by decide +kernel
  exact not_collinear_of_orientation_ne_zero _ _ _ (h i j k hij hik hjk)
    (fun he => hij (pointsB_injective he))

private theorem orientation_lineMap (a b c d : RPoint) (t : ℝ) :
    orientation a b (AffineMap.lineMap c d t) =
      (1-t) * orientation a b c + t * orientation a b d := by
  rw [AffineMap.lineMap_apply_module]
  simp [orientation, smul_eq_mul]
  ring

private theorem orientation_on_segment (a b x : RPoint)
    (hx : x ∈ segment ℝ a b) : orientation a b x = 0 := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  rw [orientation_lineMap]
  unfold orientation
  ring

private theorem positive_on_segment (a b c d x : RPoint)
    (hc : 0 < orientation a b c) (hd : 0 < orientation a b d)
    (hx : x ∈ segment ℝ c d) : 0 < orientation a b x := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [orientation_lineMap]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  by_cases h : t = 0
  · simpa [h] using hc
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hc.le)
      (mul_pos (lt_of_le_of_ne ht0 (Ne.symm h)) hd)

private theorem negative_on_segment (a b c d x : RPoint)
    (hc : orientation a b c < 0) (hd : orientation a b d < 0)
    (hx : x ∈ segment ℝ c d) : orientation a b x < 0 := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [orientation_lineMap]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  by_cases h : t = 0
  · simpa [h] using hc
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hc.le)
      (mul_neg_of_pos_of_neg (lt_of_le_of_ne ht0 (Ne.symm h)) hd)

/-- Both endpoints of the second segment lie strictly to one side
of the supporting line of the first segment. -/
def SameSide (a b c d : QPoint) : Prop :=
  (0 < orientation a b c ∧ 0 < orientation a b d) ∨
  (orientation a b c < 0 ∧ orientation a b d < 0)

instance (a b c d : QPoint) : Decidable (SameSide a b c d) := by
  unfold SameSide
  infer_instance

private theorem disjoint_of_sameSide (a b c d : QPoint)
    (h : SameSide a b c d) :
    Disjoint (segment ℝ (toReal a) (toReal b)) (segment ℝ (toReal c) (toReal d)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hz := orientation_on_segment _ _ _ hx
  rcases h with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · have hpos := positive_on_segment (toReal a) (toReal b) (toReal c) (toReal d) x
      (by rw [orientation_cast]; exact Rat.cast_pos.mpr hc)
      (by rw [orientation_cast]; exact Rat.cast_pos.mpr hd) hy
    rw [hz] at hpos
    exact (lt_irrefl (0 : ℝ) hpos)
  · have hneg := negative_on_segment (toReal a) (toReal b) (toReal c) (toReal d) x
      (by rw [orientation_cast]; exact Rat.cast_lt_zero.mpr hc)
      (by rw [orientation_cast]; exact Rat.cast_lt_zero.mpr hd) hy
    rw [hz] at hneg
    exact (lt_irrefl (0 : ℝ) hneg)

/-- A sufficient certificate for closed-segment disjointness. -/
def Separated (a b c d : QPoint) : Prop := SameSide a b c d ∨ SameSide c d a b

instance (a b c d : QPoint) : Decidable (Separated a b c d) := by
  unfold Separated
  infer_instance

private theorem disjoint_of_separated (a b c d : QPoint)
    (h : Separated a b c d) :
    Disjoint (segment ℝ (toReal a) (toReal b)) (segment ℝ (toReal c) (toReal d)) :=
  h.elim (disjoint_of_sameSide a b c d) (fun h' => (disjoint_of_sameSide c d a b h').symm)

private def det (u v : QPoint) : ℚ := u.1*v.2 - u.2*v.1

/-- Candidate parameters from Cramer's rule for two supporting lines.
For equal endpoints on an identical segment, the zero parameters suffice. -/
def contactParams (a b c d : QPoint) : ℚ × ℚ :=
  let u := b - a
  let v := d - c
  let w := c - a
  (det w v / det u v, det w u / det u v)

private def mix (a b : QPoint) (t : ℚ) : QPoint :=
  ((1-t)*a.1 + t*b.1, (1-t)*a.2 + t*b.2)

/-- The candidate parameters describe an actual common point. -/
def Contact (a b c d : QPoint) : Prop :=
  let (t,s) := contactParams a b c d
  (0 ≤ t ∧ t ≤ 1) ∧ (0 ≤ s ∧ s ≤ 1) ∧ mix a b t = mix c d s

instance (a b c d : QPoint) : Decidable (Contact a b c d) := by
  unfold Contact
  dsimp
  infer_instance

private theorem cast_mix (a b : QPoint) (t : ℚ) :
    toReal (mix a b t) = AffineMap.lineMap (toReal a) (toReal b) (t : ℝ) := by
  rw [AffineMap.lineMap_apply_module]
  apply Prod.ext <;> simp [toReal, mix, smul_eq_mul]

private theorem not_disjoint_of_contact (a b c d : QPoint)
    (h : Contact a b c d) :
    ¬ Disjoint (segment ℝ (toReal a) (toReal b)) (segment ℝ (toReal c) (toReal d)) := by
  obtain ⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩, he⟩ := h
  rw [Set.disjoint_left]
  intro hd
  have hreal := congrArg toReal he
  simp only [cast_mix] at hreal
  change AffineMap.lineMap (toReal a) (toReal b) (↑(contactParams a b c d).1 : ℝ) =
    AffineMap.lineMap (toReal c) (toReal d) (↑(contactParams a b c d).2 : ℝ) at hreal
  have ht : (↑(contactParams a b c d).1 : ℝ) ∈ Set.Icc 0 1 := by
    exact ⟨by exact_mod_cast ht0, by exact_mod_cast ht1⟩
  have hs : (↑(contactParams a b c d).2 : ℝ) ∈ Set.Icc 0 1 := by
    exact ⟨by exact_mod_cast hs0, by exact_mod_cast hs1⟩
  apply hd (lineMap_mem_segment ℝ (toReal a) (toReal b) ht)
  rw [hreal]
  exact lineMap_mem_segment ℝ (toReal c) (toReal d) hs

private theorem disjoint_iff_of_certificates
    (a b c d : QPoint) (adj : Prop)
    (hsep : adj → Separated a b c d) (hcon : ¬ adj → Contact a b c d) :
    Disjoint (segment ℝ (toReal a) (toReal b)) (segment ℝ (toReal c) (toReal d)) ↔ adj := by
  classical
  exact ⟨fun h => by
    by_contra hn
    exact not_disjoint_of_contact _ _ _ _ (hcon hn) h,
    fun h => disjoint_of_separated _ _ _ _ (hsep h)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certificatesA :
    ∀ i j : Vertex,
      (AdjA i j → Separated (pointsAQ (endpoints i).1) (pointsAQ (endpoints i).2)
        (pointsAQ (endpoints j).1) (pointsAQ (endpoints j).2)) ∧
      (¬ AdjA i j → Contact (pointsAQ (endpoints i).1) (pointsAQ (endpoints i).2)
        (pointsAQ (endpoints j).1) (pointsAQ (endpoints j).2)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certificatesB :
    ∀ i j : Vertex,
      (AdjB i j → Separated (pointsBQ (endpoints i).1) (pointsBQ (endpoints i).2)
        (pointsBQ (endpoints j).1) (pointsBQ (endpoints j).2)) ∧
      (¬ AdjB i j → Contact (pointsBQ (endpoints i).1) (pointsBQ (endpoints i).2)
        (pointsBQ (endpoints j).1) (pointsBQ (endpoints j).2)) := by decide +kernel

private theorem disjoint_A_iff (i j : Vertex) :
    Disjoint (closedSegment pointsA i) (closedSegment pointsA j) ↔ AdjA i j :=
  disjoint_iff_of_certificates _ _ _ _ _ (certificatesA i j).1 (certificatesA i j).2

private theorem disjoint_B_iff (i j : Vertex) :
    Disjoint (closedSegment pointsB i) (closedSegment pointsB j) ↔ AdjB i j :=
  disjoint_iff_of_certificates _ _ _ _ _ (certificatesB i j).1 (certificatesB i j).2

end VisibilityGeometry
