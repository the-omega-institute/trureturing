/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9NearFifteenOppositeEdge
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The deficient double-flip orbit determines the extremal fifteen-slot profile. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The fifteen-slot opposite pure edge

Coordinates are split as active bits 1, 2, 4, inactive bits 8, 16, and
transverse bit 32. A point in either parity bank is indexed by its active
slice, transverse side, and bit 8. The parity condition determines bit 16.

In each active slice the two even corners on either side form the inactive
pair. The two even corners on the other side are precisely the two
transverse-plus-inactive corrections of either corner. Thus excluding those
two distance-two contacts gives exclusive ownership of the slice.
The slot-count lemma below gives one singleton and seven full slices.

Translate by the occupied even point in the singleton slice. This is an even
translation, preserves each coordinate direction, and puts the singleton at
slice 0, side false, corner false. The colours are named by their chosen
endpoint after translation. The normalized theorem uses these coordinates.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9NearFifteenOppositeEdge

open scoped BigOperators
open Finset

/-- One point contributes one to the occupancy count. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

private theorem bit_mono {p q : Bool} (h : p = true → q = true) : bit p ≤ bit q := by
  cases p <;> cases q <;> simp_all [bit]

/-- Seven of the eight active slices are full and one is deficient by one. -/
theorem unique_defect (n : Fin 8 → ℕ) (hcap : ∀ r, n r ≤ 2)
    (htotal : ∑ r, n r = 15) :
    ∃ d, n d = 1 ∧ ∀ r, r ≠ d → n r = 2 := by
  let deficit (r : Fin 8) := 2 - n r
  have hsum : (∑ r, deficit r) = 1 := by
    dsimp [deficit]
    rw [sum_tsub_distrib _ (fun r _ => hcap r), htotal]
    simp
  obtain ⟨d, _, hd⟩ := sum_pos_iff.mp (show 0 < ∑ r, deficit r by omega)
  have hsplit := sum_erase_add (s := (univ : Finset (Fin 8))) deficit (mem_univ d)
  rw [hsum] at hsplit
  have hnd : deficit d = 1 := by omega
  refine ⟨d, ?_, ?_⟩
  · dsimp [deficit] at hnd
    omega
  · intro r hr
    have hle := single_le_sum (f := deficit) (fun _ _ => Nat.zero_le _)
      (show r ∈ (univ : Finset (Fin 8)).erase d from mem_erase.mpr ⟨hr, mem_univ _⟩)
    have hnr := hcap r
    change 2 - n r ≤ _ at hle
    omega

/-- The three single-active-bit flips. -/
def neighbours (r : Fin 8) : Fin 8 × Fin 8 × Fin 8 :=
  ![(1, 2, 4), (0, 3, 5), (3, 0, 6), (2, 1, 7),
    (5, 6, 0), (4, 7, 1), (7, 4, 2), (6, 5, 3)] r

/-- A pair of corners in one even bank, described by its owner and fullness. -/
abbrev Pair := Bool × Bool

def present (p : Pair) (side corner : Bool) : Bool :=
  (side == p.1) && (p.2 || !corner)

def pairAt (owner : Fin 8 → Bool) (r : Fin 8) : Pair :=
  (owner r, decide (r ≠ 0))

/-- The chosen occupancy in the normalized even bank. -/
def chosen (owner : Fin 8 → Bool) (r : Fin 8) (side corner : Bool) : Bool :=
  present (pairAt owner r) side corner

/-- The four pairs whose points can give a free edge into an odd corner. -/
structure Site where
  here : Pair
  first : Pair
  second : Pair
  third : Pair

def site (owner : Fin 8 → Bool) (r : Fin 8) : Site :=
  let ns := neighbours r
  ⟨pairAt owner r, pairAt owner ns.1, pairAt owner ns.2.1, pairAt owner ns.2.2⟩

def Site.free (p : Site) (s c : Bool) : ℕ :=
  bit (present p.here s false) + bit (present p.here s true) +
    bit (present p.first s c) + bit (present p.second s c) + bit (present p.third s c)

def Site.across (p : Site) (s c : Bool) : Bool := present p.here (!s) c

/-- The degree and colour tests for an odd corner, using only chosen neighbours. -/
def Site.eligible (p : Site) (s c : Bool) : Bool :=
  decide (p.free s c + bit (p.across s c) ≤ 3) &&
    (!(p.across s c) || decide (p.free s c = 0))

/-- The inactive square removes one corner if both even corners are present. -/
def Site.sideCap (p : Site) (s : Bool) : ℕ :=
  if present p.here s false && present p.here s true then
    bit (p.eligible s false || p.eligible s true)
  else bit (p.eligible s false) + bit (p.eligible s true)

def Site.cap (p : Site) : ℕ := p.sideCap false + p.sideCap true

abbrev Occupancy := Fin 8 → Bool → Bool → Bool

/-- Local hypotheses supplied by the ambient induced graph.

The degree hypothesis counts a subset of incident edges. The two colour
hypotheses express separation across a cube edge: free chosen neighbours have
the same side label, and a chosen transverse neighbour has the other label.
The inactive-square hypothesis follows from the four-cycle prohibition. -/
structure Geometry (owner : Fin 8 → Bool) (occupied colour : Occupancy) : Prop where
  degree : ∀ r s c, occupied r s c = true →
    (site owner r).free s c + bit ((site owner r).across s c) ≤ 3
  freeColour : ∀ r s c, occupied r s c = true →
    0 < (site owner r).free s c → colour r s c = s
  acrossColour : ∀ r s c, occupied r s c = true →
    (site owner r).across s c = true → colour r s c = !s
  inactiveSquare : ∀ r s, chosen owner r s false = true → chosen owner r s true = true →
    occupied r s false = true → occupied r s true = false

def sideCount (occupied : Occupancy) (r : Fin 8) (s : Bool) : ℕ :=
  bit (occupied r s false) + bit (occupied r s true)

private theorem eligible_of_occupied {owner : Fin 8 → Bool} {occupied colour : Occupancy}
    (h : Geometry owner occupied colour) (r : Fin 8) (s c : Bool)
    (ho : occupied r s c = true) : (site owner r).eligible s c = true := by
  have hd : decide ((site owner r).free s c + bit ((site owner r).across s c) ≤ 3) = true :=
    decide_eq_true (h.degree r s c ho)
  unfold Site.eligible
  rw [hd]
  cases ha : (site owner r).across s c
  · simp [ha]
  · have hz : (site owner r).free s c = 0 := by
      by_contra hn
      have hf := h.freeColour r s c ho (Nat.pos_of_ne_zero hn)
      have ht := h.acrossColour r s c ho ha
      have he := hf.symm.trans ht
      cases s <;> simp at he
    simp [ha, hz]

private theorem two_corners_le (o₀ o₁ e₀ e₁ square : Bool)
    (h₀ : o₀ = true → e₀ = true) (h₁ : o₁ = true → e₁ = true)
    (hs : square = true → o₀ = true → o₁ = false) :
    bit o₀ + bit o₁ ≤ (if square then bit (e₀ || e₁) else bit e₀ + bit e₁) := by
  cases square
  · simpa using Nat.add_le_add (bit_mono h₀) (bit_mono h₁)
  · cases o₀ <;> cases o₁ <;> cases e₀ <;> cases e₁ <;> simp_all [bit]

theorem sideCount_le_sideCap {owner : Fin 8 → Bool} {occupied colour : Occupancy}
    (h : Geometry owner occupied colour) (r : Fin 8) (s : Bool) :
    sideCount occupied r s ≤ (site owner r).sideCap s := by
  unfold sideCount Site.sideCap
  apply two_corners_le
  · exact eligible_of_occupied h r s false
  · exact eligible_of_occupied h r s true
  · intro hs
    have hp := Bool.and_eq_true_iff.mp hs
    exact h.inactiveSquare r s hp.1 hp.2

private theorem sliceCount_le_cap {owner : Fin 8 → Bool} {occupied colour : Occupancy}
    (h : Geometry owner occupied colour) (r : Fin 8) :
    sideCount occupied r false + sideCount occupied r true ≤ (site owner r).cap :=
  Nat.add_le_add (sideCount_le_sideCap h r false) (sideCount_le_sideCap h r true)

/-- Count on both sides, ordered by active Hamming weight. -/
def totalOpposite (occupied : Occupancy) : ℕ :=
  let n := fun r => sideCount occupied r false + sideCount occupied r true
  n 0 + n 1 + n 2 + n 4 + n 6 + n 5 + n 3 + n 7

def chosenCount (owner : Fin 8 → Bool) (s : Bool) : ℕ :=
  ∑ r : Fin 8, (bit (chosen owner r s false) + bit (chosen owner r s true))

def same (a b : Bool) : ℕ := bit (a == b)

/-- A full slice with three full neighbours contributes by its same-owner degree. -/
def farCap (d : ℕ) : ℕ :=
  (if d ≤ 1 then 1 else 0) + (if d = 3 then 2 else 0)

/-- A full slice adjacent to the defect can contribute one more at degree two. -/
def nearCap (d : ℕ) : ℕ := if d = 3 then 2 else 1

def rootCap (a b c : Bool) : ℕ := if bit a + bit b + bit c = 0 then 2 else 3

/-- Three evaluations of a single slice. Each row depends on at most four
owner bits. The deficient neighbour may be placed first by permuting the
three free active flips. -/
private theorem full_full_cap (s a b c : Bool) :
    (Site.mk (s, true) (a, true) (b, true) (c, true)).cap =
      farCap (same s a + same s b + same s c) := by
  cases s <;> cases a <;> cases b <;> cases c <;> decide

private theorem full_defect_cap (s a b : Bool) :
    (Site.mk (s, true) (false, false) (a, true) (b, true)).cap =
      nearCap (same s false + same s a + same s b) := by
  cases s <;> cases a <;> cases b <;> decide

private theorem defect_cap (a b c : Bool) :
    (Site.mk (false, false) (a, true) (b, true) (c, true)).cap ≤ rootCap a b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem Site.cap_rotate (p q₁ q₂ q₃ : Pair) :
    (Site.mk p q₁ q₂ q₃).cap = (Site.mk p q₂ q₃ q₁).cap := by
  have h (s c : Bool) :
      (Site.mk p q₁ q₂ q₃).free s c = (Site.mk p q₂ q₃ q₁).free s c := by
    dsimp only [Site.free]
    omega
  have he (s c : Bool) :
      (Site.mk p q₁ q₂ q₃).eligible s c = (Site.mk p q₂ q₃ q₁).eligible s c :=
    congrArg (fun n => decide (n + bit (present p (!s) c) ≤ 3) &&
      (!present p (!s) c || decide (n = 0))) (h s c)
  simp only [Site.cap, Site.sideCap, he]

/-- The distance-one slices are 1, 2, 4. Their opposite distance-two
slices are 6, 5, 3. The tip is 7.

Equivalently the sum is 9 plus one if any distance-one owner is true,
plus the number of degree-three vertices outside the root, minus the
number of degree-two vertices at distance at least two. This identity
uses the conservative root bound and is due to the independent Pro check.
The proof below instead groups the terms by distance to use the symmetry. -/
def residualCap (a₁ a₂ a₃ b₁ b₂ b₃ t : Bool) : ℕ :=
  rootCap a₁ a₂ a₃ +
    nearCap (same a₁ false + same a₁ b₂ + same a₁ b₃) +
    nearCap (same a₂ false + same a₂ b₁ + same a₂ b₃) +
    nearCap (same a₃ false + same a₃ b₁ + same a₃ b₂) +
    farCap (same b₁ a₂ + same b₁ a₃ + same b₁ t) +
    farCap (same b₂ a₁ + same b₂ a₃ + same b₂ t) +
    farCap (same b₃ a₁ + same b₃ a₂ + same b₃ t) +
    farCap (same t b₁ + same t b₂ + same t b₃)

private theorem residualCap_rotate (a b c x y z t : Bool) :
    residualCap a b c x y z t = residualCap b c a y z x t := by
  simp only [residualCap, rootCap, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem residualCap_swap (a b c x y z t : Bool) :
    residualCap a b c x y z t = residualCap a c b x z y t := by
  simp only [residualCap, rootCap, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private def survives (a b c x y z t : Bool) : Prop :=
  (a || b || c || x || y || z || t) = true ∧ 13 ≤ residualCap a b c x y z t

private theorem survives_rotate (a b c x y z t : Bool) :
    survives a b c x y z t ↔ survives b c a y z x t := by
  unfold survives
  rw [residualCap_rotate a b c x y z t]
  have h : (a || b || c || x || y || z || t) = (b || c || a || y || z || x || t) := by
    simp only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]
  rw [h]

private theorem survives_swap (a b c x y z t : Bool) :
    survives a b c x y z t ↔ survives a c b x z y t := by
  unfold survives
  rw [residualCap_swap a b c x y z t]
  have h : (a || b || c || x || y || z || t) = (a || c || b || x || z || y || t) := by
    simp only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]
  rw [h]

/-- The uniform distance-one layer allows all permutations of the other layer.
The four rows here are its possible weights, with either colour at the tip. -/
private theorem uniform_rows (a x y z t : Bool) (h : survives a a a x y z t) :
    a = true ∧ x = true ∧ y = true ∧ z = true ∧ t = true := by
  have row (a t : Bool) :
      ¬ survives a a a false false false t ∧
      ¬ survives a a a true false false t ∧
      ¬ survives a a a false true true t ∧
      (survives a a a true true true t → a = true ∧ t = true) := by
    unfold survives
    cases a <;> cases t <;> decide
  obtain ⟨h0, h1, h2, h3⟩ := row a t
  cases x <;> cases y <;> cases z
  · exact (h0 h).elim
  · exact (h1 ((survives_rotate a a a false true false t).mp
      ((survives_rotate a a a false false true t).mp h))).elim
  · exact (h1 ((survives_rotate a a a false true false t).mp h)).elim
  · exact (h2 h).elim
  · exact (h1 h).elim
  · exact (h2 ((survives_rotate a a a true false true t).mp h)).elim
  · exact (h2 ((survives_rotate a a a true false true t).mp
      ((survives_rotate a a a true true false t).mp h))).elim
  · exact ⟨(h3 h).1, rfl, rfl, rfl, (h3 h).2⟩

/-- An exceptional distance-one colour fixes one axis. The other two axes
may be swapped, so the pair of other distance-two colours has three rows.

There is also a direct count. The two distance-two vertices on the
repeated axes contribute one apiece exactly when their colours differ
from the tip. If the exceptional distance-one colour is false, a sum of
13 requires all three upper bounds to be tight. The two repeated
distance-two colours must both be false, the exceptional distance-two
colour and tip must be true, and the tip would then contribute one
instead of two. If the exceptional distance-one colour is true, a true
exceptional distance-two colour gives a total at most 11. For a false
exceptional distance-two colour, let k count the false colours on the
other two distance-two vertices. A true tip gives total at most
8 + 2*k. A false tip gives total at most 8 + k + (2-k) + 2. -/
private theorem mixed_rows (a b x y z t : Bool) (hne : a ≠ b) :
    ¬ survives a b b x y z t := by
  have row (a b x t : Bool) :
      a ≠ b → ¬ survives a b b x false false t ∧
        ¬ survives a b b x false true t ∧ ¬ survives a b b x true true t := by
    unfold survives
    cases a <;> cases b <;> cases x <;> cases t <;> decide
  obtain ⟨h0, h1, h2⟩ := row a b x t hne
  intro h
  cases y <;> cases z
  · exact h0 h
  · exact h1 h
  · exact h1 ((survives_swap a b b x true false t).mp h)
  · exact h2 h

/-- Up to axis permutation, only the colouring with singleton root survives.
The four uniform rows and the three mixed rows account for the symmetry. -/
theorem residual_classification (a b c x y z t : Bool)
    (hcolour : (a || b || c || x || y || z || t) = true)
    (hcap : 13 ≤ residualCap a b c x y z t) :
    a = true ∧ b = true ∧ c = true ∧ x = true ∧ y = true ∧ z = true ∧ t = true := by
  have h : survives a b c x y z t := ⟨hcolour, hcap⟩
  by_cases hab : a = b
  · by_cases hbc : b = c
    · subst c
      subst b
      obtain ⟨ha, hx, hy, hz, ht⟩ := uniform_rows a x y z t h
      exact ⟨ha, ha, ha, hx, hy, hz, ht⟩
    · subst b
      have h' := (survives_rotate a c a y z x t).mp ((survives_rotate a a c x y z t).mp h)
      exact (mixed_rows c a z x y t (Ne.symm hbc) h').elim
  · by_cases hbc : b = c
    · subst c
      exact (mixed_rows a b x y z t hab h).elim
    · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
      subst c
      exact (mixed_rows b a y z x t (Ne.symm hab) ((survives_rotate a b a x y z t).mp h)).elim

private theorem totalOpposite_le_residualCap {owner : Fin 8 → Bool}
    {occupied colour : Occupancy} (h0 : owner 0 = false)
    (h : Geometry owner occupied colour) :
    totalOpposite occupied ≤
      residualCap (owner 1) (owner 2) (owner 4) (owner 6) (owner 5) (owner 3) (owner 7) := by
  have hRoot : (site owner 0).cap ≤ rootCap (owner 1) (owner 2) (owner 4) := by
    change (Site.mk (owner 0, false) (owner 1, true) (owner 2, true) (owner 4, true)).cap ≤ _
    rw [h0]
    exact defect_cap _ _ _
  have hOne : (site owner 1).cap =
      nearCap (same (owner 1) false + same (owner 1) (owner 5) + same (owner 1) (owner 3)) := by
    change (Site.mk (owner 1, true) (owner 0, false) (owner 3, true) (owner 5, true)).cap = _
    rw [h0, full_defect_cap] <;> simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hTwo : (site owner 2).cap =
      nearCap (same (owner 2) false + same (owner 2) (owner 6) + same (owner 2) (owner 3)) := by
    change (Site.mk (owner 2, true) (owner 3, true) (owner 0, false) (owner 6, true)).cap = _
    rw [Site.cap_rotate, h0, full_defect_cap]
  have hFour : (site owner 4).cap =
      nearCap (same (owner 4) false + same (owner 4) (owner 6) + same (owner 4) (owner 5)) := by
    change (Site.mk (owner 4, true) (owner 5, true) (owner 6, true) (owner 0, false)).cap = _
    rw [← Site.cap_rotate (owner 4, true) (owner 0, false) (owner 5, true) (owner 6, true),
      h0, full_defect_cap] <;> simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hSix : (site owner 6).cap =
      farCap (same (owner 6) (owner 2) + same (owner 6) (owner 4) + same (owner 6) (owner 7)) := by
    change (Site.mk (owner 6, true) (owner 7, true) (owner 4, true) (owner 2, true)).cap = _
    rw [full_full_cap] <;> simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hFive : (site owner 5).cap =
      farCap (same (owner 5) (owner 1) + same (owner 5) (owner 4) + same (owner 5) (owner 7)) := by
    change (Site.mk (owner 5, true) (owner 4, true) (owner 7, true) (owner 1, true)).cap = _
    rw [full_full_cap] <;> simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hThree : (site owner 3).cap =
      farCap (same (owner 3) (owner 1) + same (owner 3) (owner 2) + same (owner 3) (owner 7)) := by
    change (Site.mk (owner 3, true) (owner 2, true) (owner 1, true) (owner 7, true)).cap = _
    rw [full_full_cap] <;> simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hTip : (site owner 7).cap =
      farCap (same (owner 7) (owner 6) + same (owner 7) (owner 5) + same (owner 7) (owner 3)) := by
    change (Site.mk (owner 7, true) (owner 6, true) (owner 5, true) (owner 3, true)).cap = _
    rw [full_full_cap]
  have b0 := sliceCount_le_cap h 0
  have b1 := sliceCount_le_cap h 1
  have b2 := sliceCount_le_cap h 2
  have b4 := sliceCount_le_cap h 4
  have b6 := sliceCount_le_cap h 6
  have b5 := sliceCount_le_cap h 5
  have b3 := sliceCount_le_cap h 3
  have b7 := sliceCount_le_cap h 7
  rw [hOne] at b1
  rw [hTwo] at b2
  rw [hFour] at b4
  rw [hSix] at b6
  rw [hFive] at b5
  rw [hThree] at b3
  rw [hTip] at b7
  simp only [totalOpposite, residualCap]
  omega

/-- After normalization, the 43-point threshold forces the singleton
against all fourteen available chosen corners at the other endpoint. -/
theorem singleton_owner {owner : Fin 8 → Bool} {occupied colour : Occupancy}
    (h0 : owner 0 = false) (hother : ∃ r, owner r = true)
    (hgeometry : Geometry owner occupied colour) (hscore : 43 ≤ 2 * 15 + totalOpposite occupied) :
    owner = fun r => decide (r ≠ 0) := by
  have hcap := totalOpposite_le_residualCap h0 hgeometry
  have hthreshold : 13 ≤ residualCap
      (owner 1) (owner 2) (owner 4) (owner 6) (owner 5) (owner 3) (owner 7) := by omega
  have hnonempty : (owner 1 || owner 2 || owner 4 || owner 6 ||
      owner 5 || owner 3 || owner 7) = true := by
    obtain ⟨r, hr⟩ := hother
    fin_cases r <;> simp_all [Bool.or_eq_true_iff]
  obtain ⟨h1, h2, h4, h6, h5, h3, h7⟩ :=
    residual_classification _ _ _ _ _ _ _ hnonempty hthreshold
  funext r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

/-- The surviving owner function has one chosen point on the defect side and
fourteen on the other side. -/
theorem singleton_chosen_counts :
    chosenCount (fun r => decide (r ≠ 0)) false = 1 ∧
      chosenCount (fun r => decide (r ≠ 0)) true = 14 := by
  simp [chosenCount, chosen, pairAt, present, bit, Fin.sum_univ_succ, Fin.sum_univ_zero]

/-- With joint score at least 43, the 15-point configuration splits 1 and 14. -/
theorem classify {owner : Fin 8 → Bool} {occupied colour : Occupancy}
    (h0 : owner 0 = false) (hother : ∃ r, owner r = true)
    (h : Geometry owner occupied colour)
    (hscore : 43 ≤ 2 * 15 + totalOpposite occupied) :
    chosenCount owner false = 1 ∧ chosenCount owner true = 14 := by
  rw [singleton_owner h0 hother h hscore]
  exact singleton_chosen_counts

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9NearFifteenOppositeEdge
