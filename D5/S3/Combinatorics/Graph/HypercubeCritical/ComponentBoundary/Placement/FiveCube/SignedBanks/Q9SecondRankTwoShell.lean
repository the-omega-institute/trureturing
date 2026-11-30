import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AffineFiveShell

/-! In the nine-bank plane model the local rows at banks 7, 13, and 14
force the second shell coordinate to vanish. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SecondRankTwoShell

open Finset
open Q9AffineFiveShell (centre validRow AdmissibleProjection AdmissibleCounts)
open private top present from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AffineFiveShell

local notation "𝔽₃" => ZMod 3

private def positive (f : Fin 5 → 𝔽₃) : ℕ := (univ.filter fun i => f i = 1).card
private def negative (f : Fin 5 → 𝔽₃) : ℕ := (univ.filter fun i => f i = 2).card

private def differenceSum (a b : ℕ) (z : 𝔽₃) : ℤ :=
  (5 - (a : ℤ) - b) * centre z + a * centre (z - 1) + b * centre (z - 2)

private def differenceCount (a b : ℕ) (z : 𝔽₃) : ℕ :=
  5 - (if z = 0 then 5 - a - b else if z = 1 then a else b)

/-- The row at transverse bank 7 on a free word of weight four. -/
def rowSeven (a b : ℕ) (x y : 𝔽₃) : Prop :=
  validRow (-(centre x + differenceSum a b x) +
      if y = -x ∧ x ≠ 0 then 3 * centre x else 0)
    (differenceCount a b x + present (y - x) + present y)

/-- The row at transverse bank 13 on a free word of weight four. -/
def rowThirteen (a b : ℕ) (x y : 𝔽₃) : Prop :=
  validRow (centre x + differenceSum a b x -
      if y = x ∧ x ≠ 0 then 3 * centre x else 0)
    (differenceCount a b x + present (y + x) + present y)

/-- The row at transverse bank 14 on a free word of weight four. -/
def rowFourteen (a b : ℕ) (x y : 𝔽₃) : Prop :=
  validRow (centre (top a b) + centre y + differenceSum a b y +
      if x = 0 then 3 * centre y else 0)
    (present (top a b) + differenceCount a b y + 2 * present y +
      present (y - x) + present (y + x))

private instance (a b : ℕ) (x y : 𝔽₃) : Decidable (rowSeven a b x y) :=
  inferInstanceAs (Decidable (validRow _ _))

private instance (a b : ℕ) (x y : 𝔽₃) : Decidable (rowThirteen a b x y) :=
  inferInstanceAs (Decidable (validRow _ _))

private instance (a b : ℕ) (x y : 𝔽₃) : Decidable (rowFourteen a b x y) :=
  inferInstanceAs (Decidable (validRow _ _))

private theorem support_count : ∀ f : Fin 5 → 𝔽₃,
    (univ.filter fun i => f i ≠ 0).card = positive f + negative f := by decide +kernel

private theorem guard : ∀ (a b : Fin 6) (x y : 𝔽₃),
    AdmissibleCounts a.val b.val → rowSeven a.val b.val x y → rowThirteen a.val b.val x y →
      (a.val + b.val = 3 → x = 0 → y = 0) ∧ (a.val + b.val = 4 → x ≠ 0 → y = 0) := by
  decide +kernel

private theorem degree_when_both_nonzero : ∀ x y : 𝔽₃, x ≠ 0 → y ≠ 0 →
    2 * present y + present (y - x) + present (y + x) = 3 := by decide +kernel

private theorem degree_when_x_zero : ∀ y : 𝔽₃, y ≠ 0 →
    2 * present y + present (y - 0) + present (y + 0) = 4 := by decide +kernel

private theorem bounded_three : ∀ y : Fin 5 → 𝔽₃,
    let a := positive y
    let b := negative y
    a + b ≤ 3 →
    (∀ i, y i ≠ 0 → validRow (centre (top a b) + centre (y i) + differenceSum a b (y i))
      (present (top a b) + differenceCount a b (y i) + 3)) →
    y = 0 := by
  decide +kernel

private theorem bounded_one : ∀ y : Fin 5 → 𝔽₃,
    positive y + negative y ≤ 1 →
    (∀ i, y i ≠ 0 → rowFourteen (positive y) (negative y) 0 (y i)) →
    y = 0 := by
  decide +kernel

open Classical in
/-- The isolated edge and the three additional rows cannot support both
coordinates of the second rank-two layout. -/
theorem second_coordinate_zero {x y : Fin 5 → 𝔽₃}
    (hx : AdmissibleProjection x)
    (h7 : ∀ i, rowSeven (positive x) (negative x) (x i) (y i))
    (h13 : ∀ i, rowThirteen (positive x) (negative x) (x i) (y i))
    (h14 : ∀ i, rowFourteen (positive y) (negative y) (x i) (y i)) :
    y = 0 := by
  let X := univ.filter fun i => x i ≠ 0
  let Y := univ.filter fun i => y i ≠ 0
  let a : Fin 6 := ⟨positive x, lt_of_le_of_lt
    (card_le_card (subset_univ _)) (by decide : (univ : Finset (Fin 5)).card < 6)⟩
  let b : Fin 6 := ⟨negative x, lt_of_le_of_lt
    (card_le_card (subset_univ _)) (by decide : (univ : Finset (Fin 5)).card < 6)⟩
  change AdmissibleCounts a.val b.val ∧ 0 < a.val + b.val at hx
  have hg (i : Fin 5) := guard a b (x i) (y i) hx.1 (h7 i) (h13 i)
  have hc : a.val + b.val = 3 ∨ a.val + b.val = 4 := by
    obtain ⟨hs, hn⟩ := hx
    rcases hs with hs | hs | hs | hs <;> omega
  rcases hc with hthree | hfour
  · have hyx : Y ⊆ X := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hi).2 ((hg i).1 hthree h)⟩
    have hY := card_le_card hyx
    change (univ.filter fun i => y i ≠ 0).card ≤ (univ.filter fun i => x i ≠ 0).card at hY
    rw [support_count, support_count] at hY
    apply bounded_three y (hY.trans (le_of_eq hthree))
    intro i hi
    have hxi : x i ≠ 0 := (mem_filter.mp (hyx (mem_filter.mpr ⟨mem_univ _, hi⟩))).2
    have hrow := h14 i
    unfold rowFourteen at hrow
    have hd := degree_when_both_nonzero (x i) (y i) hxi hi
    rw [if_neg hxi, add_zero] at hrow
    rw [← hd]
    simpa [add_assoc] using hrow
  · have hyx : Y ⊆ univ \ X := by
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_filter.mp hi).2
        ((hg i).2 hfour (mem_filter.mp h).2)⟩
    have hY := card_le_card hyx
    rw [card_sdiff_of_subset (subset_univ X)] at hY
    change (univ.filter fun i => y i ≠ 0).card ≤
      (univ : Finset (Fin 5)).card - (univ.filter fun i => x i ≠ 0).card at hY
    rw [support_count, support_count] at hY
    have h5 : (univ : Finset (Fin 5)).card = 5 := by decide
    rw [h5, show positive x + negative x = 4 from hfour] at hY
    apply bounded_one y (by exact hY)
    intro i hi
    have hxi : x i = 0 := by
      by_contra h
      exact hi ((hg i).2 hfour h)
    simpa only [hxi] using h14 i

#print axioms second_coordinate_zero

end Q9SecondRankTwoShell
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
