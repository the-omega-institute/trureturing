/- GID: D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maxima for four, five, and six shifts. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.IntervalCases

/-! # The mixed ternary additive-triple maximum for four, five, and six shifts

The proof of the sharp upper bound splits off an affine plane and uses the
subadditivity of the sharp deficit on residues modulo nine. Inside each plane,
the directional deficits count mixed rows and columns. The sharp examples are
row prefixes extended by one point, together with their complements.
For six shifts a third direction can require a cube. The plane case counts
omitted shifts, and the cube case uses the five-shift bound on its slices.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module

/-- The two sharp occupancy deficit rows, indexed modulo nine. -/
private def deficit (s : ℕ) (r : ZMod 9) : ℕ :=
  (if s = 4 then ![0, 3, 4, 3, 5, 5, 3, 4, 3] else
    ![0, 4, 6, 6, 8, 8, 6, 6, 4] : Fin 9 → ℕ) ⟨r.val, ZMod.val_lt r⟩

private theorem deficit_zero {s : ℕ} (hs : s = 4 ∨ s = 5) : deficit s 0 = 0 := by
  rcases hs with rfl | rfl <;> decide

private theorem deficit_subadditive {s : ℕ} (hs : s = 4 ∨ s = 5) (a b : ZMod 9) :
    deficit s (a + b) ≤ deficit s a + deficit s b := by
  rcases hs with rfl | rfl
  · exact (by decide +kernel : ∀ x y : ZMod 9, deficit 4 (x + y) ≤ deficit 4 x + deficit 4 y) a b
  · exact (by decide +kernel : ∀ x y : ZMod 9, deficit 5 (x + y) ≤ deficit 5 x + deficit 5 y) a b

private theorem deficit_sum_le {ι : Type*} {s : ℕ} (hs : s = 4 ∨ s = 5)
    (I : Finset ι) (m : ι → ℕ) :
    deficit s (↑(∑ i ∈ I, m i) : ZMod 9) ≤ ∑ i ∈ I, deficit s (m i : ZMod 9) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [deficit_zero hs]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add]
    exact (deficit_subadditive hs _ _).trans (Nat.add_le_add_left ih _)

/-- The number of points in `C` whose translate by `a` still lies in `C`. -/
private def shiftCount {G : Type*} [Add G] [DecidableEq G] (C : Finset G) (a : G) : ℕ :=
  (C.filter fun b => a + b ∈ C).card

@[simp] private theorem shiftCount_zero {G : Type*} [AddZeroClass G] [DecidableEq G]
    (C : Finset G) : shiftCount C 0 = C.card := by
  simp [shiftCount]

private theorem shiftCount_le_card {G : Type*} [Add G] [DecidableEq G]
    (C : Finset G) (a : G) : shiftCount C a ≤ C.card :=
  Finset.card_filter_le _ _

@[simp] private theorem shiftCount_neg {G : Type*} [AddGroup G] [DecidableEq G]
    (C : Finset G) (a : G) : shiftCount C (-a) = shiftCount C a := by
  unfold shiftCount
  refine Finset.card_nbij' (fun b => -a + b) (fun b => a + b) ?_ ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
    exact ⟨hb.2, by simpa using hb.1⟩
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
    exact ⟨hb.2, by simpa using hb.1⟩
  · intro b _
    simp
  · intro b _
    simp

/-- The number of ordered triples in `A × C × C` with first plus second equal to third. -/
private def shiftTripleCount {G : Type*} [Add G] [DecidableEq G] (A C : Finset G) : ℕ :=
  ((A ×ˢ C ×ˢ C).filter fun p => p.1 + p.2.1 = p.2.2).card

private theorem shiftTripleCount_eq_sum_shiftCount {G : Type*} [Add G] [DecidableEq G]
    (A C : Finset G) : shiftTripleCount A C = ∑ a ∈ A, shiftCount C a := by
  simp only [shiftTripleCount, shiftCount, Finset.card_filter, Finset.sum_product,
    Finset.sum_ite_eq]

private abbrev Plane := ZMod 3 × ZMod 3

private def firstShift : Plane := (1, 0)
private def secondShift : Plane := (0, 1)

/-- The paired shift counts, with the zero shift contributing `C.card`. -/
private def planeScore (s : ℕ) (C : Finset Plane) : ℕ :=
  C.card + 2 * shiftCount C firstShift + (s - 3) * shiftCount C secondShift


/-- The varying coordinate comes first in either orientation. -/
private def axisPoint (transpose : Bool) (x y : ZMod 3) : Plane :=
  if transpose then (y, x) else (x, y)

private def axisShift (transpose : Bool) : Plane :=
  if transpose then secondShift else firstShift

private def line (C : Finset Plane) (transpose : Bool) (y : ZMod 3) : Finset (ZMod 3) :=
  univ.filter fun x => axisPoint transpose x y ∈ C

private theorem mem_line (C : Finset Plane) (transpose : Bool) (x y : ZMod 3) :
    x ∈ line C transpose y ↔ axisPoint transpose x y ∈ C := by
  simp [line]

private theorem mem_line_transpose {C : Finset Plane} {transpose : Bool} {x y : ZMod 3}
    (h : x ∈ line C transpose y) : y ∈ line C (!transpose) x := by
  cases transpose <;> simpa [mem_line, axisPoint] using h

private theorem card_plane : Fintype.card Plane = 9 := by
  rw [Fintype.card_prod, ZMod.card]

private theorem line_card_le (C : Finset Plane) (transpose : Bool) (y : ZMod 3) :
    (line C transpose y).card ≤ 3 := by
  simpa [ZMod.card] using (line C transpose y).card_le_univ

private theorem card_eq_sum_lines (C : Finset Plane) (transpose : Bool) :
    C.card = ∑ y : ZMod 3, (line C transpose y).card := by
  let e : Plane ≃ Plane := if transpose then Equiv.refl _ else Equiv.prodComm _ _
  have he (x y : ZMod 3) : e (y, x) = axisPoint transpose x y := by
    cases transpose <;> rfl
  have hC : C = univ.filter (fun p => p ∈ C) := by ext; simp
  conv_lhs => rw [hC]
  simp only [line, Finset.card_filter]
  rw [← Equiv.sum_comp e (fun p => if p ∈ C then 1 else 0), ← Finset.univ_product_univ,
    Finset.sum_product]
  simp only [he]

private theorem shiftCount_eq_sum_lines (C : Finset Plane) (transpose : Bool) :
    shiftCount C (axisShift transpose) = ∑ y : ZMod 3, shiftCount (line C transpose y) 1 := by
  rw [shiftCount, card_eq_sum_lines _ transpose]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  ext x
  cases transpose <;> simp [mem_line, Finset.mem_filter, axisPoint, axisShift,
    firstShift, secondShift, add_comm]

private theorem ternary_univ : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide

private theorem ternary_sum (f : ZMod 3 → ℕ) :
    (∑ x : ZMod 3, f x) = f 0 + f 1 + f 2 := by
  rw [ternary_univ, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
    Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))), Finset.sum_singleton]
  omega

-- The three points on one line form a directed cycle. Each occupied pair contributes
-- one edge, giving 0, 0, 1, 3 edges at occupancies 0, 1, 2, 3 respectively.
private theorem line_shiftCount (L : Finset (ZMod 3)) : shiftCount L 1 = L.card.choose 2 := by
  have hne : ∀ x : ZMod 3, x ≠ 1 + x := by decide
  have horient : ∀ x y : ZMod 3, x ≠ y →
      (1 + x = y ∨ 1 + y = x) ∧ ¬ (1 + x = y ∧ 1 + y = x) := by decide
  rw [shiftCount, ← Finset.card_powersetCard]
  refine Finset.card_nbij (fun x => ({x, 1 + x} : Finset (ZMod 3))) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.insert_subset hx.1 (Finset.singleton_subset_iff.mpr hx.2),
      Finset.card_pair (hne x)⟩
  · intro x _ y _ h
    change ({x, 1 + x} : Finset (ZMod 3)) = {y, 1 + y} at h
    by_contra hxy
    have hx : x ∈ ({y, 1 + y} : Finset (ZMod 3)) := by
      rw [← h]
      exact Finset.mem_insert_self _ _
    have hy : y ∈ ({x, 1 + x} : Finset (ZMod 3)) := by
      rw [h]
      exact Finset.mem_insert_self _ _
    have hforward : y = 1 + x := by simpa [Ne.symm hxy] using hy
    have hbackward : x = 1 + y := by simpa [hxy] using hx
    exact (horient x y hxy).2 ⟨hforward.symm, hbackward.symm⟩
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS.2
    have hx : x ∈ L := hS.1 (Finset.mem_insert_self _ _)
    have hy : y ∈ L := hS.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rcases (horient x y hxy).1 with h | h
    · exact ⟨x, Finset.mem_filter.mpr ⟨hx, by rwa [h]⟩, by simp only [h]⟩
    · exact ⟨y, Finset.mem_filter.mpr ⟨hy, by rwa [h]⟩, by
        simpa only [h] using Finset.pair_comm y x⟩

private theorem axis_shiftCount (C : Finset Plane) (transpose : Bool) :
    shiftCount C (axisShift transpose) =
      ∑ y : ZMod 3, (line C transpose y).card.choose 2 := by
  simp only [shiftCount_eq_sum_lines, line_shiftCount]

private def mixedLine (k : ℕ) : ℕ :=
  if 0 < k ∧ k < 3 then 1 else 0

private def axisDeficit (C : Finset Plane) (transpose : Bool) : ℕ :=
  ∑ y : ZMod 3, mixedLine (line C transpose y).card

private theorem lineEdges_add_mixedLine {k : ℕ} (hk : k ≤ 3) :
    k.choose 2 + mixedLine k = k := by
  interval_cases k <;> decide

private theorem axis_count_add_deficit (C : Finset Plane) (transpose : Bool) :
    shiftCount C (axisShift transpose) + axisDeficit C transpose = C.card := by
  rw [axis_shiftCount, axisDeficit, ← Finset.sum_add_distrib, card_eq_sum_lines C transpose]
  exact Finset.sum_congr rfl fun y _ => lineEdges_add_mixedLine (line_card_le C transpose y)

private theorem axisDeficit_complement (C : Finset Plane) (transpose : Bool) :
    axisDeficit (univ \ C) transpose = axisDeficit C transpose := by
  unfold axisDeficit
  apply Finset.sum_congr rfl
  intro y _
  have hline : line (univ \ C) transpose y = univ \ line C transpose y := by
    ext x
    simp [mem_line]
  rw [hline, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  have hk := line_card_le C transpose y
  generalize (line C transpose y).card = k at hk ⊢
  interval_cases k <;> decide

private theorem planeScore_add_axisDeficits {s : ℕ} (hs : s = 4 ∨ s = 5) (C : Finset Plane) :
    planeScore s C + (2 * axisDeficit C false + (s - 3) * axisDeficit C true) =
      s * C.card := by
  have h₁ := axis_count_add_deficit C false
  have h₂ := axis_count_add_deficit C true
  change shiftCount C firstShift + _ = _ at h₁
  change shiftCount C secondShift + _ = _ at h₂
  rcases hs with rfl | rfl <;> unfold planeScore <;> omega

private theorem deficit_complement {s : ℕ} (hs : s = 4 ∨ s = 5) {m : ℕ} (hm : m ≤ 9) :
    deficit s ((9 - m : ℕ) : ZMod 9) = deficit s (m : ZMod 9) := by
  rcases hs with rfl | rfl <;> interval_cases m <;> decide

private def occupiedLines (C : Finset Plane) (transpose : Bool) : Finset (ZMod 3) :=
  univ.filter fun y => (line C transpose y).Nonempty

private theorem line_subset_occupiedLines (C : Finset Plane) (transpose : Bool) (y : ZMod 3) :
    line C transpose y ⊆ occupiedLines C (!transpose) := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, mem_line_transpose hx⟩⟩

-- Every occupied line uses one point, and a given line uses its remaining points as well.
private theorem line_card_add_occupied_le (C : Finset Plane) (transpose : Bool) (y : ZMod 3) :
    (line C transpose y).card - 1 + (occupiedLines C transpose).card ≤ C.card := by
  have hsum : (∑ z : ZMod 3, if z = y then (line C transpose z).card - 1 else 0) =
      (line C transpose y).card - 1 := by simp
  rw [← hsum, occupiedLines, Finset.card_filter, ← Finset.sum_add_distrib,
    card_eq_sum_lines C transpose]
  apply Finset.sum_le_sum
  intro z _
  by_cases h : (line C transpose z).Nonempty
  · by_cases hz : z = y
    · subst z
      simp [h]
    · simp [hz, h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem axis_count_add_occupied (C : Finset Plane) (transpose : Bool)
    (h : ∀ y, (line C transpose y).card ≤ 2) :
    shiftCount C (axisShift transpose) + (occupiedLines C transpose).card = C.card := by
  rw [axis_shiftCount, occupiedLines, Finset.card_filter, ← Finset.sum_add_distrib,
    card_eq_sum_lines C transpose]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← Finset.card_pos]
  have hk := h y
  generalize (line C transpose y).card = k at hk ⊢
  interval_cases k <;> decide

private theorem twice_axis_count_le (C : Finset Plane) (transpose : Bool)
    (h : ∀ y, (line C transpose y).card ≤ 2) :
    2 * shiftCount C (axisShift transpose) ≤ C.card := by
  rw [axis_shiftCount, Finset.mul_sum, card_eq_sum_lines C transpose]
  apply Finset.sum_le_sum
  intro y _
  have hk := h y
  generalize (line C transpose y).card = k at hk ⊢
  interval_cases k <;> decide

private theorem axis_count_eq_three_of_full (C : Finset Plane) (transpose : Bool) (y : ZMod 3)
    (hm : C.card ≤ 4) (hy : (line C transpose y).card = 3) :
    shiftCount C (axisShift transpose) = 3 := by
  have hrest : ∑ z ∈ univ.erase y, (line C transpose z).card ≤ 1 := by
    have hsum := Finset.sum_erase_add (univ : Finset (ZMod 3))
      (fun z => (line C transpose z).card) (Finset.mem_univ y)
    rw [← card_eq_sum_lines C transpose, hy] at hsum
    omega
  rw [axis_shiftCount, ← Finset.sum_erase_add _ _ (Finset.mem_univ y), hy]
  have hzero : ∑ z ∈ univ.erase y, (line C transpose z).card.choose 2 = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have hz' := (Finset.single_le_sum (f := fun i => (line C transpose i).card)
      (fun i _ => Nat.zero_le _) hz).trans hrest
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hzero]
  rfl

private theorem opposite_count_of_line (C : Finset Plane) (transpose : Bool) (y : ZMod 3)
    (hm : C.card ≤ (line C transpose y).card + 1) :
    shiftCount C (axisShift (!transpose)) + (line C transpose y).card ≤ C.card ∧
      C.card ≤ shiftCount C (axisShift (!transpose)) + 3 := by
  have hoccupied := Finset.card_le_card (line_subset_occupiedLines C transpose y)
  have hsmall z : (line C (!transpose) z).card ≤ 2 := by
    have hz := line_card_add_occupied_le C (!transpose) z
    omega
  have hsum := axis_count_add_occupied C (!transpose) hsmall
  have hle : (occupiedLines C (!transpose)).card ≤ 3 := by
    simpa [ZMod.card] using (occupiedLines C (!transpose)).card_le_univ
  omega

private theorem one_axis_count_zero (C : Finset Plane) (hm : C.card ≤ 2) :
    shiftCount C firstShift = 0 ∨ shiftCount C secondShift = 0 := by
  by_cases h : ∃ y, 2 ≤ (line C false y).card
  · obtain ⟨y, hy⟩ := h
    have hcross := (opposite_count_of_line C false y (by omega)).1
    right
    change shiftCount C secondShift + _ ≤ _ at hcross
    omega
  · left
    change shiftCount C (axisShift false) = 0
    rw [axis_shiftCount]
    apply Finset.sum_eq_zero
    intro y _
    have hy : ¬ 2 ≤ (line C false y).card := fun hy => h ⟨y, hy⟩
    exact Nat.choose_eq_zero_of_lt (by omega)

private theorem small_plane_cases (C : Finset Plane) (hm : C.card ≤ 4) :
    (2 * shiftCount C firstShift ≤ C.card ∧ 2 * shiftCount C secondShift ≤ C.card) ∨
    (shiftCount C firstShift = 3 ∧ shiftCount C secondShift + 3 = C.card) ∨
    (shiftCount C firstShift + 3 = C.card ∧ shiftCount C secondShift = 3) := by
  by_cases h₁ : ∃ y, (line C false y).card = 3
  · obtain ⟨y, hy⟩ := h₁
    have hcross := opposite_count_of_line C false y (by omega)
    rw [hy] at hcross
    exact Or.inr (Or.inl ⟨axis_count_eq_three_of_full C false y hm hy, le_antisymm hcross.1 hcross.2⟩)
  by_cases h₂ : ∃ y, (line C true y).card = 3
  · obtain ⟨y, hy⟩ := h₂
    have hcross := opposite_count_of_line C true y (by omega)
    rw [hy] at hcross
    exact Or.inr (Or.inr ⟨le_antisymm hcross.1 hcross.2, axis_count_eq_three_of_full C true y hm hy⟩)
  have small (transpose : Bool) (h : ¬ ∃ y, (line C transpose y).card = 3) (y : ZMod 3) :
      (line C transpose y).card ≤ 2 := by
    have hy := line_card_le C transpose y
    have hne : (line C transpose y).card ≠ 3 := fun he => h ⟨y, he⟩
    omega
  exact Or.inl ⟨twice_axis_count_le C false (small false h₁),
    twice_axis_count_le C true (small true h₂)⟩

-- Only scalar arithmetic remains once the line counts satisfy the occupancy bounds.
private theorem small_score_arithmetic {s m a b : ℕ} (hs : s = 4 ∨ s = 5) (hm : m ≤ 4)
    (htiny : m ≤ 2 → a = 0 ∨ b = 0)
    (hcounts : (2 * a ≤ m ∧ 2 * b ≤ m) ∨
      (a = 3 ∧ b + 3 = m) ∨ (a + 3 = m ∧ b = 3)) :
    m + 2 * a + (s - 3) * b + deficit s (m : ZMod 9) ≤ s * m := by
  rcases hs with rfl | rfl <;> interval_cases m
  all_goals
    conv_lhs =>
      arg 2
      cbv
    simp only [Nat.reduceSub]
    omega

private theorem planeScore_add_deficit_le {s : ℕ} (hs : s = 4 ∨ s = 5) (C : Finset Plane) :
    planeScore s C + deficit s (C.card : ZMod 9) ≤ s * C.card := by
  have small (S : Finset Plane) (hm : S.card ≤ 4) :
      deficit s (S.card : ZMod 9) ≤ 2 * axisDeficit S false + (s - 3) * axisDeficit S true := by
    have h := small_score_arithmetic hs hm (one_axis_count_zero S) (small_plane_cases S hm)
    change planeScore s S + deficit s (S.card : ZMod 9) ≤ s * S.card at h
    have he := planeScore_add_axisDeficits hs S
    omega
  have hbound : deficit s (C.card : ZMod 9) ≤
      2 * axisDeficit C false + (s - 3) * axisDeficit C true := by
    by_cases hm : C.card ≤ 4
    · exact small C hm
    · have hcard : (univ \ C).card = 9 - C.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_plane]
      have hle : C.card ≤ 9 := by simpa [card_plane] using C.card_le_univ
      have h := small (univ \ C) (by omega)
      rwa [hcard, deficit_complement hs hle, axisDeficit_complement, axisDeficit_complement] at h
  exact (Nat.add_le_add_left hbound _).trans_eq (planeScore_add_axisDeficits hs C)

private theorem sum_planeScore_add_deficit_le {ι : Type*} {s : ℕ} (hs : s = 4 ∨ s = 5)
    (I : Finset ι) (C : ι → Finset Plane) :
    (∑ i ∈ I, planeScore s (C i)) + deficit s (↑(∑ i ∈ I, (C i).card) : ZMod 9) ≤
      s * ∑ i ∈ I, (C i).card := by
  calc
    _ ≤ ∑ i ∈ I, (planeScore s (C i) + deficit s ((C i).card : ZMod 9)) := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add_left (deficit_sum_le hs I fun i => (C i).card) _
    _ ≤ ∑ i ∈ I, s * (C i).card :=
      Finset.sum_le_sum fun i _ => planeScore_add_deficit_le hs (C i)
    _ = _ := (Finset.mul_sum ..).symm

/-- Zero, both first-axis shifts and one or both second-axis shifts. -/
private def planeShifts (s : ℕ) : Finset Plane :=
  if s = 4 then {0, firstShift, -firstShift, secondShift}
  else {0, firstShift, -firstShift, secondShift, -secondShift}

private theorem card_planeShifts {s : ℕ} (hs : s = 4 ∨ s = 5) :
    (planeShifts s).card = s := by
  rcases hs with rfl | rfl <;> decide

private theorem shiftTripleCount_planeShifts {s : ℕ} (hs : s = 4 ∨ s = 5)
    (C : Finset Plane) : shiftTripleCount (planeShifts s) C = planeScore s C := by
  rw [shiftTripleCount_eq_sum_shiftCount, planeShifts]
  rcases hs with rfl | rfl
  · rw [ite_eq_left rfl,
      Finset.sum_insert (by decide : (0 : Plane) ∉ {firstShift, -firstShift, secondShift}),
      Finset.sum_insert (by decide : firstShift ∉ {-firstShift, secondShift}),
      Finset.sum_insert (by decide : -firstShift ∉ {secondShift})]
    simp only [Finset.sum_singleton, shiftCount_zero, shiftCount_neg, planeScore]
    omega
  · rw [ite_eq_right (by decide : (5 : ℕ) ≠ 4),
      Finset.sum_insert (by decide :
        (0 : Plane) ∉ {firstShift, -firstShift, secondShift, -secondShift}),
      Finset.sum_insert (by decide : firstShift ∉ {-firstShift, secondShift, -secondShift}),
      Finset.sum_insert (by decide : -firstShift ∉ {secondShift, -secondShift}),
      Finset.sum_insert (by decide : secondShift ∉ {-secondShift})]
    simp only [Finset.sum_singleton, shiftCount_zero, shiftCount_neg, planeScore]
    omega
/-- An initial segment of the first row, extended to the next row at size four. -/
private def smallPlaneWitness (m : ℕ) : Finset Plane :=
  (univ.filter (fun x : ZMod 3 => x.val < m)) ×ˢ {(0 : ZMod 3)} ∪
    (if 3 < m then {(0, 1)} else ∅)

private theorem mem_smallPlaneWitness (m : ℕ) (x y : ZMod 3) :
    (x, y) ∈ smallPlaneWitness m ↔ (x.val < m ∧ y = 0) ∨ (3 < m ∧ x = 0 ∧ y = 1) := by
  by_cases h : 3 < m <;> simp [smallPlaneWitness, h, eq_comm, or_comm]

private theorem smallWitness_line_card (m : ℕ) (transpose : Bool) (y : ZMod 3) :
    (line (smallPlaneWitness m) transpose y).card =
      ∑ x : ZMod 3, if let p := axisPoint transpose x y
        (p.1.val < m ∧ p.2 = 0) ∨ (3 < m ∧ p.1 = 0 ∧ p.2 = 1) then 1 else 0 := by
  rw [line, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases transpose <;> simp [axisPoint, mem_smallPlaneWitness]

private theorem smallWitness_rows {m : ℕ} (hm : m ≤ 4) :
    (line (smallPlaneWitness m) false 0).card = min m 3 ∧
      (line (smallPlaneWitness m) false 1).card = m - 3 ∧
      (line (smallPlaneWitness m) false 2).card = 0 := by
  simp only [smallWitness_line_card, ternary_sum, axisPoint, Bool.false_eq_true, ite_false]
  interval_cases m <;> decide

private theorem smallWitness_columns {m : ℕ} (hm : m ≤ 4) :
    (line (smallPlaneWitness m) true 0).card = (if 0 < m then 1 else 0) + (m - 3) ∧
      (line (smallPlaneWitness m) true 1).card = (if 1 < m then 1 else 0) ∧
      (line (smallPlaneWitness m) true 2).card = (if 2 < m then 1 else 0) := by
  simp only [smallWitness_line_card, ternary_sum, axisPoint, ite_true]
  interval_cases m <;> decide

private theorem card_smallPlaneWitness {m : ℕ} (hm : m ≤ 4) :
    (smallPlaneWitness m).card = m := by
  rw [card_eq_sum_lines _ false, ternary_sum]
  obtain ⟨h₀, h₁, h₂⟩ := smallWitness_rows hm
  rw [h₀, h₁, h₂]
  omega

/-- An initial segment for small occupancies and its complement for large ones. -/
private def planeWitness (m : Fin 10) : Finset Plane :=
  if m.val ≤ 4 then smallPlaneWitness m.val else univ \ smallPlaneWitness (9 - m.val)

private theorem card_planeWitness (m : Fin 10) : (planeWitness m).card = m.val := by
  have hm : m.val ≤ 9 := by omega
  unfold planeWitness
  split_ifs with h
  · exact card_smallPlaneWitness h
  · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_plane,
      card_smallPlaneWitness (by omega : 9 - m.val ≤ 4)]
    omega

private theorem smallWitness_deficit {s m : ℕ} (hs : s = 4 ∨ s = 5) (hm : m ≤ 4) :
    2 * axisDeficit (smallPlaneWitness m) false + (s - 3) * axisDeficit (smallPlaneWitness m) true =
      deficit s (m : ZMod 9) := by
  obtain ⟨hr₀, hr₁, hr₂⟩ := smallWitness_rows hm
  obtain ⟨hc₀, hc₁, hc₂⟩ := smallWitness_columns hm
  simp only [axisDeficit, ternary_sum, hr₀, hr₁, hr₂, hc₀, hc₁, hc₂]
  rcases hs with rfl | rfl <;> interval_cases m <;> decide

private theorem planeScore_witness {s : ℕ} (hs : s = 4 ∨ s = 5) (m : Fin 10) :
    planeScore s (planeWitness m) + deficit s (m.val : ZMod 9) = s * m.val := by
  have he := planeScore_add_axisDeficits hs (planeWitness m)
  rw [card_planeWitness] at he
  have hd : 2 * axisDeficit (planeWitness m) false + (s - 3) * axisDeficit (planeWitness m) true =
      deficit s (m.val : ZMod 9) := by
    have hm : m.val ≤ 9 := by omega
    unfold planeWitness
    split_ifs with h
    · exact smallWitness_deficit hs h
    · rw [axisDeficit_complement, axisDeficit_complement,
        smallWitness_deficit hs (by omega : 9 - m.val ≤ 4), deficit_complement hs hm]
  rwa [hd] at he
section Selection

variable {n : ℕ}

private theorem shiftCount_le_zero (B : Finset (Fin n → ZMod 3)) (a : Fin n → ZMod 3) :
    shiftCount B a ≤ shiftCount B 0 := by
  rw [shiftCount_zero]
  exact shiftCount_le_card B a

private theorem linearIndependent_of_ne_zero_of_ne_of_ne_neg
    {u v : Fin n → ZMod 3} (hu : u ≠ 0) (hv : v ≠ 0)
    (hvu : v ≠ u) (hvneg : v ≠ -u) :
    LinearIndependent (ZMod 3) ![u, v] := by
  apply (LinearIndependent.pair_iff' (K := ZMod 3) hu).2
  intro c
  have hcases : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = -1 := by decide
  rcases hcases c with rfl | rfl | rfl
  · simpa only [zero_smul] using hv.symm
  · simpa only [one_smul] using hvu.symm
  · simpa only [neg_smul, one_smul] using hvneg.symm

private theorem nonzero_ne_neg {a : Fin n → ZMod 3} (ha : a ≠ 0) : a ≠ -a := by
  intro h
  apply ha
  funext i
  exact (by decide : ∀ x : ZMod 3, x = -x → x = 0) (a i) (congrFun h i)

/-- Choose the highest scoring nonzero shift, then the highest scoring shift
outside the span of the first. -/
private theorem select_two_directions (A B : Finset (Fin n → ZMod 3))
    (hnonzero : (A.erase 0).Nonempty) (hA : 3 < A.card) :
    ∃ u ∈ A.erase 0,
      (∀ a ∈ A.erase 0, shiftCount B a ≤ shiftCount B u) ∧
      ∃ v ∈ A \ ({0, u, -u} : Finset (Fin n → ZMod 3)),
        ∀ a ∈ A \ ({0, u, -u} : Finset (Fin n → ZMod 3)), shiftCount B a ≤ shiftCount B v := by
  classical
  obtain ⟨u, hu, hu_max⟩ := (A.erase 0).exists_max_image (shiftCount B) hnonzero
  let E : Finset (Fin n → ZMod 3) := {0, u, -u}
  have hE : E.card ≤ 3 := Finset.card_le_three
  have hrest : (A \ E).Nonempty := Finset.sdiff_nonempty_of_card_lt_card (hE.trans_lt hA)
  obtain ⟨v, hv, hv_max⟩ := (A \ E).exists_max_image (shiftCount B) hrest
  exact ⟨u, hu, hu_max, v, hv, hv_max⟩

/-- Charge the threshold to every shift and bound the excess by the exceptional set. -/
private theorem sum_scores_le_of_threshold {α : Type*}
    (A E : Finset α) (score : α → ℕ) (threshold : ℕ)
    (h : ∀ a ∈ A, a ∉ E → score a ≤ threshold) :
    (∑ a ∈ A, score a) ≤ A.card * threshold + ∑ a ∈ E, (score a - threshold) := by
  classical
  have hexcess : (∑ a ∈ A, (score a - threshold)) ≤ ∑ a ∈ E, (score a - threshold) := by
    calc
      (∑ a ∈ A, (score a - threshold)) = ∑ a ∈ A ∩ E, (score a - threshold) := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro a ha ha_inter
        have haE : a ∉ E := fun he => ha_inter (Finset.mem_inter.mpr ⟨ha, he⟩)
        exact Nat.sub_eq_zero_of_le (h a ha haE)
      _ ≤ _ := Finset.sum_le_sum_of_subset Finset.inter_subset_right
  calc
    (∑ a ∈ A, score a) ≤ ∑ a ∈ A, (threshold + (score a - threshold)) :=
      Finset.sum_le_sum (fun a _ => by omega)
    _ = A.card * threshold + ∑ a ∈ A, (score a - threshold) := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)]
    _ ≤ _ := Nat.add_le_add_left hexcess _

/-- Choose a best nonzero shift in `A`, then a best shift outside its direction and zero. -/
private theorem exists_independent_shiftCount_bound
    (A B : Finset (Fin n → ZMod 3)) (hA : 3 < A.card) :
    ∃ u ∈ A, ∃ v ∈ A, LinearIndependent (ZMod 3) ![u, v] ∧
      (∑ a ∈ A, shiftCount B a) ≤
        shiftCount B 0 + 2 * shiftCount B u + (A.card - 3) * shiftCount B v := by
  classical
  let score := shiftCount B
  have hnonzero : (A.erase 0).Nonempty := by
    rw [Finset.erase_eq]
    apply Finset.sdiff_nonempty_of_card_lt_card
    simp
    omega
  obtain ⟨u, hu, hu_max, v, hv, hv_max⟩ := select_two_directions A B hnonzero hA
  obtain ⟨hu0, huA⟩ := Finset.mem_erase.mp hu
  let E : Finset (Fin n → ZMod 3) := {0, u, -u}
  obtain ⟨hvA, hvE⟩ := Finset.mem_sdiff.mp hv
  have hv0 : v ≠ 0 := fun h => hvE (by simp [h])
  have hvu : v ≠ u := fun h => hvE (by simp [h])
  have hvneg : v ≠ -u := fun h => hvE (by simp [h])
  have hv_le_u : score v ≤ score u := hu_max v (Finset.mem_erase.mpr ⟨hv0, hvA⟩)
  have hv_le_zero : score v ≤ score 0 := shiftCount_le_zero B v
  have hu_neg : u ≠ -u := nonzero_ne_neg hu0
  have hzero_not_mem : (0 : Fin n → ZMod 3) ∉ ({u, -u} : Finset _) := by
    simp [hu0, Ne.symm hu0]
  have hu_not_mem : u ∉ ({-u} : Finset _) := by
    simp [hu_neg]
  refine ⟨u, huA, v, hvA, linearIndependent_of_ne_zero_of_ne_of_ne_neg hu0 hv0 hvu hvneg, ?_⟩
  change (∑ a ∈ A, score a) ≤ score 0 + 2 * score u + (A.card - 3) * score v
  -- Above the runner-up score, only the three exceptional shifts can contribute.
  have hexcess :
      (∑ a ∈ A, (score a - score v)) ≤
        (score 0 - score v) + 2 * (score u - score v) := by
    calc
      (∑ a ∈ A, (score a - score v)) =
          ∑ a ∈ A ∩ E, (score a - score v) := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro a ha ha_inter
        have haE : a ∉ E := fun h => ha_inter (Finset.mem_inter.mpr ⟨ha, h⟩)
        exact Nat.sub_eq_zero_of_le (hv_max a (Finset.mem_sdiff.mpr ⟨ha, haE⟩))
      _ ≤ ∑ a ∈ E, (score a - score v) :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_right
      _ = (score 0 - score v) + 2 * (score u - score v) := by
        unfold E
        rw [Finset.sum_insert hzero_not_mem, Finset.sum_insert hu_not_mem,
          Finset.sum_singleton]
        dsimp [score]
        rw [shiftCount_neg, two_mul]
  have hcard : A.card = (A.card - 3) + 3 := by omega
  calc
    (∑ a ∈ A, score a) ≤ ∑ a ∈ A, (score v + (score a - score v)) := by
      exact Finset.sum_le_sum (fun a _ => by omega)
    _ = A.card * score v + ∑ a ∈ A, (score a - score v) := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)]
    _ ≤ A.card * score v + ((score 0 - score v) + 2 * (score u - score v)) :=
      Nat.add_le_add_left hexcess _
    _ = score 0 + 2 * score u + (A.card - 3) * score v := by
      conv_lhs => rw [hcard, Nat.add_mul]
      omega

end Selection

private abbrev F := ZMod 3
private abbrev Ambient (n : ℕ) := Fin n → F

/-- Split off the plane spanned by two independent shifts. -/
private theorem exists_plane_complement {n : ℕ} (u v : Ambient n)
    (huv : LinearIndependent F ![u, v]) :
    ∃ (W : Submodule F (Ambient n)) (e : Ambient n ≃ₗ[F] Plane × W),
      IsCompl (Submodule.span F (Set.range ![u, v])) W ∧
        e u = ((1, 0), 0) ∧ e v = ((0, 1), 0) := by
  let P := Submodule.span F (Set.range ![u, v])
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl P
  let b : Basis (Fin 2) F P := Basis.span huv
  let f := b.equiv (Basis.finTwoProd F) (Equiv.refl (Fin 2))
  let e := (Submodule.prodEquivOfIsCompl P W hW).symm.trans
    (f.prodCongr (LinearEquiv.refl F W))
  refine ⟨W, e, hW, ?_, ?_⟩
  · have hu : (b 0 : Ambient n) = u := by
      change (Basis.span huv 0 : Ambient n) = u
      rw [Basis.coe_span_apply]
      rfl
    rw [← hu]
    simp [e, f]
  · have hv : (b 1 : Ambient n) = v := by
      change (Basis.span huv 1 : Ambient n) = v
      rw [Basis.coe_span_apply]
      rfl
    rw [← hv]
    simp [e, f]

/-- The complementary submodule has dimension `n - 2`. -/
private theorem exists_plane_coordinates {n : ℕ} (u v : Ambient n)
    (huv : LinearIndependent F ![u, v]) :
    ∃ e : Ambient n ≃ₗ[F] Plane × Ambient (n - 2),
      e u = ((1, 0), 0) ∧ e v = ((0, 1), 0) := by
  obtain ⟨W, e, _, hu, hv⟩ := exists_plane_complement u v huv
  have hd := e.finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_prod,
    CommSemiring.finrank_self] at hd
  have hW : Module.finrank F W = n - 2 := by omega
  let b := Module.finBasisOfFinrankEq F W hW
  let f := b.equivFun
  refine ⟨e.trans ((LinearEquiv.refl F Plane).prodCongr f), ?_, ?_⟩
  · simp [hu]
  · simp [hv]

section ProductFibers

variable {M P C : Type*} [AddCommGroup M] [AddCommGroup P] [Fintype P] [AddCommGroup C]
variable [DecidableEq P]

/-- Pull a fiber back to the common first factor. -/
private noncomputable def productFiber (e : M ≃+ P × C) (B : Finset M) (c : C) :
    Finset P := by
  classical
  exact univ.filter fun p => e.symm (p, c) ∈ B

omit [DecidableEq P] in
@[simp] private theorem mem_productFiber (e : M ≃+ P × C) (B : Finset M)
    (c : C) (p : P) :
    p ∈ productFiber e B c ↔ e.symm (p, c) ∈ B := by
  classical
  simp [productFiber]

omit [DecidableEq P] in
private theorem card_productFiber_eq [DecidableEq C] (e : M ≃+ P × C) (B : Finset M) (c : C) :
    (productFiber e B c).card =
      (B.filter fun x => (e x).2 = c).card := by
  classical
  apply Finset.card_bij (fun p _ => e.symm (p, c))
  · intro p hp
    simp [(mem_productFiber e B c p).mp hp]
  · intro p _ q _ h
    exact congrArg Prod.fst (e.symm.injective h)
  · intro x hx
    obtain ⟨hB, hc⟩ := Finset.mem_filter.mp hx
    have h : ((e x).1, c) = e x := Prod.ext rfl hc.symm
    refine ⟨(e x).1, (mem_productFiber e B c _).mpr ?_, ?_⟩
    · simpa [h] using hB
    · simp [h]

omit [DecidableEq P] in
private theorem card_eq_sum_productFibers [Fintype C] (e : M ≃+ P × C) (B : Finset M) :
    B.card = ∑ c : C, (productFiber e B c).card := by
  classical
  simp_rw [card_productFiber_eq]
  apply Finset.card_eq_sum_card_fiberwise
  intro x hx
  exact Finset.mem_univ _

private theorem productFiber_filter_shift [DecidableEq M] (e : M ≃+ P × C)
    (B : Finset M) (a : M) (d : P) (ha : e a = (d, 0)) (c : C) :
    productFiber e (B.filter fun b => a + b ∈ B) c =
      (productFiber e B c).filter (fun p => d + p ∈ productFiber e B c) := by
  classical
  ext p
  have h : e.symm (d + p, c) = a + e.symm (p, c) := by
    apply e.injective
    simp [ha]
  simp [h]

private theorem shiftCount_eq_sum_productFibers [DecidableEq M] [Fintype C]
    (e : M ≃+ P × C) (B : Finset M) (a : M) (d : P) (ha : e a = (d, 0)) :
    shiftCount B a = ∑ c : C, shiftCount (productFiber e B c) d := by
  unfold shiftCount
  rw [card_eq_sum_productFibers e]
  simp_rw [productFiber_filter_shift e B a d ha]

end ProductFibers

section Fibers

variable {M C : Type*} [AddCommGroup M] [AddCommGroup C]

/-- Pull a fiber back to the common nine-point plane. -/
private noncomputable def planeFiber (e : M ≃+ Plane × C) (B : Finset M) (c : C) :
    Finset Plane := by
  classical
  exact univ.filter fun p => e.symm (p, c) ∈ B

@[simp] private theorem mem_planeFiber (e : M ≃+ Plane × C) (B : Finset M)
    (c : C) (p : Plane) :
    p ∈ planeFiber e B c ↔ e.symm (p, c) ∈ B := by
  classical
  simp [planeFiber]

private theorem card_fiber_eq [DecidableEq C] (e : M ≃+ Plane × C) (B : Finset M) (c : C) :
    (planeFiber e B c).card =
      (B.filter fun x => (e x).2 = c).card :=
  card_productFiber_eq e B c

private theorem card_eq_sum_fibers [Fintype C] (e : M ≃+ Plane × C) (B : Finset M) :
    B.card = ∑ c : C, (planeFiber e B c).card := by
  classical
  simp_rw [card_fiber_eq]
  apply Finset.card_eq_sum_card_fiberwise
  intro x hx
  exact Finset.mem_univ _

private theorem planeFiber_filter_shift [DecidableEq M] (e : M ≃+ Plane × C)
    (B : Finset M) (a : M) (d : Plane) (ha : e a = (d, 0)) (c : C) :
    planeFiber e (B.filter fun b => a + b ∈ B) c =
      (planeFiber e B c).filter (fun p => d + p ∈ planeFiber e B c) :=
  productFiber_filter_shift e B a d ha c

private theorem shiftCount_eq_sum_planeFibers [DecidableEq M] [Fintype C]
    (e : M ≃+ Plane × C) (B : Finset M) (a : M) (d : Plane) (ha : e a = (d, 0)) :
    shiftCount B a = ∑ c : C, shiftCount (planeFiber e B c) d := by
  unfold shiftCount
  rw [card_eq_sum_fibers e]
  simp_rw [planeFiber_filter_shift e B a d ha]

end Fibers

private theorem weighted_shiftCount_eq_sum_planeFibers {M C : Type*}
    [AddCommGroup M] [AddCommGroup C] [DecidableEq M] [Fintype C]
    (e : M ≃+ Plane × C) (B : Finset M) (u v : M) (s : ℕ)
    (hu : e u = (firstShift, 0)) (hv : e v = (secondShift, 0)) :
    shiftCount B 0 + 2 * shiftCount B u + (s - 3) * shiftCount B v =
      ∑ c : C, planeScore s (planeFiber e B c) := by
  rw [shiftCount_zero, card_eq_sum_fibers e B,
    shiftCount_eq_sum_planeFibers e B u _ hu, shiftCount_eq_sum_planeFibers e B v _ hv,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rfl

private theorem orderedTriples_add_deficit_le {n s : ℕ} (hs : s = 4 ∨ s = 5)
    (A B : Finset (Ambient n)) (hA : A.card = s) :
    shiftTripleCount A B + deficit s (B.card : ZMod 9) ≤ s * B.card := by
  obtain ⟨u, _, v, _, huv, hselect⟩ :=
    exists_independent_shiftCount_bound A B (by omega)
  rw [hA] at hselect
  obtain ⟨e, hu, hv⟩ := exists_plane_coordinates u v huv
  rw [shiftTripleCount_eq_sum_shiftCount]
  refine (Nat.add_le_add_right hselect _).trans ?_
  rw [weighted_shiftCount_eq_sum_planeFibers e.toAddEquiv B u v s hu hv,
    card_eq_sum_fibers e.toAddEquiv B]
  exact sum_planeScore_add_deficit_le hs univ (planeFiber e.toAddEquiv B)

section Attainment

variable {M C : Type*} [AddCommGroup M] [AddCommGroup C] [Fintype M]

/-- Assemble a set with any prescribed plane fibers. -/
private noncomputable def assemblePlanes (e : M ≃+ Plane × C)
    (S : C → Finset Plane) : Finset M :=
  univ.filter fun x => (e x).1 ∈ S (e x).2

@[simp] private theorem planeFiber_assemblePlanes (e : M ≃+ Plane × C)
    (S : C → Finset Plane) (c : C) :
    planeFiber e (assemblePlanes e S) c = S c := by
  classical
  ext p
  simp [assemblePlanes]

variable [Fintype C]

omit [AddCommGroup C] in
private theorem sum_full_residue [DecidableEq C] (T : Finset C) (z : C) (hz : z ∉ T)
    (R : Finset Plane) (w : Finset Plane → ℕ) (hw : w ∅ = 0) :
    (∑ c : C, w (if c ∈ T then univ else if c = z then R else ∅)) =
      T.card * w univ + w R := by
  classical
  calc
    _ = ∑ c : C, ((if c ∈ T then w univ else 0) + (if c = z then w R else 0)) := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c ∈ T
      · have hne : c ≠ z := fun h => hz (h ▸ hc)
        simp [hc, hne]
      · by_cases he : c = z <;> simp [hc, he, hw, hz]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_mem, Finset.sum_ite_eq']

end Attainment

private def liftPlane {M C : Type*} [AddCommGroup M] [AddCommGroup C]
    (e : M ≃+ Plane × C) : Plane ↪ M where
  toFun d := e.symm (d, 0)
  inj' _ _ h := congrArg Prod.fst (e.symm.injective h)

private theorem shiftTripleCount_liftPlane {M C : Type*}
    [AddCommGroup M] [AddCommGroup C] [DecidableEq M] [Fintype C]
    (e : M ≃+ Plane × C) (D : Finset Plane) (B : Finset M) :
    shiftTripleCount (D.map (liftPlane e)) B =
      ∑ c : C, shiftTripleCount D (planeFiber e B c) := by
  simp only [shiftTripleCount_eq_sum_shiftCount, Finset.sum_map]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  exact shiftCount_eq_sum_planeFibers e B (liftPlane e d) d (e.apply_symm_apply _)

private theorem planeScore_univ {s : ℕ} (hs : s = 4 ∨ s = 5) :
    planeScore s univ = 9 * s := by
  simp [planeScore, shiftCount]
  rcases hs with rfl | rfl <;> decide

private theorem exists_orderedTriples_add_deficit_eq {n s t : ℕ}
    (hn : 2 ≤ n) (hs : s = 4 ∨ s = 5) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = s ∧ B.card = t ∧
      shiftTripleCount A B + deficit s (t : ZMod 9) = s * t := by
  classical
  let i : Fin 2 ↪ Fin n := Fin.castLEEmb hn
  let u : Ambient n := Pi.single (i 0) 1
  let v : Ambient n := Pi.single (i 1) 1
  have huv : LinearIndependent F ![u, v] := by
    convert (Pi.linearIndependent_single_one (Fin n) F).comp i i.injective using 1
    funext j
    fin_cases j <;> rfl
  obtain ⟨coordinates, _, _⟩ := exists_plane_coordinates u v huv
  let e := coordinates.toAddEquiv
  have hcap : 3 ^ n = 9 * Fintype.card (Ambient (n - 2)) := by
    simpa [Fintype.card_fun, Fintype.card_prod, ZMod.card] using
      Fintype.card_congr e.toEquiv
  have hq : t / 9 < Fintype.card (Ambient (n - 2)) := by omega
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Ambient (n - 2)))) (n := t / 9) (by simpa using hq.le)
  have hlt : T.card < (univ : Finset (Ambient (n - 2))).card := by simpa [hT] using hq
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let r : Fin 10 := ⟨t % 9, by omega⟩
  let R := planeWitness r
  let S : Ambient (n - 2) → Finset Plane := fun c =>
    if c ∈ T then univ else if c = z then R else ∅
  let B := assemblePlanes e S
  refine ⟨(planeShifts s).map (liftPlane e), B, ?_, ?_, ?_⟩
  · rw [Finset.card_map, card_planeShifts hs]
  · rw [card_eq_sum_fibers e B]
    simp only [B, planeFiber_assemblePlanes, S]
    rw [sum_full_residue T z hz R Finset.card Finset.card_empty, hT, card_planeWitness]
    have hplane : (univ : Finset Plane).card = 9 := by decide
    rw [hplane]
    change t / 9 * 9 + t % 9 = t
    omega
  · rw [shiftTripleCount_liftPlane]
    simp only [B, planeFiber_assemblePlanes, shiftTripleCount_planeShifts hs, S]
    rw [sum_full_residue T z hz R (planeScore s) (by simp [planeScore, shiftCount]),
      planeScore_univ hs, hT]
    have hR := planeScore_witness hs r
    change planeScore s R + deficit s ((t % 9 : ℕ) : ZMod 9) = s * (t % 9) at hR
    rw [ZMod.natCast_mod] at hR
    have ht' : t = (t / 9) * 9 + t % 9 := by omega
    calc
      _ = s * ((t / 9) * 9) + (planeScore s R + deficit s (t : ZMod 9)) := by ac_rfl
      _ = s * t := by rw [hR, ← Nat.mul_add, ← ht']

private theorem residue_identity {s : ℕ} (hs : s = 4 ∨ s = 5) (r : ZMod 9) :
    s * r.val + (9 - s) * max (r.val - 3) (2 * r.val - 9) =
      r.val ^ 2 + deficit s r := by
  rcases hs with rfl | rfl
  · exact (by decide +kernel : ∀ x : ZMod 9,
      4 * x.val + (9 - 4) * max (x.val - 3) (2 * x.val - 9) = x.val ^ 2 + deficit 4 x) r
  · exact (by decide +kernel : ∀ x : ZMod 9,
      5 * x.val + (9 - 5) * max (x.val - 3) (2 * x.val - 9) = x.val ^ 2 + deficit 5 x) r

private theorem score_eq_formula {s : ℕ} (hs : s = 4 ∨ s = 5) (t : ℕ) :
    s * t - deficit s (t : ZMod 9) =
      s * (t - t % 9) + (t % 9) ^ 2 - (9 - s) * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9)) := by
  have h := residue_identity hs (t : ZMod 9)
  rw [ZMod.val_natCast] at h
  have ht : s * t = s * (t - t % 9) + s * (t % 9) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_le t 9)]
  rw [zero_max]
  omega

/-- The exact maximum of the literal ordered-triple count in Johnson–Ravi Problem 7.1
at four and five shifts, including empty `B` and zero remainder. -/
theorem result {n s t : ℕ} (hn : 3 ≤ n)
    (hs : s = 4 ∨ s = 5) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * (t - t % 9) + (t % 9) ^ 2 -
        (9 - s) * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9))) := by
  rw [← score_eq_formula hs t]
  constructor
  · obtain ⟨A, B, hA, hB, h⟩ := exists_orderedTriples_add_deficit_eq (by omega : 2 ≤ n) hs ht
    exact ⟨A, B, hA, hB, Nat.eq_sub_of_add_eq h⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := orderedTriples_add_deficit_le hs A B hA
    rw [hB] at h
    omega

/-- The sharp six-shift deficit, indexed by occupancy modulo nine. -/
private def deficitSix (r : ZMod 9) : ℕ :=
  (![0, 5, 8, 9, 11, 11, 9, 8, 5] : Fin 9 → ℕ) ⟨r.val, ZMod.val_lt r⟩
private theorem deficitSix_zero : deficitSix 0 = 0 := by decide
private theorem deficitSix_subadditive (a b : ZMod 9) :
    deficitSix (a + b) ≤ deficitSix a + deficitSix b :=
  (by decide +kernel : ∀ x y : ZMod 9, deficitSix (x + y) ≤ deficitSix x + deficitSix y) a b
private theorem residue_six_identity (r : ZMod 9) :
    6 * r.val + 3 * max (r.val - 3) (2 * r.val - 9) = r.val ^ 2 + deficitSix r :=
  (by decide +kernel : ∀ x : ZMod 9,
    6 * x.val + 3 * max (x.val - 3) (2 * x.val - 9) = x.val ^ 2 + deficitSix x) r

private theorem deficitSix_sum_le {ι : Type*}
    (I : Finset ι) (m : ι → ℕ) :
    deficitSix (↑(∑ i ∈ I, m i) : ZMod 9) ≤ ∑ i ∈ I, deficitSix (m i : ZMod 9) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [deficitSix_zero]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add]
    exact (deficitSix_subadditive _ _).trans (Nat.add_le_add_left ih _)

private theorem score_six_eq_formula (t : ℕ) :
    6 * t - deficitSix (t : ZMod 9) =
      6 * (t - t % 9) + (t % 9) ^ 2 - 3 * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9)) := by
  have h := residue_six_identity (t : ZMod 9)
  rw [ZMod.val_natCast] at h
  have ht : 6 * t = 6 * (t - t % 9) + 6 * (t % 9) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_le t 9)]
  rw [zero_max]
  omega

/-- An ordered pair in `C` determines a unique shift by subtraction. -/
private theorem shiftTripleCount_univ {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (C : Finset G) : shiftTripleCount univ C = C.card ^ 2 := by
  rw [shiftTripleCount, pow_two, ← Finset.card_product]
  refine Finset.card_nbij' Prod.snd (fun p => (p.2 - p.1, p)) ?_ ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, sub_add_cancel] at hp ⊢
    exact ⟨hp, trivial⟩
  · intro p hp
    obtain ⟨_, he⟩ := Finset.mem_filter.mp hp
    exact Prod.ext (eq_sub_of_add_eq he).symm rfl
  · intro p _
    rfl

/-- Extend a nonzero direction to a coordinate system with that direction first. -/
private def fromFirstAxis (a p : Plane) : Plane :=
  if a.1 = 0 then (p.2, a.2 * p.1) else (a.1 * p.1, a.2 * p.1 + p.2)

private noncomputable def directionCoordinates (a : Plane) (ha : a ≠ 0) : Plane ≃+ Plane where
  toEquiv := Equiv.ofBijective (fromFirstAxis a) (Finite.injective_iff_bijective.mp (by
    have h : ∀ a : Plane, a ≠ 0 → ∀ p q : Plane,
        fromFirstAxis a p = fromFirstAxis a q → p = q := by decide
    exact h a ha))
  map_add' := by
    intro p q
    by_cases hx : a.1 = 0
    · simp [fromFirstAxis, hx, mul_add]
    · simp [fromFirstAxis, hx, mul_add, add_add_add_comm]

private theorem directionCoordinates_firstShift (a : Plane) (ha : a ≠ 0) :
    directionCoordinates a ha (axisShift false) = a := by
  change fromFirstAxis a (1, 0) = a
  by_cases h : a.1 = 0
  · exact Prod.ext (by simp [fromFirstAxis, h]) (by simp [fromFirstAxis, h])
  · exact Prod.ext (by simp [fromFirstAxis, h]) (by simp [fromFirstAxis, h])

private theorem shiftCount_map {G H : Type*} [Add G] [Add H] [DecidableEq G] [DecidableEq H]
    (e : G ≃+ H) (C : Finset G) (a : G) :
    shiftCount (C.map e.toEquiv.toEmbedding) (e a) = shiftCount C a := by
  rw [shiftCount, Finset.filter_map, Finset.card_map, shiftCount]
  congr 1
  ext b
  simp

private theorem shiftCount_eq_sum_directionLines (C : Finset Plane) (a : Plane) (ha : a ≠ 0) :
    let D := C.map (directionCoordinates a ha).symm.toEquiv.toEmbedding
    shiftCount C a = ∑ y : ZMod 3, (line D false y).card.choose 2 := by
  dsimp only
  have h := shiftCount_map (directionCoordinates a ha).symm C a
  have haxis : (directionCoordinates a ha).symm a = axisShift false := by
    exact (congrArg (directionCoordinates a ha).symm
      (directionCoordinates_firstShift a ha)).symm.trans (AddEquiv.symm_apply_apply _ _)
  rw [haxis, axis_shiftCount] at h
  exact h.symm

/-- The least possible score of a nonzero shift at occupancy `m`. -/
private def sixShiftOmittedMin (m : ℕ) : ℕ := max (m - 3) (2 * m - 9)

private theorem sixShiftOmittedMin_le (C : Finset Plane) (a : Plane) (ha : a ≠ 0) :
    sixShiftOmittedMin C.card ≤ shiftCount C a := by
  let D := C.map (directionCoordinates a ha).symm.toEquiv.toEmbedding
  have hcard : D.card = C.card := Finset.card_map _
  have hoccupancy := card_eq_sum_lines D false
  rw [ternary_sum, hcard] at hoccupancy
  have hscore := shiftCount_eq_sum_directionLines C a ha
  change shiftCount C a = ∑ y : ZMod 3, (line D false y).card.choose 2 at hscore
  rw [ternary_sum] at hscore
  have hline (y : ZMod 3) :
      let k := (line D false y).card
      (k : ℤ) - 1 ≤ (k.choose 2 : ℤ) ∧ 2 * (k : ℤ) - 3 ≤ (k.choose 2 : ℤ) := by
    dsimp only
    have hk := line_card_le D false y
    interval_cases (line D false y).card <;> decide
  have h0 := hline 0
  have h1 := hline 1
  have h2 := hline 2
  dsimp only at h0 h1 h2
  apply max_le
  · omega
  · omega

private theorem shiftTripleCount_add_omitted (A C : Finset Plane) :
    shiftTripleCount A C + (∑ a ∈ univ \ A, shiftCount C a) = C.card ^ 2 := by
  rw [shiftTripleCount_eq_sum_shiftCount, add_comm, Finset.sum_sdiff (subset_univ _),
    ← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_univ]

private theorem sixShift_plane_upper (A C : Finset Plane) (hA : A.card = 6) (hzero : 0 ∈ A) :
    shiftTripleCount A C + 3 * sixShiftOmittedMin C.card ≤ C.card ^ 2 := by
  have hcard : (univ \ A).card = 3 := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), hA, ← Fintype.card, card_plane]
  have hsum : (∑ _a ∈ univ \ A, sixShiftOmittedMin C.card) ≤
      ∑ a ∈ univ \ A, shiftCount C a := by
    apply Finset.sum_le_sum
    intro a ha
    exact sixShiftOmittedMin_le C a (fun h => (Finset.mem_sdiff.mp ha).2 (h.symm ▸ hzero))
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  exact (Nat.add_le_add_left hsum _).trans_eq (shiftTripleCount_add_omitted A C)

/-- Fill the first `q` horizontal rows and put `L` in the next row. -/
private def rowStack (q : ℕ) (L : Finset (ZMod 3)) : Finset Plane :=
  univ.filter fun p => p.2.val < q ∨ p.2.val = q ∧ p.1 ∈ L

private theorem rowStack_line (q : ℕ) (L : Finset (ZMod 3)) (y : ZMod 3) :
    line (rowStack q L) false y = if y.val < q then univ else if y.val = q then L else ∅ := by
  ext x
  by_cases hlt : y.val < q <;> by_cases heq : y.val = q <;>
    simp [mem_line, rowStack, axisPoint, hlt, heq]

private theorem card_rowStack (q : ℕ) (L : Finset (ZMod 3)) (hq : q ≤ 2) :
    (rowStack q L).card = 3 * q + L.card := by
  rw [card_eq_sum_lines _ false, ternary_sum]
  simp only [rowStack_line, show (0 : ZMod 3).val = 0 by decide,
    show (1 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide]
  interval_cases q <;> simp [ZMod.card]

private theorem shiftCount_advanceRow (C : Finset Plane) (a : ZMod 3) :
    shiftCount C (a, 1) =
      ∑ y : ZMod 3, ((line C false y).filter fun x => a + x ∈ line C false (1 + y)).card := by
  rw [shiftCount, card_eq_sum_lines _ false]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  ext x
  simp [mem_line, axisPoint]

private theorem card_translate_into (a : ZMod 3) (L : Finset (ZMod 3)) :
    ((univ : Finset (ZMod 3)).filter fun x => a + x ∈ L).card = L.card := by
  refine Finset.card_nbij' (fun x => a + x) (fun x => -a + x) ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro x hx
    simpa using hx
  · intro x _
    simp
  · intro x _
    simp

/-- A row-advancing shift uses each unordered row pair once. A full/full pair
contributes three and a full/partial pair contributes `L.card`. -/
private theorem shiftCount_rowStack_advance (q : ℕ) (L : Finset (ZMod 3))
    (hq : q ≤ 2) (a : ZMod 3) :
    shiftCount (rowStack q L) (a, 1) = 3 * q.choose 2 + q * L.card := by
  rw [shiftCount_advanceRow, ternary_sum]
  simp only [show (1 : ZMod 3) + 0 = 1 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
    show (1 : ZMod 3) + 2 = 0 by decide, rowStack_line,
    show (0 : ZMod 3).val = 0 by decide, show (1 : ZMod 3).val = 1 by decide,
    show (2 : ZMod 3).val = 2 by decide]
  interval_cases q <;> simp [card_translate_into, ZMod.card, two_mul, Nat.add_assoc]

private def sixShifts : Finset Plane := univ.filter fun a => a.2 ≠ 1

private theorem card_sixShifts : sixShifts.card = 6 := by decide

private theorem sixShifts_omitted (a : Plane) : a ∈ univ \ sixShifts ↔ a.2 = 1 := by
  simp [sixShifts]

private theorem sixShift_rowStack_attains (q : ℕ) (L : Finset (ZMod 3)) (hq : q ≤ 2) :
    shiftTripleCount sixShifts (rowStack q L) + 3 * sixShiftOmittedMin (3 * q + L.card) =
      (3 * q + L.card) ^ 2 := by
  have hL : L.card ≤ 3 := by simpa [ZMod.card] using L.card_le_univ
  have hmin : 3 * q.choose 2 + q * L.card = sixShiftOmittedMin (3 * q + L.card) := by
    have h (ell : ℕ) (hell : ell ≤ 3) :
        3 * q.choose 2 + q * ell = sixShiftOmittedMin (3 * q + ell) := by
      interval_cases q <;> interval_cases ell <;> decide
    exact h L.card hL
  have hcard : (univ \ sixShifts).card = 3 := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), card_sixShifts, ← Fintype.card, card_plane]
  have hsum :
      (∑ a ∈ univ \ sixShifts, shiftCount (rowStack q L) a) =
        3 * sixShiftOmittedMin (3 * q + L.card) := by
    calc
      _ = ∑ _a ∈ univ \ sixShifts, sixShiftOmittedMin (3 * q + L.card) := by
        apply Finset.sum_congr rfl
        rintro ⟨a, y⟩ ha
        have hy : y = 1 := (sixShifts_omitted _).mp ha
        subst y
        exact (shiftCount_rowStack_advance q L hq a).trans hmin
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_id]
  have h := shiftTripleCount_add_omitted sixShifts (rowStack q L)
  rwa [hsum, card_rowStack q L hq] at h

-- For full occupancy the same identity uses residue zero.
private theorem six_occupancy_identity (m : Fin 10) :
    6 * m.val + 3 * sixShiftOmittedMin m.val = m.val ^ 2 + deficitSix (m.val : ZMod 9) :=
  (by decide +kernel : ∀ k : Fin 10,
    6 * k.val + 3 * sixShiftOmittedMin k.val = k.val ^ 2 + deficitSix (k.val : ZMod 9)) m

private theorem planeScoreSix_upper (C : Finset Plane) (w : Plane)
    (hw : w ∉ ({0, firstShift, -firstShift, secondShift, -secondShift} : Finset Plane)) :
    planeScore 5 C + shiftCount C w + deficitSix (C.card : ZMod 9) ≤ 6 * C.card := by
  have hw' : w ∉ planeShifts 5 := by simpa [planeShifts] using hw
  let A := insert w (planeShifts 5)
  have hA : A.card = 6 := by
    rw [Finset.card_insert_of_notMem hw', card_planeShifts (Or.inr rfl)]
  have hz : 0 ∈ A := by
    apply Finset.mem_insert_of_mem
    decide
  have hupper := sixShift_plane_upper A C hA hz
  have hsum : shiftTripleCount A C = planeScore 5 C + shiftCount C w := by
    rw [shiftTripleCount_eq_sum_shiftCount, Finset.sum_insert hw',
      ← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_planeShifts (Or.inr rfl), add_comm]
  rw [hsum] at hupper
  have hm : C.card < 10 := (C.card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hid := six_occupancy_identity ⟨C.card, hm⟩
  change 6 * C.card + 3 * sixShiftOmittedMin C.card =
    C.card ^ 2 + deficitSix (C.card : ZMod 9) at hid
  omega

private theorem select_pair_pair_shift {n : ℕ} (A B : Finset (Ambient n)) (hA : A.card = 6) :
    ∃ u v w : Ambient n,
      LinearIndependent F ![u, v] ∧
      w ∉ ({0, u, -u, v, -v} : Finset (Ambient n)) ∧
      (∑ a ∈ A, shiftCount B a) ≤
        B.card + 2 * shiftCount B u + 2 * shiftCount B v + shiftCount B w := by
  classical
  let score := shiftCount B
  have hnonzero : (A.erase 0).Nonempty := by
    rw [Finset.erase_eq]
    apply Finset.sdiff_nonempty_of_card_lt_card
    simp [hA]
  obtain ⟨u, hu, hu_max, v, hv, hv_max⟩ := select_two_directions A B hnonzero (by omega)
  obtain ⟨hu0, _⟩ := Finset.mem_erase.mp hu
  let E : Finset (Ambient n) := {0, u, -u}
  obtain ⟨hvA, hvE⟩ := Finset.mem_sdiff.mp hv
  have hv0 : v ≠ 0 := fun h => hvE (by simp [h])
  have hvu : v ≠ u := fun h => hvE (by simp [h])
  have hvneg : v ≠ -u := fun h => hvE (by simp [h])
  let D : Finset (Ambient n) := {0, u, -u, v, -v}
  have hD : D.card ≤ 5 := by
    unfold D
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply Finset.card_le_three
  have hrestD : (A \ D).Nonempty :=
    Finset.sdiff_nonempty_of_card_lt_card (hD.trans_lt (by omega))
  obtain ⟨w, hw, hw_max⟩ := (A \ D).exists_max_image score hrestD
  obtain ⟨hwA, hwD⟩ := Finset.mem_sdiff.mp hw
  have hw0 : w ≠ 0 := fun h => hwD (by simp [D, h])
  have hwE : w ∉ E := by
    intro h
    apply hwD
    simp only [E, D, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    exact h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl))
  have hw_le_u : score w ≤ score u := hu_max w (Finset.mem_erase.mpr ⟨hw0, hwA⟩)
  have hw_le_v : score w ≤ score v := hv_max w (Finset.mem_sdiff.mpr ⟨hwA, hwE⟩)
  have hw_le_zero : score w ≤ B.card := by simpa using shiftCount_le_zero B w
  have hu_v : u ≠ v := Ne.symm hvu
  have hu_neg_v : u ≠ -v := by
    intro h
    exact hvneg (by simpa using (congrArg Neg.neg h).symm)
  have hnu_v : -u ≠ v := Ne.symm hvneg
  have hnu_nv : -u ≠ -v := by simpa using hu_v
  have h0 : (0 : Ambient n) ∉ ({u, -u, v, -v} : Finset (Ambient n)) := by
    simp [hu0, hv0, Ne.symm hu0, Ne.symm hv0]
  have h1 : u ∉ ({-u, v, -v} : Finset (Ambient n)) := by
    simp [nonzero_ne_neg hu0, hu_v, hu_neg_v]
  have h2 : -u ∉ ({v, -v} : Finset (Ambient n)) := by simp [hnu_v, hnu_nv]
  have h3 : v ∉ ({-v} : Finset (Ambient n)) := by simp [nonzero_ne_neg hv0]
  refine ⟨u, v, w, linearIndependent_of_ne_zero_of_ne_of_ne_neg hu0 hv0 hvu hvneg, hwD, ?_⟩
  have hbound := sum_scores_le_of_threshold A D score (score w) fun a ha haD =>
    hw_max a (Finset.mem_sdiff.mpr ⟨ha, haD⟩)
  unfold D at hbound
  rw [hA, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_singleton] at hbound
  dsimp [score] at hbound
  rw [shiftCount_zero, shiftCount_neg, shiftCount_neg] at hbound
  dsimp only [score] at hw_le_u hw_le_v hw_le_zero
  omega

private abbrev Cube := Plane × F
private def cubeFirst : Cube := (firstShift, 0)
private def cubeSecond : Cube := (secondShift, 0)
private def cubeThird : Cube := (0, 1)

private def cubeScore (C : Finset Cube) : ℕ :=
  C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond + shiftCount C cubeThird

private noncomputable def cubeSlice (C : Finset Cube) (z : F) : Finset Plane :=
  planeFiber (AddEquiv.refl Cube) C z

/-- The third shift cycles the three horizontal slices. -/
private theorem axis_three_eq_sum_slices (C : Finset Cube) :
    shiftCount C cubeThird = ∑ z : F, ((cubeSlice C z) ∩ (cubeSlice C (1 + z))).card := by
  unfold shiftCount
  rw [card_eq_sum_fibers (AddEquiv.refl Cube)]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  ext p
  simp only [cubeSlice, mem_planeFiber, AddEquiv.refl_symm, AddEquiv.refl_apply, Finset.mem_inter]
  rw [Finset.mem_filter]
  change ((p, z) ∈ C ∧ (0 + p, 1 + z) ∈ C) ↔ _
  rw [zero_add]

/-- Numeric slack from the three five-shift deficits and the cross-slice bound. -/
private theorem cube_occupancy_bound (a b c : Fin 10) :
    (min a.val b.val + min b.val c.val + min c.val a.val) +
      deficitSix ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        (a.val + b.val + c.val) + deficit 5 (a.val : ZMod 9) +
          deficit 5 (b.val : ZMod 9) + deficit 5 (c.val : ZMod 9) :=
  (by decide +kernel : ∀ a b c : Fin 10,
    (min a.val b.val + min b.val c.val + min c.val a.val) +
      deficitSix ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        (a.val + b.val + c.val) + deficit 5 (a.val : ZMod 9) +
          deficit 5 (b.val : ZMod 9) + deficit 5 (c.val : ZMod 9)) a b c

private theorem cubeScore_upper (C : Finset Cube) :
    cubeScore C + deficitSix (C.card : ZMod 9) ≤ 6 * C.card := by
  let S := cubeSlice C
  have hcard : C.card = (S 0).card + (S 1).card + (S 2).card := by
    rw [card_eq_sum_fibers (AddEquiv.refl Cube), ternary_sum]
    rfl
  have hplanes : C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond =
      planeScore 5 (S 0) + planeScore 5 (S 1) + planeScore 5 (S 2) := by
    have h := weighted_shiftCount_eq_sum_planeFibers
      (AddEquiv.refl Cube) C cubeFirst cubeSecond 5 rfl rfl
    rw [shiftCount_zero, ternary_sum] at h
    exact h
  have hthird : shiftCount C cubeThird ≤
      min (S 0).card (S 1).card + min (S 1).card (S 2).card + min (S 2).card (S 0).card := by
    rw [axis_three_eq_sum_slices, ternary_sum]
    change ((S 0) ∩ (S (1 + 0))).card + ((S 1) ∩ (S (1 + 1))).card +
      ((S 2) ∩ (S (1 + 2))).card ≤ _
    rw [show (1 + 0 : F) = 1 by decide, show (1 + 1 : F) = 2 by decide,
      show (1 + 2 : F) = 0 by decide]
    have inter_le (X Y : Finset Plane) : (X ∩ Y).card ≤ min X.card Y.card :=
      le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
    exact Nat.add_le_add (Nat.add_le_add (inter_le _ _) (inter_le _ _)) (inter_le _ _)
  have hS (z : F) : (S z).card < 10 :=
    ((S z).card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hocc := cube_occupancy_bound
    ⟨(S 0).card, hS 0⟩ ⟨(S 1).card, hS 1⟩ ⟨(S 2).card, hS 2⟩
  dsimp only at hocc
  have h0 := planeScore_add_deficit_le (Or.inr rfl) (S 0)
  have h1 := planeScore_add_deficit_le (Or.inr rfl) (S 1)
  have h2 := planeScore_add_deficit_le (Or.inr rfl) (S 2)
  rw [cubeScore, hplanes, hcard]
  omega

private def cubeCoordinates : (Fin 3 → F) ≃ₗ[F] Cube where
  toFun a := ((a 0, a 1), a 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv a := by
    funext j
    fin_cases j <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_cube_complement {n : ℕ} (u v w : Ambient n)
    (h : LinearIndependent F ![u, v, w]) :
    ∃ (W : Submodule F (Ambient n)) (e : Ambient n ≃ₗ[F] Cube × W),
      e u = (cubeFirst, 0) ∧ e v = (cubeSecond, 0) ∧ e w = (cubeThird, 0) := by
  let P := Submodule.span F (Set.range ![u, v, w])
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl P
  let b : Basis (Fin 3) F P := Basis.span h
  let f := b.equivFun.trans cubeCoordinates
  let e := (Submodule.prodEquivOfIsCompl P W hW).symm.trans
    (f.prodCongr (LinearEquiv.refl F W))
  have hcoords (a : Fin 3 → F) : cubeCoordinates a = ((a 0, a 1), a 2) := rfl
  have basis_image (i : Fin 3) :
      e (b i : Ambient n) = (((if i = 0 then 1 else 0, if i = 1 then 1 else 0),
        if i = 2 then 1 else 0), 0) := by
    have hproj : (Submodule.prodEquivOfIsCompl P W hW).symm (b i : Ambient n) = (b i, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left P W hW (b i)
    simp only [e, LinearEquiv.trans_apply, hproj, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, f, hcoords, Basis.equivFun_self]
  have hb (i : Fin 3) : (b i : Ambient n) = ![u, v, w] i := Basis.coe_span_apply h i
  refine ⟨W, e, ?_, ?_, ?_⟩
  · simpa [hb, cubeFirst, firstShift] using basis_image 0
  · simpa [hb, cubeSecond, secondShift] using basis_image 1
  · change e w = (((0, 0), 1), 0)
    simpa [hb] using basis_image 2

private theorem lift_coset_upper {M P C : Type*}
    [AddCommGroup M] [AddCommGroup P] [AddCommGroup C]
    [DecidableEq M] [DecidableEq P] [Finite P] [Finite C]
    (e : M ≃+ P × C) (B : Finset M) (u v w : M) (U V W : P)
    (hu : e u = (U, 0)) (hv : e v = (V, 0)) (hw : e w = (W, 0))
    (hlocal : ∀ D : Finset P,
      D.card + 2 * shiftCount D U + 2 * shiftCount D V + shiftCount D W +
        deficitSix (D.card : ZMod 9) ≤ 6 * D.card) :
    B.card + 2 * shiftCount B u + 2 * shiftCount B v + shiftCount B w +
      deficitSix (B.card : ZMod 9) ≤ 6 * B.card := by
  let := Fintype.ofFinite P
  let := Fintype.ofFinite C
  rw [card_eq_sum_productFibers e B, shiftCount_eq_sum_productFibers e B u U hu,
    shiftCount_eq_sum_productFibers e B v V hv, shiftCount_eq_sum_productFibers e B w W hw,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hdeficit := deficitSix_sum_le univ (fun c => (productFiber e B c).card)
  refine (Nat.add_le_add_left hdeficit _).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => hlocal _

private theorem six_orderedTriples_add_deficit_le {n : ℕ}
    (A B : Finset (Ambient n)) (hA : A.card = 6) :
    shiftTripleCount A B + deficitSix (B.card : ZMod 9) ≤ 6 * B.card := by
  classical
  obtain ⟨u, v, w, huv, hw, hselect⟩ := select_pair_pair_shift A B hA
  rw [shiftTripleCount_eq_sum_shiftCount]
  refine (Nat.add_le_add_right hselect _).trans ?_
  by_cases h : w ∈ Submodule.span F (Set.range ![u, v])
  · obtain ⟨e, hu, hv⟩ := exists_plane_coordinates u v huv
    let f : Ambient n →ₗ[F] Ambient (n - 2) :=
      (LinearMap.snd F Plane (Ambient (n - 2))).comp e.toLinearMap
    have hspan : Submodule.span F (Set.range ![u, v]) ≤ f.ker := by
      rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      fin_cases i <;> simp [f, hu, hv]
    have hzero : (e w).2 = 0 := LinearMap.mem_ker.mp (hspan h)
    let d := (e w).1
    have hd : e w = (d, 0) := Prod.ext rfl hzero
    have hnondir :
        d ∉ ({0, firstShift, -firstShift, secondShift, -secondShift} : Finset Plane) := by
      intro hd'
      apply hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd' ⊢
      have hz : e (0 : Ambient n) = (0, 0) := e.map_zero
      have hnu : e (-u) = (-firstShift, 0) := by simp [hu, firstShift]
      have hnv : e (-v) = (-secondShift, 0) := by simp [hv, secondShift]
      have recover (a : Ambient n) (p : Plane) (ha : e a = (p, 0)) (hp : d = p) :
          w = a := by
        apply e.injective
        rw [ha, hd, hp]
      rcases hd' with h0 | h1 | h2 | h3 | h4
      · exact Or.inl (recover 0 0 hz h0)
      · exact Or.inr (Or.inl (recover u firstShift hu h1))
      · exact Or.inr (Or.inr (Or.inl (recover (-u) (-firstShift) hnu h2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (recover v secondShift hv h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (recover (-v) (-secondShift) hnv h4))))
    exact lift_coset_upper e.toAddEquiv B u v w firstShift secondShift d hu hv hd
      (fun D => planeScoreSix_upper D d hnondir)
  · have hLI : LinearIndependent F ![u, v, w] := by
      convert huv.finSnoc h using 1
      funext i
      fin_cases i <;> rfl
    obtain ⟨W, e, hu, hv, hw⟩ := exists_cube_complement u v w hLI
    exact lift_coset_upper e.toAddEquiv B u v w cubeFirst cubeSecond cubeThird
      hu hv hw cubeScore_upper

private theorem exists_six_orderedTriples_add_deficit_eq {n t : ℕ}
    (hn : 2 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 6 ∧ B.card = t ∧
      shiftTripleCount A B + deficitSix (t : ZMod 9) = 6 * t := by
  classical
  let i : Fin 2 ↪ Fin n := Fin.castLEEmb hn
  let u : Ambient n := Pi.single (i 0) 1
  let v : Ambient n := Pi.single (i 1) 1
  have huv : LinearIndependent F ![u, v] := by
    convert (Pi.linearIndependent_single_one (Fin n) F).comp i i.injective using 1
    funext j
    fin_cases j <;> rfl
  obtain ⟨coordinates, _, _⟩ := exists_plane_coordinates u v huv
  let e := coordinates.toAddEquiv
  have hcap : 3 ^ n = 9 * Fintype.card (Ambient (n - 2)) := by
    simpa [Fintype.card_fun, Fintype.card_prod, ZMod.card] using Fintype.card_congr e.toEquiv
  have hq : t / 9 < Fintype.card (Ambient (n - 2)) := by omega
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Ambient (n - 2)))) (n := t / 9) (by simpa using hq.le)
  have hlt : T.card < (univ : Finset (Ambient (n - 2))).card := by simpa [hT] using hq
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let r := t % 9
  let q := r / 3
  let ell := r % 3
  have hqle : q ≤ 2 := by dsimp [q, r]; omega
  obtain ⟨L, _, hL⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset F)) (n := ell) (by simp [ZMod.card, ell]; omega)
  let R := rowStack q L
  have hpart : 3 * q + ell = r := by dsimp [q, ell]; omega
  have hRcard : R.card = r := by rw [card_rowStack q L hqle, hL, hpart]
  have hR : shiftTripleCount sixShifts R + deficitSix (r : ZMod 9) = 6 * r := by
    have h := sixShift_rowStack_attains q L hqle
    rw [hL, hpart] at h
    change shiftTripleCount sixShifts R + 3 * sixShiftOmittedMin r = r ^ 2 at h
    have hid := six_occupancy_identity ⟨r, by dsimp [r]; omega⟩
    change 6 * r + 3 * sixShiftOmittedMin r = r ^ 2 + deficitSix (r : ZMod 9) at hid
    rw [← h] at hid
    omega
  let S : Ambient (n - 2) → Finset Plane := fun c =>
    if c ∈ T then univ else if c = z then R else ∅
  let B := assemblePlanes e S
  refine ⟨sixShifts.map (liftPlane e), B, ?_, ?_, ?_⟩
  · rw [Finset.card_map, card_sixShifts]
  · rw [card_eq_sum_fibers e B]
    simp only [B, planeFiber_assemblePlanes, S]
    rw [sum_full_residue T z hz R Finset.card Finset.card_empty, hT, hRcard]
    have hplane : (univ : Finset Plane).card = 9 := by decide
    rw [hplane]
    change t / 9 * 9 + t % 9 = t
    omega
  · rw [shiftTripleCount_liftPlane]
    simp only [B, planeFiber_assemblePlanes, S]
    have hempty : shiftTripleCount sixShifts ∅ = 0 := by simp [shiftTripleCount]
    have hfull : shiftTripleCount sixShifts univ = 54 := by
      rw [shiftTripleCount_eq_sum_shiftCount]
      simp [shiftCount, ZMod.card, card_sixShifts]
    rw [sum_full_residue T z hz R (shiftTripleCount sixShifts) hempty, hfull, hT]
    dsimp [r] at hR
    rw [ZMod.natCast_mod] at hR
    omega

/-- The exact six-shift ordered-triple maximum in Johnson–Ravi Problem 7.1. -/
theorem result_six {n t : ℕ} (hn : 2 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 6 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (6 * (t - t % 9) + (t % 9) ^ 2 -
        3 * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9))) := by
  rw [← score_six_eq_formula t]
  constructor
  · obtain ⟨A, B, hA, hB, h⟩ := exists_six_orderedTriples_add_deficit_eq hn ht
    exact ⟨A, B, hA, hB, Nat.eq_sub_of_add_eq h⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := six_orderedTriples_add_deficit_le A B hA
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
