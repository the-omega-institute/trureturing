/- GID: D5/S0/FiniteGeometry/JohnsonRaviSevenShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviSevenShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ternary additive-triple maximum for seven shifts. -/

import D5.S0.FiniteGeometry.JohnsonRaviSixShiftMaximum

/-! # The mixed ternary additive-triple maximum for seven shifts

Three opposite pairs and zero dominate the seven shifts. The rank-two bound
counts two omitted shifts, and the rank-three bound combines the five-shift
plane estimates with both cross-slice shifts. Full plane cosets and a partial
row stack attain the bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open scoped BigOperators
open Finset Module

/-- The sharp seven-shift deficit on occupancies modulo nine. -/
private def deficitSeven (r : ZMod 9) : ℕ :=
  (![0, 6, 10, 12, 14, 14, 12, 10, 6] : Fin 9 → ℕ) ⟨r.val, ZMod.val_lt r⟩

private theorem deficitSeven_subadditive (a b : ZMod 9) :
    deficitSeven (a + b) ≤ deficitSeven a + deficitSeven b :=
  (by decide +kernel : ∀ x y : ZMod 9,
    deficitSeven (x + y) ≤ deficitSeven x + deficitSeven y) a b

private theorem deficitSeven_sum_le {ι : Type*} (I : Finset ι) (m : ι → ℕ) :
    deficitSeven (↑(∑ i ∈ I, m i) : ZMod 9) ≤ ∑ i ∈ I, deficitSeven (m i : ZMod 9) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [show deficitSeven 0 = 0 by decide]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Nat.cast_add]
    exact (deficitSeven_subadditive _ _).trans (Nat.add_le_add_left ih _)

/-- The identity also holds at occupancy nine, where the residue is zero. -/
private theorem seven_occupancy_identity (m : ℕ) (hm : m ≤ 9) :
    7 * m + 2 * sixShiftOmittedMin m = m ^ 2 + deficitSeven (m : ZMod 9) :=
  (by decide +kernel : ∀ k : Fin 10,
    7 * k.val + 2 * sixShiftOmittedMin k.val = k.val ^ 2 + deficitSeven (k.val : ZMod 9))
      ⟨m, by omega⟩

private theorem score_seven_eq_formula (t : ℕ) :
    7 * t - deficitSeven (t : ZMod 9) =
      7 * (t - t % 9) + (t % 9) ^ 2 - 2 * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9)) := by
  have h := seven_occupancy_identity (t % 9) (by omega)
  rw [ZMod.natCast_mod, sixShiftOmittedMin] at h
  have ht : 7 * t = 7 * (t - t % 9) + 7 * (t % 9) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.mod_le t 9)]
  rw [zero_max]
  omega

private theorem planeScoreSeven_upper (C : Finset Plane) (w : Plane)
    (hw : w ∉ ({0, firstShift, -firstShift, secondShift, -secondShift} : Finset Plane)) :
    planeScore 5 C + 2 * shiftCount C w + deficitSeven (C.card : ZMod 9) ≤ 7 * C.card := by
  have hw' : w ∉ planeShifts 5 := by simpa [planeShifts] using hw
  have hneg : ∀ a : Plane, a ∈ planeShifts 5 → -a ∈ planeShifts 5 := by decide
  have hnw : -w ∉ planeShifts 5 := fun h => hw' (by simpa using hneg (-w) h)
  have hw0 : w ≠ 0 := fun h => hw (by simp [h])
  have hne : w ≠ -w := (by decide : ∀ a : Plane, a ≠ 0 → a ≠ -a) w hw0
  have hwins : w ∉ insert (-w) (planeShifts 5) := by simp [hne, hw']
  let A := insert w (insert (-w) (planeShifts 5))
  have hA : A.card = 7 := by
    rw [Finset.card_insert_of_notMem hwins, Finset.card_insert_of_notMem hnw,
      card_planeShifts (Or.inr rfl)]
  have hz : 0 ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by decide))
  have hsum : shiftTripleCount A C = planeScore 5 C + 2 * shiftCount C w := by
    rw [shiftTripleCount_eq_sum_shiftCount, Finset.sum_insert hwins, Finset.sum_insert hnw,
      ← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_planeShifts (Or.inr rfl),
      shiftCount_neg]
    omega
  have hupper := shiftTripleCount_plane_add_omittedMin_le A C hz
  rw [hA, hsum] at hupper
  have hid := seven_occupancy_identity C.card (C.card_le_univ.trans_eq card_plane)
  omega

/-- The two opposite cross-slice shifts contribute at most twice the sum of the
pairwise minima. The remaining terms are the three sharp five-shift deficits. -/
private theorem cube_seven_occupancy_bound (a b c : Fin 10) :
    2 * (min a.val b.val + min b.val c.val + min c.val a.val) +
      deficitSeven ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        2 * (a.val + b.val + c.val) + deficit 5 (a.val : ZMod 9) +
          deficit 5 (b.val : ZMod 9) + deficit 5 (c.val : ZMod 9) :=
  (by decide +kernel : ∀ a b c : Fin 10,
    2 * (min a.val b.val + min b.val c.val + min c.val a.val) +
      deficitSeven ((a.val + b.val + c.val : ℕ) : ZMod 9) ≤
        2 * (a.val + b.val + c.val) + deficit 5 (a.val : ZMod 9) +
          deficit 5 (b.val : ZMod 9) + deficit 5 (c.val : ZMod 9)) a b c

private theorem cubeScoreSeven_upper (C : Finset Cube) :
    C.card + 2 * shiftCount C cubeFirst + 2 * shiftCount C cubeSecond +
      2 * shiftCount C cubeThird + deficitSeven (C.card : ZMod 9) ≤ 7 * C.card := by
  let S := cubeSlice C
  have hS (z : F) : (S z).card < 10 :=
    ((S z).card_le_univ.trans_eq card_plane).trans_lt (by decide)
  have hocc := cube_seven_occupancy_bound
    ⟨(S 0).card, hS 0⟩ ⟨(S 1).card, hS 1⟩ ⟨(S 2).card, hS 2⟩
  have h0 := planeScore_add_deficit_le (Or.inr rfl) (S 0)
  have h1 := planeScore_add_deficit_le (Or.inr rfl) (S 1)
  have h2 := planeScore_add_deficit_le (Or.inr rfl) (S 2)
  have hthird := cubeThird_le_pairwise_min C
  rw [cube_horizontal_score C, cube_card_eq_slices C]
  dsimp only [S] at hocc h0 h1 h2
  omega

private theorem seven_orderedTriples_add_deficit_le {n : ℕ}
    (A B : Finset (Ambient n)) (hA : A.card = 7) :
    shiftTripleCount A B + deficitSeven (B.card : ZMod 9) ≤ 7 * B.card := by
  obtain ⟨u, v, w, huv, hw, hselect⟩ := select_three_directions A B (by omega)
  rw [hA] at hselect
  rw [shiftTripleCount_eq_sum_shiftCount]
  refine (Nat.add_le_add_right hselect _).trans ?_
  exact weighted_shift_upper_of_local B u v w huv hw 7 2 deficitSeven
    (fun I m => deficitSeven_sum_le I m)
    (fun D d hd => by simpa [planeScore] using planeScoreSeven_upper D d hd)
    cubeScoreSeven_upper

/-- The attaining plane uses every shift except the two opposite vertical shifts. -/
private def sevenShifts : Finset Plane := univ \ {secondShift, -secondShift}

private theorem card_sevenShifts : sevenShifts.card = 7 := by decide

private theorem sevenShift_rowStack_attains (q : ℕ) (L : Finset F) (hq : q ≤ 2) :
    shiftTripleCount sevenShifts (rowStack q L) +
      2 * sixShiftOmittedMin (3 * q + L.card) = (3 * q + L.card) ^ 2 := by
  have hO : univ \ sevenShifts = ({secondShift, -secondShift} : Finset Plane) := by
    ext a
    simp [sevenShifts]
  have h := shiftTripleCount_add_omitted sevenShifts (rowStack q L)
  rw [hO, Finset.sum_insert (by decide : secondShift ∉ ({-secondShift} : Finset Plane)),
    Finset.sum_singleton, shiftCount_neg, ← two_mul, card_rowStack q L hq] at h
  rw [show secondShift = (0, 1) from rfl, shiftCount_rowStack_eq_omittedMin q L hq 0] at h
  exact h

private theorem exists_seven_orderedTriples_add_deficit_eq {n t : ℕ}
    (hn : 2 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 7 ∧ B.card = t ∧
      shiftTripleCount A B + deficitSeven (t : ZMod 9) = 7 * t := by
  classical
  let r := t % 9
  let q := r / 3
  let ell := r % 3
  have hqle : q ≤ 2 := by dsimp [q, r]; omega
  obtain ⟨L, _, hL⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset F)) (n := ell) (by simp [ZMod.card, ell]; omega)
  let R := rowStack q L
  have hpart : 3 * q + ell = r := by dsimp [q, ell]; omega
  have hRcard : R.card = r := by rw [card_rowStack q L hqle, hL, hpart]
  have hR : shiftTripleCount sevenShifts R + deficitSeven (r : ZMod 9) = 7 * r := by
    have h := sevenShift_rowStack_attains q L hqle
    rw [hL, hpart] at h
    change shiftTripleCount sevenShifts R + 2 * sixShiftOmittedMin r = r ^ 2 at h
    have hid := seven_occupancy_identity r (by dsimp [r]; omega)
    rw [← h] at hid
    omega
  simpa only [card_sevenShifts] using
    exists_lifted_plane_attainment hn ht sevenShifts R deficitSeven hRcard
      (by simpa only [card_sevenShifts] using hR)

/-- The exact seven-shift ordered-triple maximum in Johnson–Ravi Problem 7.1. -/
theorem result_seven {n t : ℕ} (hn : 2 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 7 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (7 * (t - t % 9) + (t % 9) ^ 2 -
        2 * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9))) := by
  rw [← score_seven_eq_formula t]
  constructor
  · obtain ⟨A, B, hA, hB, h⟩ := exists_seven_orderedTriples_add_deficit_eq hn ht
    exact ⟨A, B, hA, hB, Nat.eq_sub_of_add_eq h⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := seven_orderedTriples_add_deficit_le A B hA
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
