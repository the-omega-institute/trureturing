/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveSlices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coupled slice losses force a six-point obstruction in mixed majority orbits. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveCompression
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate

section

open Finset
open scoped BigOperators

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open TwentyFourToTwentySeven.FiberOccupancy

variable {n : ℕ}

/-- Delete coordinate i, retaining its value as the second factor. -/
private def splitAxis (i : Fin (n + 1)) : Ambient (n + 1) ≃+ Ambient n × F where
  toEquiv := (Fin.insertNthEquiv (fun _ => F) i).symm.trans (Equiv.prodComm _ _)
  map_add' _ _ := rfl

private theorem splitAxis_same (i : Fin (n + 1)) :
    splitAxis i (coordinateAxis i) = (0, 1) := by
  apply Prod.ext
  · funext j
    change coordinateAxis i (i.succAbove j) = 0
    simp [coordinateAxis, Fin.succAbove_ne]
  · change coordinateAxis i i = 1
    simp [coordinateAxis]

private theorem splitAxis_other (i : Fin (n + 1)) (j : Fin n) :
    splitAxis i (coordinateAxis (i.succAbove j)) = (coordinateAxis j, 0) := by
  apply Prod.ext
  · funext k
    change coordinateAxis (i.succAbove j) (i.succAbove k) = coordinateAxis j k
    simp [coordinateAxis, Pi.single_apply, Fin.succAbove_right_injective.eq_iff]
  · change coordinateAxis (i.succAbove j) i = 0
    simp [coordinateAxis, Ne.symm (Fin.succAbove_ne i j)]

private noncomputable abbrev slice (i : Fin (n + 1)) (X : Finset (Ambient (n + 1))) (t : F) :=
  productFiber (splitAxis i) X t

private theorem card_eq_sum_slices (i : Fin (n + 1)) (X : Finset (Ambient (n + 1))) :
    X.card = ∑ t : F, (slice i X t).card :=
  card_eq_sum_productFibers (splitAxis i) X

private theorem slice_card_le (i : Fin (n + 1)) (X : Finset (Ambient (n + 1))) (t : F) :
    (slice i X t).card ≤ 3 ^ n := by
  simpa using (slice i X t).card_le_univ

private theorem slice_antitone (i : Fin (n + 1)) {X : Finset (Ambient (n + 1))}
    (hX : CoordinateDownset X) {t u : F} (h : t.val ≤ u.val) :
    slice i X u ⊆ slice i X t := by
  intro x
  simp only [slice, mem_productFiber]
  intro hx
  apply hX hx
  intro j
  rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨k, rfl⟩
  · subst j
    change (@Fin.insertNth n (fun _ => F) i t x i).val ≤
      (@Fin.insertNth n (fun _ => F) i u x i).val
    simpa only [Fin.insertNth_apply_same] using h
  · change (@Fin.insertNth n (fun _ => F) i t x (i.succAbove k)).val ≤
      (@Fin.insertNth n (fun _ => F) i u x (i.succAbove k)).val
    simp only [Fin.insertNth_apply_succAbove, le_refl]

private theorem shiftCount_eq_sum_slice_inter (i : Fin (n + 1))
    (X : Finset (Ambient (n + 1))) :
    shiftCount X (coordinateAxis i) =
      ∑ t : F, (slice i X t ∩ slice i X (1 + t)).card := by
  classical
  have hf (t : F) :
      slice i (X.filter fun x => coordinateAxis i + x ∈ X) t =
        slice i X t ∩ slice i X (1 + t) := by
    ext x
    have h : (splitAxis i).symm (x, 1 + t) =
        coordinateAxis i + (splitAxis i).symm (x, t) := by
      apply (splitAxis i).injective
      simp [splitAxis_same]
    simp [← h]
  unfold shiftCount
  rw [card_eq_sum_slices i]
  simp_rw [hf]

private theorem axisLoss_eq_slice_spread (i : Fin (n + 1)) {X : Finset (Ambient (n + 1))}
    (hX : CoordinateDownset X) :
    axisLoss X i = (slice i X 0).card - (slice i X 2).card := by
  have h10 : slice i X 1 ⊆ slice i X 0 := slice_antitone i hX (by decide)
  have h21 : slice i X 2 ⊆ slice i X 1 := slice_antitone i hX (by decide)
  unfold axisLoss
  rw [card_eq_sum_slices i, shiftCount_eq_sum_slice_inter i, ternary_sum, ternary_sum]
  rw [show (1 + 0 : F) = 1 by decide, show (1 + 1 : F) = 2 by decide,
    show (1 + 2 : F) = 0 by decide, inter_eq_right.mpr h10, inter_eq_right.mpr h21,
    inter_eq_left.mpr (h21.trans h10)]
  omega

private theorem basisLoss_eq_axis_add_slice_losses (i : Fin (n + 1))
    (X : Finset (Ambient (n + 1))) :
    basisLoss X coordinateAxis =
      axisLoss X i + ∑ t : F, basisLoss (slice i X t) coordinateAxis := by
  rw [basisLoss_eq_sum_axes, Fin.sum_univ_succAbove _ i]
  congr 1
  change basisLoss X (fun j : Fin n => coordinateAxis (i.succAbove j)) = _
  exact basisLoss_eq_sum_fibers (splitAxis i) X _ coordinateAxis (splitAxis_other i)

private theorem cyclicOverlap_le_mass (T : Sections n) :
    cyclicOverlap T ≤ ∑ s, (T s).card := by
  rw [Fin.sum_univ_three]
  exact Nat.add_le_add
    (Nat.add_le_add (card_le_card inter_subset_left) (card_le_card inter_subset_left))
    (card_le_card inter_subset_left)

theorem sectionRange_le_transverseLoss (T : Sections n) :
    MixedMass.spread ((T 0).card, (T 1).card, (T 2).card) ≤ transverseLoss T := by
  have hmin (X Y : Finset (Ambient n)) : (X ∩ Y).card ≤ min X.card Y.card :=
    le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have h01 := hmin (T 0) (T 1)
  have h12 := hmin (T 1) (T 2)
  have h20 := hmin (T 2) (T 0)
  rw [transverseLoss, Fin.sum_univ_three]
  unfold cyclicOverlap MixedMass.spread
  dsimp
  omega

private theorem transverseLoss_eq_sum_slice_losses (i : Fin (n + 1)) (T : Sections (n + 1)) :
    transverseLoss T = ∑ t : F, transverseLoss (fun s => slice i (T s) t) := by
  have hinter (X Y : Finset (Ambient (n + 1))) (t : F) :
      slice i (X ∩ Y) t = slice i X t ∩ slice i Y t := by
    ext x
    simp
  have hmass : (∑ s, (T s).card) = ∑ t : F, ∑ s, (slice i (T s) t).card := by
    simp_rw [card_eq_sum_slices i (T _)]
    exact sum_comm
  have hoverlap :
      cyclicOverlap T = ∑ t : F, cyclicOverlap (fun s => slice i (T s) t) := by
    unfold cyclicOverlap
    simp_rw [card_eq_sum_slices i (T _ ∩ T _), hinter, sum_add_distrib]
  unfold transverseLoss
  rw [hmass, hoverlap]
  exact (sum_tsub_distrib _ (fun t _ => cyclicOverlap_le_mass (fun s => slice i (T s) t))).symm

/-- All three rows use the same levels in reverse representative order, so their
masses are increasing whenever their sections are coordinate downsets. -/
noncomputable def sliceMasses (i : Fin (n + 1)) (X : Finset (Ambient (n + 1))) :
    MixedMass.Triple :=
  ((slice i X 2).card, (slice i X 1).card, (slice i X 0).card)

theorem column_ranges_le_transverseLoss (i : Fin (n + 1)) (T : Sections (n + 1)) :
    MixedMass.vertical (sliceMasses i (T 0)) (sliceMasses i (T 1)) (sliceMasses i (T 2))
      ≤ transverseLoss T := by
  have h := sum_le_sum (s := (univ : Finset F))
    (fun t _ => sectionRange_le_transverseLoss (fun s => slice i (T s) t))
  rw [← transverseLoss_eq_sum_slice_losses i] at h
  rw [ternary_sum] at h
  dsimp only [MixedMass.vertical, sliceMasses]
  omega

-- These two checks identify the certificate's profile encodings with the proved
-- occupancy profiles on their exact domains.
private theorem p3_eq_profileThree (k : ℕ) (hk : k ≤ 27) :
    MixedMass.p3 k = profileThree k := by
  have h : ∀ j : Fin 28, MixedMass.p3 j.val = profileThree j.val := by decide +kernel
  exact h ⟨k, by omega⟩

private theorem p4_eq_profileFour (k : ℕ) (hk : k ≤ 81) :
    MixedMass.p4 k = profileFour k := by
  have h : ∀ j : Fin 82, MixedMass.p4 j.val = profileFour j.val := by decide +kernel
  exact h ⟨k, by omega⟩

private theorem sliceMasses_admissible (i : Fin 4) {X : Finset (Ambient 4)}
    (hX : CoordinateDownset X) (hcap : axisLoss X i ≤ 24) :
    (sliceMasses i X, axisLoss X i) ∈
      MixedMass.sections X.card (basisLoss X coordinateAxis) := by
  let a := (slice i X 2).card
  let b := (slice i X 1).card
  let c := (slice i X 0).card
  have hab : a ≤ b := card_le_card (slice_antitone i hX (by decide))
  have hbc : b ≤ c := card_le_card (slice_antitone i hX (by decide))
  have hc : c ≤ 27 := slice_card_le i X 0
  have hl : axisLoss X i = c - a := axisLoss_eq_slice_spread i hX
  have hmass : X.card = a + b + c := by
    rw [card_eq_sum_slices i, ternary_sum]
    dsimp [a, b, c]
    omega
  have hcost : MixedMass.sectionsCost (a, b, c) (c - a) ≤ basisLoss X coordinateAxis := by
    rw [basisLoss_eq_axis_add_slice_losses i, ternary_sum, hl]
    change c - a + MixedMass.p3 a + MixedMass.p3 b + MixedMass.p3 c ≤ _
    rw [p3_eq_profileThree a (by omega), p3_eq_profileThree b (by omega), p3_eq_profileThree c hc]
    have ha := coordinateBasisLoss_three (slice i X 2)
    have hb := coordinateBasisLoss_three (slice i X 1)
    have hc' := coordinateBasisLoss_three (slice i X 0)
    change profileThree a ≤ _ at ha
    change profileThree b ≤ _ at hb
    change profileThree c ≤ _ at hc'
    omega
  change ((a, b, c), axisLoss X i) ∈ _
  rw [hl, hmass]
  exact MixedMass.sections_complete hab hbc hc (hl ▸ hcap) hcost

def lossVector (T : Sections 4) (i : Fin 4) : MixedMass.Triple :=
  (axisLoss (T 0) i, axisLoss (T 1) i, axisLoss (T 2) i)

def lossTotals (T : Sections 4) : MixedMass.Triple :=
  (basisLoss (T 0) coordinateAxis, basisLoss (T 1) coordinateAxis,
    basisLoss (T 2) coordinateAxis)

private theorem lossTotals_eq_fourSum (T : Sections 4) :
    lossTotals T =
      MixedMass.FourSum (lossVector T 0) (lossVector T 1) (lossVector T 2) (lossVector T 3) := by
  simp only [lossTotals, lossVector, basisLoss_eq_sum_axes, Fin.sum_univ_four, MixedMass.FourSum,
    MixedMass.add, add_assoc]

private theorem admitsDirection (T : Sections 4) (i : Fin 4)
    (hdown : ∀ s, CoordinateDownset (T s))
    (hcap : ∑ s, axisLoss (T s) i ≤ 24) (htrans : transverseLoss T ≤ 24) :
    MixedMass.AdmitsDirection ((T 0).card, (T 1).card, (T 2).card)
      (lossTotals T) (lossVector T i) := by
  rw [Fin.sum_univ_three] at hcap
  refine ⟨sliceMasses i (T 0), sliceMasses i (T 1), sliceMasses i (T 2), ?_⟩
  exact ⟨sliceMasses_admissible i (hdown 0) (by omega),
    sliceMasses_admissible i (hdown 1) (by omega),
    sliceMasses_admissible i (hdown 2) (by omega), hcap,
    (column_ranges_le_transverseLoss i T).trans htrans⟩

/-- On aligned downsets the geometric caps supply every hypothesis of the
checked arithmetic implication. -/
private theorem only_pattern_of_downsets (T : Sections 4) {m u v : ℕ}
    (hm : m ≤ 40) (huv : u ≤ v) (hv : v ≤ 40)
    (h0 : (T 0).card = 81 - m) (h1 : (T 1).card = u) (h2 : (T 2).card = v)
    (hdown : ∀ s, CoordinateDownset (T s))
    (hcap : ∀ i, ∑ s, axisLoss (T s) i ≤ 24) (htrans : transverseLoss T ≤ 24) :
    (81 - m, u, v) = (42, 18, 18) ∧ lossTotals T = (39, 27, 27) ∧
      MixedMass.isExceptional (lossVector T 0, lossVector T 1, lossVector T 2,
        lossVector T 3) = true := by
  have hspread : 81 - m - u ≤ 24 := by
    have h := (sectionRange_le_transverseLoss T).trans htrans
    rw [h0, h1, h2] at h
    dsimp [MixedMass.spread] at h
    omega
  have hlo' (s : Fin 3) : MixedMass.p4 (T s).card ≤ basisLoss (T s) coordinateAxis := by
    rw [p4_eq_profileFour _ (by simpa using (T s).card_le_univ)]
    exact coordinateBasisLoss_four (T s)
  have hlo : MixedMass.le (MixedMass.lower (81 - m, u, v)) (lossTotals T) = true := by
    rw [← h0, ← h1, ← h2]
    simp [lossTotals, MixedMass.lower, MixedMass.le, hlo']
  have hbudget : MixedMass.sum (lossTotals T) ≤ 96 := by
    have h (i : Fin 4) := hcap i
    simp only [Fin.sum_univ_three] at h
    have hh0 := h 0
    have hh1 := h 1
    have hh2 := h 2
    have hh3 := h 3
    simp only [lossTotals, MixedMass.sum, basisLoss_eq_sum_axes, Fin.sum_univ_four]
    omega
  have hdir (i : Fin 4) : MixedMass.AdmitsDirection (81 - m, u, v)
      (lossTotals T) (lossVector T i) := by
    rw [← h0, ← h1, ← h2]
    exact admitsDirection T i hdown (hcap i) htrans
  rw [lossTotals_eq_fourSum T] at hlo hbudget hdir ⊢
  exact MixedMass.only_pattern hm huv hv hspread hlo hbudget (hdir 0) (hdir 1) (hdir 2) (hdir 3)

/-- With the majority section first and minority sections ordered by mass, the
geometric caps force the certified exceptional pattern on the compressed grid. -/
private theorem compressed_only_pattern (T : Sections 4) {m u v : ℕ}
    (hm : m ≤ 40) (huv : u ≤ v) (hv : v ≤ 40)
    (h0 : (T 0).card = 81 - m) (h1 : (T 1).card = u) (h2 : (T 2).card = v)
    (hcap : ∀ i, ∑ s, axisLoss (T s) i ≤ 24) (htrans : transverseLoss T ≤ 24) :
    ∃ steps : List (Fin 4),
      let U := steps.foldl compressSections T
      (∀ s, CoordinateDownset (U s)) ∧
      (∀ s, (U s).card = (T s).card) ∧
      (81 - m, u, v) = (42, 18, 18) ∧ lossTotals U = (39, 27, 27) ∧
      MixedMass.isExceptional (lossVector U 0, lossVector U 1, lossVector U 2,
        lossVector U 3) = true := by
  obtain ⟨steps, hdown, hcard, haxis, _, htrans', _⟩ := exists_coordinateDownsets T
  exact ⟨steps, hdown, hcard, only_pattern_of_downsets _ hm huv hv
    ((hcard 0).trans h0) ((hcard 1).trans h1) ((hcard 2).trans h2) hdown
    (fun i => (sum_le_sum fun s _ => haxis s i).trans (hcap i)) (htrans'.trans htrans)⟩

/-- The exceptional pattern follows directly from the five actual shift losses on
the aligned rank-five product. -/
theorem compressed_only_pattern_of_product (B : Finset (Ambient 4 × F)) {m u v : ℕ}
    (hm : m ≤ 40) (huv : u ≤ v) (hv : v ≤ 40)
    (h0 : ((productSections B) 0).card = 81 - m)
    (h1 : ((productSections B) 1).card = u) (h2 : ((productSections B) 2).card = v)
    (hcap : ∀ i : Fin 4, B.card - shiftCount B (coordinateAxis i, 0) ≤ 24)
    (htrans : B.card - shiftCount B (0, 1) ≤ 24) :
    ∃ steps : List (Fin 4),
      let U := steps.foldl compressSections (productSections B)
      (∀ s, CoordinateDownset (U s)) ∧
      (∀ s, (U s).card = ((productSections B) s).card) ∧
      (81 - m, u, v) = (42, 18, 18) ∧ lossTotals U = (39, 27, 27) ∧
      MixedMass.isExceptional (lossVector U 0, lossVector U 1, lossVector U 2,
        lossVector U 3) = true :=
  compressed_only_pattern (productSections B) hm huv hv h0 h1 h2
    (fun i => (sum_axisLoss_productSections B i).trans_le (hcap i))
    ((transverseLoss_productSections B).trans_le htrans)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

end

section

open Finset
open scoped BigOperators

set_option autoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open TwentyFourToTwentySeven.FiberOccupancy

variable {n : ℕ}

private theorem coordinateDownset_slice (i : Fin (n + 1)) {X : Finset (Ambient (n + 1))}
    (hX : CoordinateDownset X) (t : F) : CoordinateDownset (slice i X t) := by
  intro x y hx hxy
  simp only [slice, mem_productFiber] at hx ⊢
  apply hX hx
  intro k
  rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨j, rfl⟩
  · subst k
    change (@Fin.insertNth n (fun _ => F) i t y i).val ≤
      (@Fin.insertNth n (fun _ => F) i t x i).val
    simp only [Fin.insertNth_apply_same, le_refl]
  · change (@Fin.insertNth n (fun _ => F) i t y (i.succAbove j)).val ≤
      (@Fin.insertNth n (fun _ => F) i t x (i.succAbove j)).val
    simpa only [Fin.insertNth_apply_succAbove] using hxy j

private theorem axisLoss_eq_sum_slice_axisLoss (i : Fin (n + 1))
    (X : Finset (Ambient (n + 1))) (j : Fin n) :
    axisLoss X (i.succAbove j) = ∑ t : F, axisLoss (slice i X t) j := by
  unfold axisLoss
  rw [card_eq_sum_slices i,
    shiftCount_eq_sum_productFibers (splitAxis i) X _ _ (splitAxis_other i j)]
  exact (sum_tsub_distrib _ (fun t _ => shiftCount_le_card (slice i X t) (coordinateAxis j))).symm

/-- A zero-loss direction in an eighteen-point downset has three equal six-point
slices. The other losses divide by three. -/
private theorem six_point_downset_of_eighteen {X : Finset (Ambient 4)} (i : Fin 4)
    (hX : CoordinateDownset X) (hmass : X.card = 18) (hzero : axisLoss X i = 0)
    (hother : ∀ j : Fin 4, j ≠ i → axisLoss X j = 9) :
    ∃ Y : Finset (Ambient 3), CoordinateDownset Y ∧ Y.card = 6 ∧
      ∀ j : Fin 3, axisLoss Y j = 3 := by
  have h10 := slice_antitone i hX (t := 0) (u := 1) (by decide)
  have h21 := slice_antitone i hX (t := 1) (u := 2) (by decide)
  have h10card := card_le_card h10
  have h21card := card_le_card h21
  rw [axisLoss_eq_slice_spread i hX] at hzero
  have heq10 : slice i X 1 = slice i X 0 :=
    eq_of_subset_of_card_le h10 (by omega)
  have heq20 : slice i X 2 = slice i X 0 :=
    eq_of_subset_of_card_le (h21.trans h10) (by omega)
  rw [card_eq_sum_slices i, ternary_sum, heq10, heq20] at hmass
  refine ⟨slice i X 0, coordinateDownset_slice i hX 0, by omega, ?_⟩
  intro j
  have hj := hother (i.succAbove j) (Fin.succAbove_ne i j)
  rw [axisLoss_eq_sum_slice_axisLoss i X j, ternary_sum, heq10, heq20] at hj
  omega

private theorem rankOne_axisLoss {X : Finset (Ambient 1)} (hX : CoordinateDownset X) :
    axisLoss X 0 = if X.card = 1 ∨ X.card = 2 then 1 else 0 := by
  have h10 := card_le_card (slice_antitone (0 : Fin 1) hX (t := 0) (u := 1) (by decide))
  have h21 := card_le_card (slice_antitone (0 : Fin 1) hX (t := 1) (u := 2) (by decide))
  have hbound : (slice (0 : Fin 1) X 0).card ≤ 1 := slice_card_le (0 : Fin 1) X 0
  rw [axisLoss_eq_slice_spread (0 : Fin 1) hX, card_eq_sum_slices (0 : Fin 1), ternary_sum]
  split <;> omega

private theorem rankTwo_small_lower {X : Finset (Ambient 2)} (hX : CoordinateDownset X) :
    (X.card = 1 → 2 ≤ basisLoss X coordinateAxis) ∧
      (X.card = 4 → 4 ≤ basisLoss X coordinateAxis) := by
  let i : Fin 2 := 0
  let a := (slice i X 2).card
  let b := (slice i X 1).card
  let c := (slice i X 0).card
  have hab : a ≤ b := card_le_card (slice_antitone i hX (by decide))
  have hbc : b ≤ c := card_le_card (slice_antitone i hX (by decide))
  have hc : c ≤ 3 := slice_card_le i X 0
  have hmass : X.card = a + b + c := by
    rw [card_eq_sum_slices i, ternary_sum]
    dsimp only [a, b, c]
    omega
  have hl (t : F) : basisLoss (slice i X t) coordinateAxis =
      if (slice i X t).card = 1 ∨ (slice i X t).card = 2 then 1 else 0 := by
    rw [basisLoss_eq_sum_axes, Fin.sum_univ_one, rankOne_axisLoss (coordinateDownset_slice i hX t)]
  have hcost : basisLoss X coordinateAxis = MixedMass.p2row a b c := by
    rw [basisLoss_eq_axis_add_slice_losses i, axisLoss_eq_slice_spread i hX, ternary_sum]
    simp only [hl, MixedMass.p2row, a, b, c]
    ac_rfl
  rw [hmass, hcost]
  exact MixedMass.rank_two_small hab hbc hc

/-- The two possible rows force either even remaining losses or a combined
remaining loss of at least eight. -/
private theorem six_point_downset_impossible {X : Finset (Ambient 3)}
    (hX : CoordinateDownset X) (hmass : X.card = 6) (hloss : ∀ j : Fin 3, axisLoss X j = 3) :
    False := by
  let i : Fin 3 := 0
  let a := (slice i X 2).card
  let b := (slice i X 1).card
  let c := (slice i X 0).card
  have h10 := slice_antitone i hX (t := 0) (u := 1) (by decide)
  have hab : a ≤ b := card_le_card (slice_antitone i hX (by decide))
  have hbc : b ≤ c := card_le_card h10
  have hsum : a + b + c = 6 := by
    rw [card_eq_sum_slices i, ternary_sum] at hmass
    dsimp only [a, b, c]
    omega
  have hspread : c - a = 3 := (axisLoss_eq_slice_spread i hX).symm.trans (hloss i)
  rcases MixedMass.six_point_slice hab hbc hsum hspread with hrow | hrow
  · simp only [Prod.mk.injEq] at hrow
    have hempty : slice i X 2 = ∅ := card_eq_zero.mp hrow.1
    have heq : slice i X 1 = slice i X 0 :=
      eq_of_subset_of_card_le h10 (hrow.2.2.trans hrow.2.1.symm).le
    have heven (j : Fin 2) : axisLoss X (i.succAbove j) = 2 * axisLoss (slice i X 0) j := by
      have hz : axisLoss (∅ : Finset (Ambient 2)) j = 0 := by simp [axisLoss]
      rw [axisLoss_eq_sum_slice_axisLoss i X, ternary_sum, heq, hempty, hz, Nat.add_zero, two_mul]
    have hj := (heven 0).symm.trans (hloss (i.succAbove 0))
    omega
  · simp only [Prod.mk.injEq] at hrow
    have hlo0 := (rankTwo_small_lower (coordinateDownset_slice i hX 0)).2 hrow.2.2
    have hlo1 := (rankTwo_small_lower (coordinateDownset_slice i hX 1)).1 hrow.2.1
    have hlo2 := (rankTwo_small_lower (coordinateDownset_slice i hX 2)).1 hrow.1
    have htotal := basisLoss_eq_axis_add_slice_losses i X
    simp only [basisLoss_eq_sum_axes X, Fin.sum_univ_three, hloss, ternary_sum] at htotal
    omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

end

section

open Finset

set_option autoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy

/-- An exceptional downset family would have an eighteen-point section whose
zero-loss axis yields a six-point downset with loss three along every axis. -/
theorem exceptional_downsets_impossible (U : Sections 4)
    (hdown : ∀ s, CoordinateDownset (U s))
    (hsizes : ((U 0).card, (U 1).card, (U 2).card) = (42, 18, 18))
    (_htotals : lossTotals U = (39, 27, 27))
    (hpattern : MixedMass.isExceptional
      (lossVector U 0, lossVector U 1, lossVector U 2, lossVector U 3) = true) : False := by
  have hmass : (U 1).card = 18 := congrArg (fun sizes : MixedMass.Triple => sizes.2.1) hsizes
  obtain ⟨i, hzero, hother⟩ : ∃ i : Fin 4, axisLoss (U 1) i = 0 ∧
      ∀ j : Fin 4, j ≠ i → axisLoss (U 1) j = 9 := by
    simp only [MixedMass.isExceptional, Bool.or_eq_true, beq_iff_eq] at hpattern
    rcases hpattern with ((h | h) | h) | h
    case' inl.inl.inl => refine ⟨0, ?_, ?_⟩
    case' inl.inl.inr => refine ⟨1, ?_, ?_⟩
    case' inl.inr => refine ⟨2, ?_, ?_⟩
    case' inr => refine ⟨3, ?_, ?_⟩
    all_goals
      simp only [lossVector, Prod.mk.injEq] at h
      first
      | tauto
      | intro j hj
        fin_cases j <;> first | exact (hj rfl).elim | tauto
  obtain ⟨Y, hY, hYmass, hYloss⟩ :=
    six_point_downset_of_eighteen i (hdown 1) hmass hzero hother
  exact six_point_downset_impossible hY hYmass hYloss

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

end
