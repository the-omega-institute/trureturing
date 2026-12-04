/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixStability
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cap twenty-five forces ambient stability of rank-four majority rounding. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedRows
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedCertificate
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveStability
import Mathlib.Data.Fin.Tuple.Sort
import Batteries.Tactic.OpenPrivate

open Finset
open BitVec
open D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25
open D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.FiberOccupancy
open private Residue25.slice coordinateDownset_slice axisLoss_eq_sum_slice_axisLoss rankOne_axisLoss
  slice_antitone axisLoss_eq_slice_spread basisLoss_eq_axis_add_slice_losses
  card_eq_sum_slices slice_card_le lossTotals_eq_fourSum from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

private def BitSubset (x y : Nat) : Prop :=
  ∀ i, x.testBit i = true → y.testBit i = true

private theorem bitSubset_below {x y : Slice} (h : BitSubset x.bits y.bits) :
    below x y = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hi : x.bits.testBit i
  · rfl
  · simp [h i hi]

private theorem concat_mono {a b c a' b' c' shift : Nat}
    (ha : BitSubset a a') (hb : BitSubset b b') (hc : BitSubset c c') :
    BitSubset (a ||| (b <<< shift) ||| (c <<< (shift*2)))
      (a' ||| (b' <<< shift) ||| (c' <<< (shift*2))) := by
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true]
  rintro ((h | ⟨hi,h⟩) | ⟨hi,h⟩)
  · exact Or.inl (Or.inl (ha i h))
  · exact Or.inl (Or.inr ⟨hi,hb _ h⟩)
  · exact Or.inr ⟨hi,hc _ h⟩

private theorem height_mono {a b : Nat} (h : a ≤ b) : BitSubset (2^a-1) (2^b-1) := by
  intro i
  simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

private noncomputable def encodeTwo (X : Finset (Ambient 2)) : Slice :=
  let a := (Residue25.slice (1 : Fin 2) X 0).card
  let b := (Residue25.slice (1 : Fin 2) X 1).card
  let c := (Residue25.slice (1 : Fin 2) X 2).card
  ⟨(2^a-1) ||| ((2^b-1) <<< 3) ||| ((2^c-1) <<< 6),
    a+b+c, partialLine a+partialLine b+partialLine c, a-c, 0⟩

private theorem slice_subset_of_subset {n : Nat} (i : Fin (n+1)) (t : F)
    {X Y : Finset (Ambient (n+1))} (h : X ⊆ Y) :
    Residue25.slice i X t ⊆ Residue25.slice i Y t := by
  intro p hp
  simp only [Residue25.slice, mem_productFiber] at hp ⊢
  exact h hp

private theorem encodeTwo_mono {X Y : Finset (Ambient 2)} (h : X ⊆ Y) :
    BitSubset (encodeTwo X).bits (encodeTwo Y).bits :=
  concat_mono (shift := 3)
    (height_mono (card_le_card (slice_subset_of_subset 1 0 h)))
    (height_mono (card_le_card (slice_subset_of_subset 1 1 h)))
    (height_mono (card_le_card (slice_subset_of_subset 1 2 h)))

private theorem encodeTwo_mem {X : Finset (Ambient 2)} (h : CoordinateDownset X) :
    encodeTwo X ∈ rankTwo := by
  exact rankTwo_complete (slice_card_le (1 : Fin 2) X 0)
    (card_le_card (slice_antitone 1 h (t := 0) (u := 1) (by decide)))
    (card_le_card (slice_antitone 1 h (t := 1) (u := 2) (by decide)))

private theorem encodeTwo_mass (X : Finset (Ambient 2)) : (encodeTwo X).mass = X.card := by
  rw [card_eq_sum_slices (1 : Fin 2), ternary_sum]
  rfl

private theorem encodeTwo_dx {X : Finset (Ambient 2)} (h : CoordinateDownset X) :
    (encodeTwo X).dx = axisLoss X 0 := by
  rw [show (0 : Fin 2) = (1 : Fin 2).succAbove 0 by decide,
    axisLoss_eq_sum_slice_axisLoss, ternary_sum]
  have hl (t : F) : axisLoss (Residue25.slice (1 : Fin 2) X t) 0 =
      partialLine (Residue25.slice (1 : Fin 2) X t).card := by
    rw [rankOne_axisLoss (coordinateDownset_slice 1 h t)]
    simp [partialLine]
  simp only [hl, encodeTwo]

private theorem encodeTwo_dy {X : Finset (Ambient 2)} (h : CoordinateDownset X) :
    (encodeTwo X).dy = axisLoss X 1 :=
  (axisLoss_eq_slice_spread 1 h).symm

private noncomputable def encodeThree (X : Finset (Ambient 3)) : Slice :=
  let a := encodeTwo (Residue25.slice (2 : Fin 3) X 0)
  let b := encodeTwo (Residue25.slice (2 : Fin 3) X 1)
  let c := encodeTwo (Residue25.slice (2 : Fin 3) X 2)
  ⟨a.bits ||| (b.bits <<< 9) ||| (c.bits <<< 18), a.mass+b.mass+c.mass,
    a.dx+b.dx+c.dx, a.dy+b.dy+c.dy, a.mass-c.mass⟩

private theorem encodeThree_mono {X Y : Finset (Ambient 3)} (h : X ⊆ Y) :
    BitSubset (encodeThree X).bits (encodeThree Y).bits :=
  concat_mono (shift := 9)
    (encodeTwo_mono (slice_subset_of_subset 2 0 h))
    (encodeTwo_mono (slice_subset_of_subset 2 1 h))
    (encodeTwo_mono (slice_subset_of_subset 2 2 h))

private theorem encodeThree_mem {X : Finset (Ambient 3)} (h : CoordinateDownset X) :
    encodeThree X ∈ rankThree := by
  exact rankThree_complete
    (encodeTwo_mem (coordinateDownset_slice 2 h 0))
    (encodeTwo_mem (coordinateDownset_slice 2 h 1))
    (encodeTwo_mem (coordinateDownset_slice 2 h 2))
    (bitSubset_below (encodeTwo_mono (slice_antitone 2 h (t := 0) (u := 1) (by decide))))
    (bitSubset_below (encodeTwo_mono (slice_antitone 2 h (t := 1) (u := 2) (by decide))))

private theorem encodeThree_mass (X : Finset (Ambient 3)) : (encodeThree X).mass = X.card := by
  rw [card_eq_sum_slices (2 : Fin 3), ternary_sum]
  simp only [encodeThree, encodeTwo_mass]

private theorem encodeThree_dx {X : Finset (Ambient 3)} (h : CoordinateDownset X) :
    (encodeThree X).dx = axisLoss X 0 := by
  rw [show (0 : Fin 3) = (2 : Fin 3).succAbove 0 by decide,
    axisLoss_eq_sum_slice_axisLoss, ternary_sum]
  simp only [encodeThree, encodeTwo_dx (coordinateDownset_slice 2 h _)]

private theorem encodeThree_dy {X : Finset (Ambient 3)} (h : CoordinateDownset X) :
    (encodeThree X).dy = axisLoss X 1 := by
  rw [show (1 : Fin 3) = (2 : Fin 3).succAbove 1 by decide,
    axisLoss_eq_sum_slice_axisLoss, ternary_sum]
  simp only [encodeThree, encodeTwo_dy (coordinateDownset_slice 2 h _)]

private theorem encodeThree_dz {X : Finset (Ambient 3)} (h : CoordinateDownset X) :
    (encodeThree X).dz = axisLoss X 2 := by
  simp only [encodeThree, encodeTwo_mass, axisLoss_eq_slice_spread 2 h]

/-- Every rank-four coordinate downset is represented by the geometry certificate
in its given coordinate order. -/
private theorem nestedProfile_of_downset {X : Finset (Ambient 4)} (h : CoordinateDownset X) :
    NestedProfile (X.card, axisLoss X 0, axisLoss X 1, axisLoss X 2, axisLoss X 3) := by
  let i : Fin 4 := 3
  have hdown (t : F) := coordinateDownset_slice i h t
  have h10 := slice_antitone i h (t := 0) (u := 1) (by decide)
  have h21 := slice_antitone i h (t := 1) (u := 2) (by decide)
  refine ⟨encodeThree (Residue25.slice i X 0), encodeThree (Residue25.slice i X 1), encodeThree (Residue25.slice i X 2),
    encodeThree_mem (hdown 0), encodeThree_mem (hdown 1), encodeThree_mem (hdown 2),
    ?_, ?_, ?_, bitSubset_below (encodeThree_mono h10), bitSubset_below (encodeThree_mono h21), ?_⟩
  · rw [encodeThree_mass]
    have := slice_card_le i X 0
    omega
  · simpa only [encodeThree_mass] using card_le_card h10
  · simpa only [encodeThree_mass] using card_le_card h21
  simp only [encodeThree_mass, encodeThree_dx (hdown _), encodeThree_dy (hdown _),
    encodeThree_dz (hdown _), Prod.mk.injEq]
  refine ⟨(card_eq_sum_slices i X).trans (ternary_sum _), ?_, ?_, ?_, axisLoss_eq_slice_spread i h⟩
  · rw [show (0 : Fin 4) = i.succAbove 0 by decide, axisLoss_eq_sum_slice_axisLoss, ternary_sum]
  · rw [show (1 : Fin 4) = i.succAbove 1 by decide, axisLoss_eq_sum_slice_axisLoss, ternary_sum]
  · rw [show (2 : Fin 4) = i.succAbove 2 by decide, axisLoss_eq_sum_slice_axisLoss, ternary_sum]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

open Finset
open scoped BigOperators

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open LowResidues

open TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy

private theorem cap25_p3 (k : ℕ) (hk : k ≤ 27) : Distance26Mixed.p3 k = profileThree k := by
  have h : ∀ j : Fin 28, Distance26Mixed.p3 j.val = profileThree j.val := by decide +kernel
  exact h ⟨k, by omega⟩

private theorem cap25_p4 (k : ℕ) (hk : k ≤ 81) : Distance26Mixed.p4 k = profileFour k := by
  have h : ∀ j : Fin 82, Distance26Mixed.p4 j.val = profileFour j.val := by decide +kernel
  exact h ⟨k, by omega⟩

private theorem cap25_sliceMasses (i : Fin 4) {X : Finset (Ambient 4)}
    (hX : CoordinateDownset X) (hcap : axisLoss X i ≤ 25) :
    (sliceMasses i X, axisLoss X i) ∈ Distance26Mixed.sections X.card (basisLoss X coordinateAxis) := by
  let a := (Residue25.slice i X 2).card
  let b := (Residue25.slice i X 1).card
  let c := (Residue25.slice i X 0).card
  have hab : a ≤ b := card_le_card (slice_antitone i hX (by decide))
  have hbc : b ≤ c := card_le_card (slice_antitone i hX (by decide))
  have hc : c ≤ 27 := slice_card_le i X 0
  have hl : axisLoss X i = c - a := axisLoss_eq_slice_spread i hX
  have hmass : X.card = a + b + c := by
    rw [card_eq_sum_slices i, ternary_sum]
    dsimp [a, b, c]
    omega
  have hcost : Distance26Mixed.sectionsCost (a,b,c) (c-a) ≤ basisLoss X coordinateAxis := by
    rw [basisLoss_eq_axis_add_slice_losses i, ternary_sum, hl]
    change c-a + Distance26Mixed.p3 a + Distance26Mixed.p3 b + Distance26Mixed.p3 c ≤ _
    rw [cap25_p3 a (by omega), cap25_p3 b (by omega), cap25_p3 c hc]
    have ha := coordinateBasisLoss_three (Residue25.slice i X 2)
    have hb := coordinateBasisLoss_three (Residue25.slice i X 1)
    have hc' := coordinateBasisLoss_three (Residue25.slice i X 0)
    change profileThree a ≤ _ at ha
    change profileThree b ≤ _ at hb
    change profileThree c ≤ _ at hc'
    omega
  change ((a,b,c), axisLoss X i) ∈ _
  rw [hl, hmass]
  exact Distance26Mixed.sections_complete hab hbc hc (hl ▸ hcap) hcost

private theorem cap25_admitsDirection (T : Sections 4) (i : Fin 4)
    (hdown : ∀ s, CoordinateDownset (T s))
    (hcap : ∑ s, axisLoss (T s) i ≤ 25) (htrans : transverseLoss T ≤ 25) :
    Distance26Mixed.AdmitsDirection ((T 0).card, (T 1).card, (T 2).card) (lossTotals T)
      (lossVector T i) := by
  rw [Fin.sum_univ_three] at hcap
  refine ⟨sliceMasses i (T 0), sliceMasses i (T 1), sliceMasses i (T 2), ?_⟩
  exact ⟨cap25_sliceMasses i (hdown 0) (by omega),
    cap25_sliceMasses i (hdown 1) (by omega),
    cap25_sliceMasses i (hdown 2) (by omega), hcap,
    (column_ranges_le_transverseLoss i T).trans htrans⟩

private def permuteAxes {n : ℕ} (e : Equiv.Perm (Fin n)) : Ambient n ≃+ Ambient n where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp
  map_add' _ _ := rfl

private theorem permuteAxes_axis {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    permuteAxes e (coordinateAxis (e i)) = coordinateAxis i := by
  funext j
  change (Pi.single (e i) (1 : F) : Ambient n) (e j) = (Pi.single i (1 : F) : Ambient n) j
  simp [Pi.single_apply, e.injective.eq_iff]

private noncomputable def permuteSections {n : ℕ} (e : Equiv.Perm (Fin n)) (T : Sections n) :
    Sections n := fun s => (T s).map (permuteAxes e).toEquiv.toEmbedding

private theorem permuteSections_down {n : ℕ} (e : Equiv.Perm (Fin n)) (T : Sections n)
    (h : ∀ s, CoordinateDownset (T s)) : ∀ s, CoordinateDownset (permuteSections e T s) := by
  intro s x y hx hxy
  simp only [permuteSections, mem_map_equiv] at hx ⊢
  apply h s hx
  intro j
  exact hxy (e.symm j)

private theorem permuteSections_card {n : ℕ} (e : Equiv.Perm (Fin n)) (T : Sections n)
    (s : Fin 3) : (permuteSections e T s).card = (T s).card := card_map _

private theorem permuteSections_loss {n : ℕ} (e : Equiv.Perm (Fin n)) (T : Sections n)
    (s : Fin 3) (i : Fin n) : axisLoss (permuteSections e T s) i = axisLoss (T s) (e i) := by
  change ((T s).map (permuteAxes e).toEquiv.toEmbedding).card -
    shiftCount ((T s).map (permuteAxes e).toEquiv.toEmbedding) (coordinateAxis i) = _
  rw [card_map, ← permuteAxes_axis e i, shiftCount_map]
  rfl

private theorem permuteSections_transverse {n : ℕ} (e : Equiv.Perm (Fin n)) (T : Sections n) :
    transverseLoss (permuteSections e T) = transverseLoss T := by
  classical
  unfold transverseLoss cyclicOverlap
  simp only [permuteSections, ← map_inter, card_map]

/-- The cap-25 row certificate rules out three compressed sections with mixed majorities. -/
private theorem cap25_downsets_of_certificate
    (checked : ∀ m < 41, (Distance26Mixed.occupancies m).all Distance26Mixed.checkSize = true)
    (T : Sections 4) {m u v : ℕ} (hm : m ≤ 40) (huv : u ≤ v) (hv : v ≤ 40)
    (h0 : (T 0).card = 81-m) (h1 : (T 1).card = u) (h2 : (T 2).card = v)
    (hdown : ∀ s, CoordinateDownset (T s))
    (hcap : ∀ i, ∑ s, axisLoss (T s) i ≤ 25) (htrans : transverseLoss T ≤ 25) : False := by
  let e := Tuple.sort (axisLoss (T 1))
  let U := permuteSections e T
  have hU0 : (U 0).card = 81-m := (permuteSections_card e T 0).trans h0
  have hU1 : (U 1).card = u := (permuteSections_card e T 1).trans h1
  have hU2 : (U 2).card = v := (permuteSections_card e T 2).trans h2
  have hUd := permuteSections_down e T hdown
  have hUc (i : Fin 4) : (∑ s, axisLoss (U s) i) ≤ 25 := by
    simp_rw [U, permuteSections_loss]
    exact hcap (e i)
  have hUt : transverseLoss U ≤ 25 := (permuteSections_transverse e T).trans_le htrans
  have hsort : Monotone (axisLoss (U 1)) := by
    intro i j hij
    simp_rw [U, permuteSections_loss]
    exact Tuple.monotone_sort (axisLoss (T 1)) hij
  have hspread : 81-m-u ≤ 25 := by
    have h := (sectionRange_le_transverseLoss U).trans hUt
    rw [hU0,hU1,hU2] at h
    dsimp [MixedMass.spread] at h
    omega
  have hlo' (s : Fin 3) : Distance26Mixed.p4 (U s).card ≤ basisLoss (U s) coordinateAxis := by
    rw [cap25_p4 _ (by simpa using (U s).card_le_univ)]
    exact coordinateBasisLoss_four (U s)
  have hlo : Distance26Mixed.le (Distance26Mixed.lower (81-m,u,v)) (lossTotals U) = true := by
    rw [← hU0, ← hU1, ← hU2]
    simp [lossTotals, Distance26Mixed.lower, Distance26Mixed.le, hlo']
  have hbudget : Distance26Mixed.sum (lossTotals U) ≤ 100 := by
    simp only [Fin.sum_univ_three] at hUc
    have w₀ := hUc 0
    have w₁ := hUc 1
    have w₂ := hUc 2
    have w₃ := hUc 3
    simp only [lossTotals, Distance26Mixed.sum, basisLoss_eq_sum_axes, Fin.sum_univ_four]
    omega
  have hdir (i : Fin 4) : Distance26Mixed.AdmitsDirection (81-m,u,v) (lossTotals U) (lossVector U i) := by
    rw [← hU0, ← hU1, ← hU2]
    exact cap25_admitsDirection U i hUd (hUc i) hUt
  have hf : lossTotals U =
      Distance26Mixed.FourSum (lossVector U 0) (lossVector U 1) (lossVector U 2) (lossVector U 3) :=
    lossTotals_eq_fourSum U
  rw [hf] at hlo hbudget hdir
  have hmem := Distance26Mixed.minority_profile_from_certificate checked hm huv hv hspread
    hlo hbudget (hdir 0) (hdir 1) (hdir 2) (hdir 3)
  apply Distance26Mixed.not_nested_of_minority_profile hmem
  have hgeom : Distance26Mixed.NestedProfile
      ((U 1).card, axisLoss (U 1) 0, axisLoss (U 1) 1, axisLoss (U 1) 2, axisLoss (U 1) 3) :=
    Distance26Mixed.nestedProfile_of_downset (hUd 1)
  rw [hU1] at hgeom
  simpa only [Distance26Mixed.minorityProfile, lossVector,
    Distance26Mixed.sortFour_of_ordered (hsort (show (0 : Fin 4) ≤ 1 by decide))
      (hsort (show (1 : Fin 4) ≤ 2 by decide)) (hsort (show (2 : Fin 4) ≤ 3 by decide))]
    using hgeom

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open LowResidues

open TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open private normalize_mixed_product orbitProduct_losses orbitProduct_mixed_of_majority_change from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveStability

/-- Five coordinate losses at most 25 force all three rank-four sections to
have the same majority status. -/
private theorem no_mixed_product_of_cap25 (B : Finset (Ambient 4 × F))
    (hcap : ∀ i : Fin 4, B.card - shiftCount B (coordinateAxis i, 0) ≤ 25)
    (htrans : B.card - shiftCount B (0, 1) ≤ 25) :
    ¬ ∃ s t, 40 < (productSections B s).card ∧ (productSections B t).card ≤ 40 := by
  intro hmixed
  obtain ⟨C, _, m, u, v, _, hm, huv, hv, h0, h1, h2, haxes, ht, _⟩ :=
    normalize_mixed_product B hmixed
  let T := productSections C
  obtain ⟨steps, hdown, hcard, haxis, _, htrans', _⟩ := exists_coordinateDownsets T
  apply cap25_downsets_of_certificate
    (fun m hm => List.all_eq_true.mp Distance26Mixed.checked_rows m (List.mem_range.mpr hm))
    (steps.foldl compressSections T) hm huv hv
    ((hcard 0).trans h0) ((hcard 1).trans h1) ((hcard 2).trans h2) hdown
  · intro i
    exact (sum_le_sum fun s _ => haxis s i).trans
      ((sum_axisLoss_productSections C i).trans_le ((haxes i).trans_le (hcap i)))
  · exact htrans'.trans ((transverseLoss_productSections C).trans_le (ht.trans_le htrans))

/-- Rank-four majority rounding is stable under every shift of loss at most 25
when all four rounding directions have loss at most 25. -/
theorem majority_stable_of_cap25 {n : ℕ} {f : Fin 4 → Ambient n} {a : Ambient n}
    (B : Finset (Ambient n)) (hf : LinearIndependent F f)
    (hcap : ∀ i, B.card - shiftCount B (f i) ≤ 25)
    (htrans : B.card - shiftCount B a ≤ 25) :
    ∀ x, a + x ∈ majorityRound (Submodule.span F (Set.range f)) B ↔
      x ∈ majorityRound (Submodule.span F (Set.range f)) B := by
  classical
  let H := Submodule.span F (Set.range f)
  by_cases ha : a ∈ H
  · exact majority_stable H B a ha
  · intro x
    by_contra hmixed
    obtain ⟨hlocal, hlocal'⟩ := orbitProduct_losses B hf ha x
    exact no_mixed_product_of_cap25 _ (fun i => (hlocal i).trans (hcap i))
      (hlocal'.trans htrans) (orbitProduct_mixed_of_majority_change B hf ha x hmixed)


end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25
