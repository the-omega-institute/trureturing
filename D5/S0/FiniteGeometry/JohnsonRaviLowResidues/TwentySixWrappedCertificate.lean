/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Checked wrapped numeric bound at distance twenty-six. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows14To19
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows20To21
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows22
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows23
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows24Part0
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows24Part1
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows24Part2
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows24Part3
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows25Part0
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows25Part1
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows25Mass2
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows25Mass3
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedRows25Part3
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open CappedAxes WrappedFibers
open Distance25.Wrapped (totalPairs crossPairs outsidePerShift)
open scoped BigOperators Classical

open private massFloors massFloor floorRow fastPartitions factoredCheck tailCheck from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore
open private partition_mass_le_cost wrappedCasesAtMass
  wrappedCases wrappedRow affineCheck affineCheck_sound breakpointCheck breakpointCheck_sound
  horizontalCap_add_crossPairs_le_totalPairs scoreTarget
  from D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixWrappedCore

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem floorRows_checked (i : Fin 12) : floorRow (14 + i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem massFloor_le_cost {c : ℕ} (hc₁ : 14 ≤ c) (hc₂ : c ≤ 25)
    (xs : List ℕ) (hx : ∀ z ∈ xs, 0 < z ∧ z ≤ 40) (hm : xs.sum ≤ 77) :
    massFloor c xs.sum ≤ partitionCost c xs := by
  have hrow := floorRows_checked ⟨c - 14, by omega⟩
  dsimp only at hrow
  rw [show 14 + (c - 14) = c by omega] at hrow
  simp only [floorRow, Bool.and_eq_true, decide_eq_true_eq] at hrow
  induction xs with
  | nil => simpa only [List.sum_nil, partitionCost, List.map_nil, Nat.le_zero] using hrow.1
  | cons z zs ih =>
    have hz := hx z (List.mem_cons_self ..)
    have hsz : (z :: zs).sum = z + zs.sum := rfl
    have he := (List.all_eq_true.mp hrow.2 (z + zs.sum) (List.mem_range.mpr (by omega)))
    have step := of_decide_eq_true (List.all_eq_true.mp he (z - 1)
      (List.mem_range.mpr (by omega)))
    change massFloor c (z + zs.sum) ≤ capCost26 c (z - 1 + 1) +
      massFloor c (z + zs.sum - (z - 1 + 1)) at step
    rw [show z - 1 + 1 = z by omega, Nat.add_sub_cancel_left] at step
    exact step.trans (Nat.add_le_add_left
      (ih (fun w hw => hx w (List.mem_cons_of_mem _ hw)) (by omega)) _)

private theorem fastPartitions_complete {c fuel budget top : ℕ}
    (hlo : 14 ≤ c) (hhi : c ≤ 25) (xs : List ℕ) (ht : top ≤ 40)
    (hx : ∀ z ∈ xs, 0 < z ∧ z ≤ top)
    (hs : xs.Pairwise (fun a b => b ≤ a))
    (hf : xs.sum ≤ fuel) (hm : xs.sum ≤ 77) (hb : partitionCost c xs ≤ budget) :
    xs ∈ fastPartitions c fuel xs.sum budget top := by
  induction xs generalizing fuel budget top with
  | nil => cases fuel <;> simp [fastPartitions]
  | cons z zs ih =>
    have hz := hx z (by simp)
    have hparts : ∀ w ∈ z :: zs, 0 < w ∧ w ≤ 40 :=
      fun w hw => ⟨(hx w hw).1, (hx w hw).2.trans ht⟩
    have hmass := partition_mass_le_cost hlo hhi (z :: zs) (fun w hw => (hparts w hw).2)
    have hfloor := massFloor_le_cost hlo hhi (z :: zs) hparts hm
    have hsum : (z :: zs).sum = z + zs.sum := rfl
    have hcost : partitionCost c (z :: zs) = capCost26 c z + partitionCost c zs := rfl
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [fastPartitions, ite_eq_right (by omega),
        ite_eq_right (not_lt.mpr (max_le (hmass.trans hb) (hfloor.trans hb)))]
      apply List.mem_flatMap.mpr
      refine ⟨z - 1, List.mem_range.mpr (by omega), ?_⟩
      dsimp only
      rw [show z - 1 + 1 = z by omega, show (z :: zs).sum - z = zs.sum by omega,
        ite_eq_left (by omega)]
      exact List.mem_map.mpr ⟨zs, ih (hz.2.trans ht)
        (fun w hw => ⟨(hx w (by simp [hw])).1, (List.pairwise_cons.mp hs).1 w hw⟩)
        (List.pairwise_cons.mp hs).2 (by omega) (by omega) (by omega), rfl⟩

private theorem factoredCheck_sound {c y : ℕ} (hlo : 14 ≤ c) (hhi : c ≤ 25)
    (hy : y ≤ (4 * c - 55) / 2) (h : factoredCheck c y = true) :
    (wrappedCasesAtMass c y).all (wrappedRow c) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a, b⟩ hab
  have hm : 55 + y ≤ 77 := by omega
  unfold wrappedCasesAtMass at hab
  obtain ⟨bs, hbs, hab⟩ := List.mem_flatMap.mp hab
  split at hab
  next =>
    obtain ⟨as, has, heq⟩ := List.mem_map.mp hab
    obtain ⟨hea, heb⟩ := Prod.mk.inj heq
    subst as
    subst bs
    obtain ⟨has, hspread⟩ := List.mem_filter.mp has
    obtain ⟨ha, hsa, hma, hca⟩ := WrappedPartitions.partitions_sound has
    obtain ⟨hb, hsb, hmb, hcb⟩ := WrappedPartitions.partitions_sound hbs
    change partitionCost c a ≤ _ at hca
    change partitionCost c b ≤ _ at hcb
    have hfa := massFloor_le_cost hlo hhi a ha (by omega)
    have hfb := massFloor_le_cost hlo hhi b hb (by omega)
    rw [hma] at hfa
    rw [hmb] at hfb
    have hcost : partitionCost c a + partitionCost c b ≤ 4 * c := by omega
    have hfloor : massFloor c (55 + y) + massFloor c y ≤ 4 * c := by omega
    have ha' : a ∈ fastPartitions c (55 + y) (55 + y) (4 * c - massFloor c y) 40 := by
      have hc : partitionCost c a ≤ 4 * c - massFloor c y := by omega
      simpa only [hma] using
        fastPartitions_complete hlo hhi a (by decide) ha hsa le_rfl (by omega) hc
    have hb' : b ∈ fastPartitions c y y (4 * c - massFloor c (55 + y)) 40 := by
      have hc : partitionCost c b ≤ 4 * c - massFloor c (55 + y) := by omega
      simpa only [hmb] using
        fastPartitions_complete hlo hhi b (by decide) hb hsb le_rfl (by omega) hc
    simp only [factoredCheck, ite_eq_right (not_lt.mpr hfloor)] at h
    have hr := List.all_eq_true.mp (List.all_eq_true.mp h a ha') b hb'
    simpa only [ite_eq_left (And.intro hcost (of_decide_eq_true hspread))] using hr
  next => simp at hab

private theorem tailCheck_sound {c first y : ℕ} (h : tailCheck c first = true)
    (hy₀ : first ≤ y) (hy₁ : y ≤ (4 * c - 55) / 2) : factoredCheck c y = true := by
  have hmem : y ∈ List.range' first ((4 * c - 55) / 2 + 1 - first) :=
    List.mem_range'.mpr ⟨y - first, by omega, by omega⟩
  have hc := of_decide_eq_true (List.all_eq_true.mp h y hmem)
  simp only [factoredCheck, ite_eq_left hc]

private theorem checked_at {c y : ℕ} (hc₁ : 14 ≤ c) (hc₂ : c ≤ 25)
    (hy : y ≤ (4 * c - 55) / 2) : factoredCheck c y = true := by
  interval_cases c
  · exact tailCheck_sound tail_14 (Nat.zero_le _) hy
  · exact tailCheck_sound tail_15 (Nat.zero_le _) hy
  · exact tailCheck_sound tail_16 (Nat.zero_le _) hy
  · by_cases ht : 1 ≤ y
    · exact tailCheck_sound tail_17 ht hy
    interval_cases y
    · exact check_17_0
  · by_cases ht : 2 ≤ y
    · exact tailCheck_sound tail_18 ht hy
    interval_cases y
    · exact check_18_0
    · exact check_18_1
  · by_cases ht : 4 ≤ y
    · exact tailCheck_sound tail_19 ht hy
    interval_cases y
    · exact check_19_0
    · exact check_19_1
    · exact check_19_2
    · exact check_19_3
  · by_cases ht : 4 ≤ y
    · exact tailCheck_sound tail_20 ht hy
    interval_cases y
    · exact check_20_0
    · exact check_20_1
    · exact check_20_2
    · exact check_20_3
  · by_cases ht : 6 ≤ y
    · exact tailCheck_sound tail_21 ht hy
    interval_cases y
    · exact check_21_0
    · exact check_21_1
    · exact check_21_2
    · exact check_21_3
    · exact check_21_4
    · exact check_21_5
  · by_cases ht : 8 ≤ y
    · exact tailCheck_sound tail_22 ht hy
    interval_cases y
    · exact check_22_0
    · exact check_22_1
    · exact check_22_2
    · exact check_22_3
    · exact check_22_4
    · exact check_22_5
    · exact check_22_6
    · exact check_22_7
  · by_cases ht : 10 ≤ y
    · exact tailCheck_sound tail_23 ht hy
    interval_cases y
    · exact check_23_0
    · exact check_23_1
    · exact check_23_2
    · exact check_23_3
    · exact check_23_4
    · exact check_23_5
    · exact check_23_6
    · exact check_23_7
    · exact check_23_8
    · exact check_23_9
  · by_cases ht : 14 ≤ y
    · exact tailCheck_sound tail_24 ht hy
    interval_cases y
    · exact check_24_0
    · exact check_24_1
    · exact check_24_2
    · exact check_24_3
    · exact check_24_4
    · exact check_24_5
    · exact check_24_6
    · exact check_24_7
    · exact check_24_8
    · exact check_24_9
    · exact check_24_10
    · exact check_24_11
    · exact check_24_12
    · exact check_24_13
  · by_cases ht : 18 ≤ y
    · exact tailCheck_sound tail_25 ht hy
    interval_cases y
    · exact check_25_0
    · exact check_25_1
    · exact check_25_2
    · exact check_25_3
    · exact check_25_4
    · exact check_25_5
    · exact check_25_6
    · exact check_25_7
    · exact check_25_8
    · exact check_25_9
    · exact check_25_10
    · exact check_25_11
    · exact check_25_12
    · exact check_25_13
    · exact check_25_14
    · exact check_25_15
    · exact check_25_16
    · exact check_25_17

private theorem wrappedRows_checked (c : Fin 12) :
    (wrappedCases (14 + c.val)).all (wrappedRow (14 + c.val)) = true := by
  apply List.all_eq_true.mpr
  intro ab hab
  obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hab
  have hc₁ : 14 ≤ 14 + c.val := by omega
  have hc₂ : 14 + c.val ≤ 25 := by omega
  have hy' : y ≤ (4 * (14 + c.val) - 55) / 2 := by
    have := List.mem_range.mp hy
    omega
  exact List.all_eq_true.mp (factoredCheck_sound hc₁ hc₂ hy' (checked_at hc₁ hc₂ hy')) ab hm

private theorem wrapped_numeric_bound {c h k : ℕ} {a b : List ℕ}
    (hc₁ : 14 ≤ c) (hc₂ : c ≤ 25) (hab : (a, b) ∈ wrappedCases c)
    (hh : 4 ≤ h) (hk : 1 ≤ k) (hhk : 28 ≤ h + k) :
    horizontalCap h c a b + min (k * outsidePerShift c a b) (crossPairs a b) ≤
      (a.sum + b.sum - 26) * (h + k) + 676 := by
  have rows := wrappedRows_checked ⟨c - 14, by omega⟩
  dsimp only at rows
  rw [show 14 + (c - 14) = c by omega] at rows
  have row := List.all_eq_true.mp rows (a, b) hab
  simp only [wrappedRow, Bool.and_eq_true, decide_eq_true_eq] at row
  obtain ⟨⟨⟨hu, hdu⟩, htotal⟩, hchecks⟩ := row
  rw [Bool.or_eq_true] at hchecks
  rcases hchecks with hAffine | hchecks
  · exact affineCheck_sound hu hdu (by omega) hAffine
  by_cases hlarge : 81 ≤ h + k
  · exact ((Nat.add_le_add_left (min_le_right _ _) _).trans
      (horizontalCap_add_crossPairs_le_totalPairs h c a b)).trans
      (htotal.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlarge) _))
  · have hhmem : h ∈ List.range' 4 76 := List.mem_range'.mpr
      ⟨h - 4, by omega, by omega⟩
    have hx := List.all_eq_true.mp hchecks h hhmem
    rw [Bool.and_eq_true] at hx
    have hlow : max 1 (28 - h) ≤ k := max_le hk (by omega)
    exact WrappedPartitions.le_of_breakpoints (offset := 676) hu hdu hlow (breakpointCheck_sound hx.1) (breakpointCheck_sound hx.2)

theorem wrapped_transverse_numeric26 {c h k : ℕ} {a b : List ℕ}
    (hc₁ : 14 ≤ c) (hc₂ : c ≤ 25)
    (ha : ∀ z ∈ a, 0 < z ∧ z ≤ 40) (hb : ∀ z ∈ b, 0 < z ∧ z ≤ 40)
    (hsa : a.Pairwise (fun x y => y ≤ x)) (hsb : b.Pairwise (fun x y => y ≤ x))
    (hm : a.sum = 55 + b.sum) (hp : partitionCost c a + partitionCost c b ≤ 4*c)
    (hspread : topSpread a + topSpread b ≤ 25)
    (hh : 4 ≤ h) (hk : 1 ≤ k) (hhk : 28 ≤ h + k) :
    min (horizontalCap h c a b + min (k * outsidePerShift c a b) (crossPairs a b))
      (totalPairs a b) ≤ (a.sum + b.sum - 26) * (h + k) + 676 :=
  (min_le_left _ _).trans
    (wrapped_numeric_bound hc₁ hc₂
      ((wrappedCases_complete hc₁ hc₂ a b).mpr ⟨ha, hb, hsa, hsb, hm, hp, hspread⟩)
      hh hk hhk)


end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Wrapped
