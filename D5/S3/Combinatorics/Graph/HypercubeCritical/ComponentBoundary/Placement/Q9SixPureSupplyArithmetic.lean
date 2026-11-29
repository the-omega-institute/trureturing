/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9SixPureSupplyArithmetic
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin]
   utility: none
   digest: Aggregate pure and mixed endpoint supply with a penalty for exposed pure fibres. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Q9SixPureSupplyArithmetic

open scoped BigOperators

/-- Full minority contributions are charged to the marked receivers, with
each of the four axis maps injective and each charge at most three. -/
theorem sum_mixed_supply_le {α : Type*} [DecidableEq α]
    (M A : Finset α) (occ mixedBase : α → ℕ)
    (minority : α → Fin 4 → ℕ) (receive : α → Fin 4 → α) (d : ℕ)
    (hdeficit : (∑ m ∈ M, (6 - occ m)) = d)
    (hmixed : ∀ m ∈ M, mixedBase m ≤ 6 + 12 * (6 - occ m))
    (hreceive : ∀ i, Function.Injective (fun m => receive m i))
    (hcharge : ∀ m ∈ M, occ m = 6 → ∀ i, 0 < minority m i →
      receive m i ∈ A ∧ minority m i ≤ 3) :
    (∑ m ∈ M, (mixedBase m + (if occ m = 6 then ∑ i : Fin 4, minority m i else 0))) ≤
      6 * M.card + 12 * d + 12 * A.card := by
  have hmixedBound : (∑ m ∈ M, mixedBase m) ≤ 6 * M.card + 12 * d := by
    calc
      _ ≤ ∑ m ∈ M, (6 + 12 * (6 - occ m)) := Finset.sum_le_sum hmixed
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul,
          ← Finset.mul_sum, hdeficit, Nat.mul_comm M.card 6]

  let F := M.filter (fun m => occ m = 6)
  -- In a fixed direction, the charged sources inject into the exceptional fibres.
  have haxis (i : Fin 4) : (∑ m ∈ F, minority m i) ≤ 3 * A.card := by
    let charged := F.filter (fun m => 0 < minority m i)
    have hslot (m : α) (hm : m ∈ charged) : receive m i ∈ A ∧ minority m i ≤ 3 := by
      obtain ⟨hmF, hpos⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmM, hfull⟩ := Finset.mem_filter.mp hmF
      exact hcharge m hmM hfull i hpos
    have hcard : charged.card ≤ A.card :=
      Finset.card_le_card_of_injOn (fun m => receive m i)
        (fun m hm => (hslot m hm).1) (hreceive i).injOn
    calc
      _ = ∑ m ∈ charged, minority m i := by
        symm
        apply Finset.sum_filter_of_ne
        intro m _ hne
        exact Nat.pos_of_ne_zero hne
      _ ≤ ∑ _m ∈ charged, (3 : ℕ) :=
        Finset.sum_le_sum fun m hm => (hslot m hm).2
      _ = 3 * charged.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 3 hcard
  have hminorityBound : (∑ m ∈ F, ∑ i : Fin 4, minority m i) ≤ 12 * A.card := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : Fin 4, 3 * A.card := Finset.sum_le_sum fun i _ => haxis i
      _ = _ := by rw [Fin.sum_univ_four]; omega

  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  change (∑ m ∈ M, mixedBase m) + (∑ m ∈ F, ∑ i : Fin 4, minority m i) ≤ _
  omega

/-- Bound the combined pure and mixed supply. The set `I` uses the weaker
pure-fibre cap. Each positive full mixed minority contribution goes to an
exceptional receiver in `A`, along one of the four injective axis maps. -/
theorem sum_supply_add_exposure_le {α : Type*} [DecidableEq α]
    (P M I A : Finset α) (hIP : I ⊆ P) (hAP : A ⊆ P \ I)
    (holes edges t occ pureSupply mixedBase : α → ℕ)
    (minority : α → Fin 4 → ℕ) (receive : α → Fin 4 → α) (d : ℕ)
    (hdeficit : (∑ m ∈ M, (6 - occ m)) = d)
    (hdegree : ∀ p ∈ P, pureSupply p ≤ 3 * t p)
    (hparity : ∀ p ∈ P, 5 * t p ≤ edges p + 5 * holes p)
    (hline : ∀ p ∈ I, edges p ≤ 5 * holes p + 1)
    (hexposed : ∀ p ∈ P, p ∉ I → edges p + 6 ≤ 5 * holes p)
    (hexceptional : ∀ p ∈ A, edges p + 27 ≤ 5 * holes p)
    (hmixed : ∀ m ∈ M, mixedBase m ≤ 6 + 12 * (6 - occ m))
    (hreceive : ∀ i, Function.Injective (fun m => receive m i))
    (hcharge : ∀ m ∈ M, occ m = 6 → ∀ i, 0 < minority m i →
      receive m i ∈ A ∧ minority m i ≤ 3) :
    (∑ p ∈ P, pureSupply p) +
      (∑ m ∈ M, (mixedBase m + (if occ m = 6 then ∑ i : Fin 4, minority m i else 0))) +
      6 * (P.card - I.card) ≤ 6 * (∑ p ∈ P, holes p) + 6 * M.card + 12 * d := by
  have hA : P.filter (fun p => p ∈ A) = A := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
      (fun _ hp => (Finset.mem_sdiff.mp (hAP hp)).1)]
  have hExposureSum :
      (∑ p ∈ P, if p ∉ I then (6 : ℕ) else 0) = 6 * (P.card - I.card) := by
    rw [← Finset.sum_filter, Finset.filter_notMem_eq_sdiff, Finset.sum_const,
      Nat.nsmul_eq_mul, Finset.card_sdiff_of_subset hIP, Nat.mul_comm]
  have hExceptionSum : (∑ p ∈ P, if p ∈ A then (12 : ℕ) else 0) = 12 * A.card := by
    rw [← Finset.sum_filter, hA, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have hpureBound :
      (∑ p ∈ P, pureSupply p) + 6 * (P.card - I.card) + 12 * A.card ≤
        6 * (∑ p ∈ P, holes p) := by
    calc
      _ = ∑ p ∈ P, (pureSupply p + (if p ∉ I then 6 else 0) + (if p ∈ A then 12 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hExposureSum, hExceptionSum]
      _ ≤ ∑ p ∈ P, 6 * holes p := by
        apply Finset.sum_le_sum
        intro p hp
        have hs := hdegree p hp
        have ht := hparity p hp
        by_cases hi : p ∈ I
        · have ha : p ∉ A := fun ha => (Finset.mem_sdiff.mp (hAP ha)).2 hi
          have hE := hline p hi
          have hcap : t p ≤ 2 * holes p := by omega
          simp only [if_neg (show ¬ p ∉ I from fun h => h hi), if_neg ha, Nat.add_zero]
          omega
        · rw [if_pos hi]
          by_cases ha : p ∈ A
          · have hE := hexceptional p ha
            have hcap : t p + 6 ≤ 2 * holes p := by omega
            rw [if_pos ha]
            omega
          · have hE := hexposed p hp hi
            have hcap : t p + 2 ≤ 2 * holes p := by omega
            rw [if_neg ha]
            omega
      _ = _ := by rw [← Finset.mul_sum]
  have hmixedBound := sum_mixed_supply_le M A occ mixedBase minority receive d
    hdeficit hmixed hreceive hcharge
  omega

/-- Endpoint supplies cannot meet the cubic incidence demand of six pure fibres.
Here `A` is the set of exceptional pure fibres. The mixed base supply includes
all incidences of an underfilled fibre and the majority incidences of a full one.
Each positive full mixed minority contribution goes to `receive m i` along axis `i`. -/
theorem no_six_pure {α : Type*} [DecidableEq α]
    (P M A : Finset α) (hAP : A ⊆ P) (hP : P.card = 6) (hM : M.card = 10)
    (holes edges t occ pureSupply mixedBase : α → ℕ)
    (minority : α → Fin 4 → ℕ) (receive : α → Fin 4 → α) (d loss : ℕ)
    (hholes : (∑ p ∈ P, holes p) = 27 - d)
    (hdeficit : (∑ m ∈ M, (6 - occ m)) = d)
    (hweighted : 5 * d + loss + 21 * A.card ≤ 34)
    (hdemand : (∑ p ∈ P, pureSupply p) +
      (∑ m ∈ M, (mixedBase m + (if occ m = 6 then ∑ i : Fin 4, minority m i else 0))) =
        207 + 3 * d)
    (hdegree : ∀ p ∈ P, pureSupply p ≤ 3 * t p)
    (hparity : ∀ p ∈ P, 5 * t p ≤ edges p + 5 * holes p)
    (hexposed : ∀ p ∈ P, edges p + 6 ≤ 5 * holes p)
    (hexceptional : ∀ p ∈ A, edges p + 27 ≤ 5 * holes p)
    (hmixed : ∀ m ∈ M, mixedBase m ≤ 6 + 12 * (6 - occ m))
    (hreceive : ∀ i, Function.Injective (fun m => receive m i))
    (hcharge : ∀ m ∈ M, occ m = 6 → ∀ i, 0 < minority m i →
      receive m i ∈ A ∧ minority m i ≤ 3) : False := by
  have hcap := sum_supply_add_exposure_le P M ∅ A (Finset.empty_subset P)
    (by simpa only [Finset.sdiff_empty] using hAP) holes edges t occ pureSupply mixedBase
    minority receive d hdeficit hdegree hparity
    (fun p hp => (Finset.notMem_empty p hp).elim) (fun p hp _ => hexposed p hp)
    hexceptional hmixed hreceive hcharge
  rw [hdemand, Finset.card_empty, Nat.sub_zero, hP, hM, hholes] at hcap
  omega

end Q9SixPureSupplyArithmetic
