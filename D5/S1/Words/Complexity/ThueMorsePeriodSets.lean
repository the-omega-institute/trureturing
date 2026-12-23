/- GID: D5/S1/Words/Complexity/ThueMorsePeriodSets
   generality: G
   mirror-B: D5/B/S1/Words/Complexity/ThueMorsePeriodSets
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Uniform divergence of the Thue-Morse period set complexity. -/

import D5.S1.Words.Complexity.ThueMorseReducedAbelianOdd
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
Period sets in the sense of Rampersad and Shallit, arXiv:2612.19321.
The two-step growth argument is due to AlyciaBHZ, Research #153, comment 7764565693.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.Complexity.ThueMorsePeriodSets

open Finset Filter
noncomputable section

open Classical in
def periods (i n : Nat) : Finset Nat :=
  (range n).filter fun p => 0 < p ∧
    ∀ j : Nat, j + p < n → thueMorse (i + j) = thueMorse (i + j + p)

/- The powerset bounds the possible periods. Starts range over all natural numbers. -/
open Classical in
def family (n : Nat) : Finset (Finset Nat) :=
  (range n).powerset.filter fun s => ∃ i, periods i n = s

def rho (n : Nat) := (family n).card

private theorem mem {i n p : Nat} :
    p ∈ periods i n ↔ p < n ∧ 0 < p ∧
      ∀ j : Nat, j + p < n → thueMorse (i + j) = thueMorse (i + j + p) := by
  classical
  simp only [periods,mem_filter,mem_range]

private theorem occurs (i n : Nat) : periods i n ∈ family n := by
  classical
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun _ hp => mem_range.mpr (mem.mp hp).1),i,rfl⟩

/-- For either trim, each comparison has a surviving copy in the doubled word. -/
private def project (m : Nat) (s : Finset Nat) :=
  (range m).filter fun p => 2 * p ∈ s

private theorem doubleEq (i j p : Nat) :
    thueMorse (2 * i + j) = thueMorse (2 * i + j + 2 * p) ↔
      thueMorse (i + j / 2) = thueMorse (i + j / 2 + p) := by
  obtain ⟨q,rfl|rfl⟩ := j.even_or_odd'
  · rw [show 2 * q / 2 = q by omega,show 2 * i + 2 * q = 2 * (i + q) by omega,
      show 2 * (i + q) + 2 * p = 2 * (i + q + p) by omega]
    simp
  · rw [show (2 * q + 1) / 2 = q by omega,show 2 * i + (2 * q + 1) = 2 * (i + q) + 1 by omega,
      show 2 * (i + q) + 1 + 2 * p = 2 * (i + q + p) + 1 by omega]
    simp

private theorem projects {n m : Nat} (hm : m = (n + 1) / 2)
    (i d : Nat) (hd : d ≤ 1) (fit : d + n ≤ 2 * m) :
    project m (periods (2 * i + d) n) = periods i m := by
  ext p
  simp only [project,mem_filter,mem_range,mem]
  constructor
  · rintro ⟨lt,_,pos,h⟩
    refine ⟨lt,by omega,?_⟩
    intro j hj
    have e := h (2 * j) (by omega)
    rw [Nat.add_assoc (2 * i) d (2 * j),doubleEq,show (d + 2 * j) / 2 = j by omega] at e
    exact e
  · rintro ⟨lt,pos,h⟩
    refine ⟨lt,by omega,by omega,?_⟩
    intro j hj
    rw [Nat.add_assoc (2 * i) d j,doubleEq]
    exact h _ (by omega)

private theorem covers {n m : Nat} (hm : m = (n + 1) / 2) {S : Finset (Finset Nat)}
    (hs : ∀ i, periods (2 * i) n ∈ S) : rho m ≤ (S.image (project m)).card := by
  classical
  apply card_le_card
  intro s h
  obtain ⟨i,rfl⟩ := (mem_filter.mp h).2
  exact mem_image.mpr ⟨_,hs i,projects hm i 0 (by decide) (by omega)⟩

private theorem half {n m : Nat} (hm : m = (n + 1) / 2) : rho m ≤ rho n :=
  (covers hm (fun i => occurs (2 * i) n)).trans card_image_le

private theorem evenWitness (s : Nat) (hs : 2 ≤ s) :
    (∃ j, thueMorse (2 * j) = thueMorse (2 * j + s)) ∧
    (∃ j, thueMorse (2 * j) ≠ thueMorse (2 * j + s)) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
  have aux : (∃ i, thueMorse i = thueMorse (i + s / 2)) ∧
      (∃ i, thueMorse i ≠ thueMorse (i + s / 2)) := by
    by_cases one : s / 2 = 1
    · rw [one]
      exact ⟨⟨1,by decide⟩,⟨0,by decide⟩⟩
    obtain ⟨⟨i,e⟩,⟨j,f⟩⟩ := ih (s / 2) (by omega) (by omega)
    exact ⟨⟨2 * i,e⟩,⟨2 * j,f⟩⟩
  obtain ⟨⟨i,e⟩,⟨j,f⟩⟩ := aux
  by_cases parity : s = 2 * (s / 2)
  · refine ⟨⟨i,?_⟩,⟨j,?_⟩⟩
    · rw [show 2 * i + s = 2 * (i + s / 2) by omega,thueMorse_two_mul,thueMorse_two_mul,e]
    · rw [show 2 * j + s = 2 * (j + s / 2) by omega,thueMorse_two_mul,thueMorse_two_mul]
      exact f
  · refine ⟨⟨j,?_⟩,⟨i,?_⟩⟩
    · rw [show 2 * j + s = 2 * (j + s / 2) + 1 by omega,thueMorse_two_mul,thueMorse_two_mul_add_one]
      exact (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ f
    · rw [show 2 * i + s = 2 * (i + s / 2) + 1 by omega,
        thueMorse_two_mul,thueMorse_two_mul_add_one,e]
      simp

private theorem borderOne {n : Nat} (hn : 2 ≤ n) (i : Nat) :
    n - 1 ∈ periods i n ↔ thueMorse i = thueMorse (i + (n - 1)) := by
  rw [mem]
  constructor
  · exact fun h => h.2.2 0 (by omega)
  · intro h
    refine ⟨by omega,by omega,?_⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    exact h

private theorem borderTwo {n : Nat} (hn : 3 ≤ n) (i : Nat) :
    n - 2 ∈ periods i n ↔ thueMorse i = thueMorse (i + (n - 2)) ∧
      thueMorse (i + 1) = thueMorse (i + (n - 1)) := by
  rw [mem]
  constructor
  · rintro ⟨_,_,h⟩
    refine ⟨h 0 (by omega),?_⟩
    simpa only [show i + 1 + (n - 2) = i + (n - 1) by omega] using h 1 (by omega)
  · rintro ⟨h,g⟩
    refine ⟨by omega,by omega,?_⟩
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact h
    · rw [show i + 1 + (n - 2) = i + (n - 1) by omega]
      exact g

private theorem aligned (m : Nat) (hm : 2 ≤ m) (i : Nat) :
    2 * m - 1 ∈ periods (2 * i) (2 * m) ∨ 2 * m - 2 ∈ periods (2 * i) (2 * m) := by
  rw [borderOne (by omega),borderTwo (by omega),
    show 2 * i + (2 * m - 1) = 2 * (i + m - 1) + 1 by omega,
    show 2 * i + (2 * m - 2) = 2 * (i + m - 1) by omega,
    thueMorse_two_mul_add_one,thueMorse_two_mul_add_one,
    thueMorse_two_mul,thueMorse_two_mul]
  cases thueMorse i <;> cases thueMorse (i + m - 1) <;> decide

private theorem evenGain (m : Nat) (hm : 2 ≤ m) : rho m < rho (2 * m) := by
  obtain ⟨j,e⟩ := (evenWitness m hm).1
  let d := 2 * (2 * j) + 1
  have endpoints : thueMorse d ≠ thueMorse (d + (2 * m - 1)) ∧
      thueMorse (d + 1) ≠ thueMorse (d + (2 * m - 1)) := by
    rw [show d + (2 * m - 1) = 2 * (2 * j + m) by unfold d; omega,
      show d + 1 = 2 * (2 * j + 1) by unfold d; omega, thueMorse_two_mul,thueMorse_two_mul,
      ← e,thueMorse_two_mul_add_one]
    simp
  have absent (i : Nat) : periods (2 * i) (2 * m) ≠ periods d (2 * m) := by
    intro eq
    have h := aligned m hm i
    rw [eq,borderOne (by omega),borderTwo (by omega)] at h
    exact h.elim endpoints.1 (fun q => endpoints.2 q.2)
  have h := covers (n := 2 * m) (m := m) (by omega)
    (S := (family (2 * m)).erase (periods d (2 * m)))
    (fun i => mem_erase.mpr ⟨absent i,occurs _ _⟩)
  exact lt_of_le_of_lt (h.trans card_image_le)
    (card_lt_card (erase_ssubset (occurs _ _)))

private theorem oddGain (s : Nat) (hs : 1 ≤ s) : rho (2 * s + 1) < rho (4 * s + 1) := by
  have existsShift : ∃ j, thueMorse (2 * j) ≠ thueMorse (2 * j + s) := by
    by_cases e : s = 1
    · subst s
      exact ⟨0,by decide⟩
    exact (evenWitness s (by omega)).2
  obtain ⟨j,e⟩ := existsShift
  let i := 2 * (2 * j) + 1
  have first : thueMorse i = thueMorse (i + 1) := by
    rw [show i + 1 = 2 * (2 * j + 1) by unfold i; omega,thueMorse_two_mul]
    unfold i
    simp
  have diff : periods (2 * i) (4 * s + 1) ≠ periods (2 * i + 1) (4 * s + 1) := by
    have u : thueMorse (i + 2 * s) = !thueMorse (2 * j + s) := by
      rw [show i + 2 * s = 2 * (2 * j + s) + 1 by unfold i; omega,thueMorse_two_mul_add_one]
    have v : thueMorse (i + 2 * s - 1) = thueMorse (2 * j + s) := by
      rw [show i + 2 * s - 1 = 2 * (2 * j + s) by unfold i; omega,thueMorse_two_mul]
    have a : thueMorse i = thueMorse (2 * j + s) := by
      unfold i
      rw [thueMorse_two_mul_add_one]
      exact (by decide : ∀ x y : Bool, x ≠ y → (!x) = y) _ _ e
    have left : (4 * s + 1) - 2 ∉ periods (2 * i) (4 * s + 1) := by
      rw [borderTwo (by omega),show 2 * i + (4 * s + 1 - 2) = 2 * (i + 2 * s - 1) + 1 by omega,
        thueMorse_two_mul,thueMorse_two_mul_add_one (i + 2 * s - 1),v,a]
      simp
    have right : (4 * s + 1) - 2 ∈ periods (2 * i + 1) (4 * s + 1) := by
      rw [borderTwo (by omega),show 2 * i + 1 + (4 * s + 1 - 2) = 2 * (i + 2 * s) by omega,
        show 2 * i + 1 + (4 * s + 1 - 1) = 2 * (i + 2 * s) + 1 by omega,
        show 2 * i + 1 + 1 = 2 * (i + 1) by omega,thueMorse_two_mul_add_one i,
        thueMorse_two_mul_add_one (i + 2 * s),thueMorse_two_mul (i + 2 * s),
        thueMorse_two_mul (i + 1),← first,u,a]
      simp
    exact fun e => left (e.symm ▸ right)
  have hm : 2 * s + 1 = (4 * s + 1 + 1) / 2 := by omega
  have h := covers hm (fun i => occurs (2 * i) (4 * s + 1))
  apply lt_of_le_of_lt h
  apply lt_of_le_of_ne card_image_le
  intro eq
  apply diff
  apply card_image_iff.mp eq (occurs _ _) (occurs _ _)
  exact (projects hm i 0 (by decide) (by omega)).trans
    (projects hm i 1 (by decide) (by omega)).symm

private theorem quarter (n : Nat) (hn : 4 ≤ n) : rho ((n + 3) / 4) < rho n := by
  obtain ⟨m,rfl|rfl⟩ := n.even_or_odd'
  · exact lt_of_le_of_lt (half (n := m) (by omega)) (evenGain m (by omega))
  · obtain ⟨s,rfl|rfl⟩ := m.even_or_odd'
    · rw [show 2 * (2 * s) + 1 = 4 * s + 1 by omega]
      exact lt_of_le_of_lt (half (n := 2 * s + 1) (by omega)) (oddGain s (by omega))
    · rw [show (2 * (2 * s + 1) + 1 + 3) / 4 = s + 1 by omega]
      exact lt_of_lt_of_le (evenGain (s + 1) (by omega)) (half (by omega))

/-- Every length in every base-four band has at least one more period set
than the lower bound for the preceding band. In particular the minima diverge. -/
theorem period_set_divergence :
    (∀ k n : Nat, 4 ^ k ≤ n → k + 1 ≤ rho n) ∧ Tendsto rho atTop atTop := by
  have lower : ∀ k n : Nat, 4 ^ k ≤ n → k + 1 ≤ rho n := by
    intro k
    induction k with
    | zero =>
      intro n _
      exact card_pos.mpr ⟨_,occurs 0 n⟩
    | succ k ih =>
      intro n hn
      rw [Nat.pow_succ] at hn
      have pos : 0 < 4 ^ k := Nat.pow_pos (by decide)
      exact lt_of_le_of_lt (ih _ (by omega : 4 ^ k ≤ (n + 3) / 4)) (quarter n (by omega))
  refine ⟨lower,tendsto_atTop_atTop.mpr ?_⟩
  intro b
  exact ⟨4 ^ b,fun n hn => (Nat.le_succ b).trans (lower b n hn)⟩

end

end D5.S1.Words.Complexity.ThueMorsePeriodSets
