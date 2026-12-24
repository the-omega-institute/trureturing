/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowProfile
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowProfile
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Six odd-use rows have exactly ten triple points and ten unused points. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OddMultiplicity
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.QuotientColumns

/-! Six-row profiles from Research 23, comment 7823506509. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {W : Type*} [DecidableEq W]

omit [DecidableEq W] in
private theorem profile_sums (P : Finset W) (r : W → ℕ)
    (allowed : ∀ x ∈ P, r x = 0 ∨ r x = 1 ∨ r x = 3 ∨ r x = 5) :
    let n := fun i => (P.filter fun x => r x = i).card
    P.card = n 0 + n 1 + n 3 + n 5 ∧
    (∑ x ∈ P, r x) = n 1 + 3 * n 3 + 5 * n 5 ∧
    (∑ x ∈ P, r x * r x) = n 1 + 9 * n 3 + 25 * n 5 := by
  intro n
  have expand (f : ℕ → ℕ) :
      (∑ x ∈ P, f (r x)) = n 0 * f 0 + n 1 * f 1 + n 3 * f 3 + n 5 * f 5 := by
    let g := fun (i : ℕ) (x : W) => if r x = i then f i else 0
    have count (i : ℕ) : n i * f i = ∑ x ∈ P, g i x := by
      simp only [g, ← sum_filter, sum_const, smul_eq_mul, n]
    rw [count, count, count, count, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rcases allowed x hx with e | e | e | e <;> simp [g,e]
  refine ⟨?_,?_,?_⟩
  · simpa using expand (fun _ => 1)
  · simpa [Nat.mul_comm] using expand (fun i => i)
  · simpa [Nat.mul_comm] using expand (fun i => i*i)

theorem six_row_profile (P : Finset W) (R S : Finset (Finset W))
    (np : P.card = 56) (nr : R.card = 56)
    (sub : ∀ A ∈ R, A ⊆ P) (size : ∀ A ∈ R, A.card = 11)
    (pair : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2)
    (incl : S ⊆ R) (ns : S.card = 6) (odd : OddUses S) :
    let r := fun x : W => (S.filter fun A => x ∈ A).card
    let n := fun i => (P.filter fun x => r x = i).card
    n 0 = 10 ∧ n 1 = 36 ∧ n 3 = 10 ∧ ∀ x ∈ P, r x = 0 ∨ r x = 1 ∨ r x = 3 := by
  intro r n
  have allowed (x : W) (_ : x ∈ P) : r x = 0 ∨ r x = 1 ∨ r x = 3 ∨ r x = 5 := by
    by_cases e : r x = 0
    · exact Or.inl e
    have bound : r x ≤ 6 := (card_filter_le _ _).trans ns.le
    obtain ⟨A,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
    have h : (r x : ZMod 2) = 1 := odd A (mem_filter.mp ha).1 x (mem_filter.mp ha).2
    have test : ∀ i : Fin 7, (i.val : ZMod 2) = 1 → i.val = 1 ∨ i.val = 3 ∨ i.val = 5 := by decide
    exact Or.inr (test ⟨r x, by omega⟩ h)
  have cap : n 5 ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨px,ex⟩ := mem_filter.mp hx
    obtain ⟨py,ey⟩ := mem_filter.mp hy
    by_contra ne
    let X := S.filter fun A => x ∈ A
    let Y := S.filter fun A => y ∈ A
    have u : (X ∪ Y).card ≤ S.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have i : (X ∩ Y).card ≤ 2 := by
      have col := (quotient_columns P R np nr sub size pair).2 x px y py (Ne.symm ne)
      rw [← col]
      apply card_le_card
      intro A ha
      obtain ⟨a,b⟩ := mem_inter.mp ha
      exact mem_filter.mpr ⟨incl (mem_filter.mp a).1, (mem_filter.mp a).2, (mem_filter.mp b).2⟩
    change X.card = 5 at ex
    change Y.card = 5 at ey
    have both := card_union_add_card_inter X Y
    omega
  obtain ⟨a,b,c⟩ := profile_sums P r allowed
  change P.card = n 0 + n 1 + n 3 + n 5 at a
  change (∑ x ∈ P, r x) = n 1 + 3 * n 3 + 5 * n 5 at b
  change (∑ x ∈ P, r x * r x) = n 1 + 9 * n 3 + 25 * n 5 at c
  obtain ⟨s,t⟩ := row_moments P S (fun A h => sub A (incl h))
    (fun A h => size A (incl h)) (fun A h B k => pair A (incl h) B (incl k))
  rw [ns] at s t
  change (∑ x ∈ P, r x) = _ at s
  change (∑ x ∈ P, r x * r x) = _ at t
  have z : n 5 = 0 := by
    by_contra bad
    have one : n 5 = 1 := by omega
    rw [one] at b c
    omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro x hx
  rcases allowed x hx with e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)
  · have pos : 0 < n 5 := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
    omega

end CPECCBridge.Biplane
