/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two incidence counts give the column parameters of a 56-point quotient. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.InvolutionQuotient
import Mathlib.Tactic.Ring

/-! Column degrees and pair multiplicities from Research 23, comment 7790786738. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {V : Type*} [DecidableEq V]

theorem row_moments (P : Finset V) (C : Finset (Finset V))
    (sub : ∀ A ∈ C, A ⊆ P) (size : ∀ A ∈ C, A.card = 11)
    (pair : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card = 2) :
    let r := fun x : V => (C.filter fun A => x ∈ A).card
    (∑ x ∈ P, r x) = C.card * 11 ∧
    (∑ x ∈ P, r x * r x) = C.card * (11 + (C.card - 1) * 2) := by
  classical
  intro r
  have count (U : Finset V) : ∑ x ∈ U, r x = ∑ B ∈ C, (B ∩ U).card := by
    calc
      _ = ∑ x ∈ U, ∑ B ∈ C, if x ∈ B then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro B _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        congr 1
        ext x
        simp [and_comm]
  have iden : ∑ x ∈ P, r x * r x = ∑ A ∈ C, ∑ B ∈ C, (B ∩ A).card := by
    calc
      _ = ∑ x ∈ P, ∑ A ∈ C, if x ∈ A then r x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro A ha
        rw [← sum_filter, ← count]
        have eq : P.filter (fun x => x ∈ A) = A := by
          ext x
          exact mem_filter.trans (and_iff_right_of_imp (fun h => sub A ha h))
        rw [eq]
  constructor
  · rw [count, sum_congr rfl (g := fun _ => 11) (fun B h => by
      rw [inter_eq_left.mpr (sub B h), size B h]), sum_const, smul_eq_mul]
  · rw [iden]
    have row (A : Finset V) (ha : A ∈ C) :
        (∑ B ∈ C, (B ∩ A).card) = 11 + (C.card - 1) * 2 := by
      rw [← add_sum_erase C _ ha, inter_self, size A ha]
      rw [sum_congr rfl (g := fun _ => 2) (fun B hb =>
        pair B (mem_of_mem_erase hb) A ha (mem_erase.mp hb).1),
        sum_const, smul_eq_mul, card_erase_of_mem ha]
    rw [sum_congr rfl row, sum_const, smul_eq_mul]

private theorem flat (P : Finset V) (r : V → ℕ) (k : ℕ)
    (s : ∑ x ∈ P, r x = P.card * k)
    (t : ∑ x ∈ P, r x * r x = P.card * (k*k)) :
    ∀ x ∈ P, r x = k := by
  have le (x : V) (_ : x ∈ P) : 2*k*r x ≤ r x * r x + k*k := by
    rcases le_total (r x) k with h | h <;> nlinarith
  have eq : (∑ x ∈ P, 2*k*r x) = ∑ x ∈ P, (r x * r x + k*k) := by
    rw [← mul_sum, s, sum_add_distrib, t, sum_const, smul_eq_mul]
    ring
  intro x hx
  have e := (sum_eq_sum_iff_of_le le).mp eq x hx
  rcases lt_trichotomy (r x) k with h | h | h
  · nlinarith
  · exact h
  · nlinarith

theorem quotient_columns (P : Finset V) (C : Finset (Finset V))
    (np : P.card = 56) (nc : C.card = 56)
    (sub : ∀ A ∈ C, A ⊆ P) (size : ∀ A ∈ C, A.card = 11)
    (pair : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card = 2) :
    (∀ x ∈ P, (C.filter fun A => x ∈ A).card = 11) ∧
    ∀ x ∈ P, ∀ y ∈ P, y ≠ x → (C.filter fun A => x ∈ A ∧ y ∈ A).card = 2 := by
  obtain ⟨s,t⟩ := row_moments P C sub size pair
  have reg : ∀ x ∈ P, (C.filter fun A => x ∈ A).card = 11 :=
    flat P (fun x => (C.filter fun A => x ∈ A).card) 11 (by rw [s,nc,np]) (by rw [t,nc,np])
  refine ⟨reg, ?_⟩
  intro x hx y hy ne
  let F := C.filter fun A => x ∈ A
  let r := fun z : V => (F.filter fun A => z ∈ A).card
  have nf : F.card = 11 := reg x hx
  have rx : r x = 11 := by simp [r, F, filter_filter, reg x hx]
  have incl : F ⊆ C := filter_subset _ _
  have m := row_moments P F (fun A h => sub A (incl h))
    (fun A h => size A (incl h))
    (fun A ha B hb => pair A (incl ha) B (incl hb))
  change (∑ z ∈ P, r z) = F.card * 11 ∧
    (∑ z ∈ P, r z * r z) = F.card * (11 + (F.card - 1) * 2) at m
  rw [← add_sum_erase P _ hx, ← add_sum_erase P (fun z => r z * r z) hx, rx, nf] at m
  have e := flat (P.erase x) r 2
    (by rw [card_erase_of_mem hx, np]; omega)
    (by rw [card_erase_of_mem hx, np]; omega) y (mem_erase.mpr ⟨ne, hy⟩)
  simpa only [r, F, filter_filter] using e

end CPECCBridge.Biplane
