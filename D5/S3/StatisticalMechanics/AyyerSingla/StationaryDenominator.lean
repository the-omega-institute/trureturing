/- GID: D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The common stationary denominator of the finite-ring addition and multiplication chain splits over the rationals. -/

/-
admission_basis: open-problem-resolution (#37482; Proved)
escape_witness: none
-/

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator

open Finset Polynomial

noncomputable section

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- The transition probabilities for a uniform addend or a uniform multiplier. -/
def transition (α : ℝ) (y x : R) : ℝ :=
  α * ((univ.filter fun r : R => y + r = x).card : ℝ) / Fintype.card R +
    (1 - α) * ((univ.filter fun r : R => y * r = x).card : ℝ) / Fintype.card R

/-- A stationary probability vector for the addition and multiplication chain. -/
def Stationary (α : ℝ) (π : R → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ (∑ x, π x) = 1 ∧ ∀ x, π x = ∑ y, π y * transition α y x

private def principal (y : R) : Finset R := univ.image (y * ·)

private theorem mem_principal (x y : R) : x ∈ principal y ↔ ∃ r, y * r = x := by
  simp [principal]

private theorem self_mem (y : R) : y ∈ principal y :=
  (mem_principal y y).2 ⟨1, mul_one y⟩

private theorem principal_subset {x y : R} (h : x ∈ principal y) :
    principal x ⊆ principal y := by
  obtain ⟨r, rfl⟩ := (mem_principal x y).1 h
  intro z hz
  obtain ⟨s, rfl⟩ := (mem_principal z (y * r)).1 hz
  exact (mem_principal _ _).2 ⟨r * s, (mul_assoc y r s).symm⟩

private theorem mulFiber_eq (y x z t : R) (ht : y * t = z - x) :
    (univ.filter fun r : R => y * r = x).card =
      (univ.filter fun r : R => y * r = z).card := by
  refine card_bij (fun r _ => r + t) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [mul_add, hr, ht]
    abel
  · intro a _ b _ h
    exact add_right_cancel h
  · intro r hr
    refine ⟨r - t, ?_, sub_add_cancel r t⟩
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    rw [mul_sub, hr, ht]
    abel

private theorem fiber_card_eq (y x : R) (hx : x ∈ principal y) :
    Fintype.card R = (principal y).card * (univ.filter fun r : R => y * r = x).card := by
  rw [← card_univ]
  calc
    (univ : Finset R).card =
        ∑ z ∈ principal y, (univ.filter fun r : R => y * r = z).card :=
      card_eq_sum_card_fiberwise (fun r _ => (mem_principal _ _).2 ⟨r, rfl⟩)
    _ = _ := by
      calc
        _ = ∑ _z ∈ principal y, (univ.filter fun r : R => y * r = x).card := by
          apply sum_congr rfl
          intro z hz
          obtain ⟨u, hu⟩ := (mem_principal x y).1 hx
          obtain ⟨v, hv⟩ := (mem_principal z y).1 hz
          exact mulFiber_eq y z x (u - v) (by rw [mul_sub, hu, hv])
        _ = _ := by simp

private theorem transition_eq (α : ℝ) (y x : R) :
    transition α y x =
      α / Fintype.card R + if x ∈ principal y then (1 - α) / (principal y).card else 0 := by
  have hadd : (univ.filter fun r : R => y + r = x) = {x - y} := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rw [eq_sub_iff_add_eq, add_comm r y]
  rw [transition, hadd, card_singleton, Nat.cast_one, mul_one]
  split_ifs with h
  · have hN : (Fintype.card R : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hP : ((principal y).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨y, self_mem y⟩)
    have hc := congrArg (fun n : ℕ => (n : ℝ)) (fiber_card_eq y x h)
    push_cast at hc
    congr 1
    field_simp
    rw [hc]
    ring
  · have hf : (univ.filter fun r : R => y * r = x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact h ((mem_principal _ _).2 ⟨r, (mem_filter.mp hr).2⟩)
    simp [hf]

private theorem stationarity_eq (α : ℝ) (π : R → ℝ) (h : Stationary α π) (x : R) :
    π x = α / Fintype.card R +
      (1 - α) * ∑ y ∈ univ.filter (fun y : R => x ∈ principal y), π y / (principal y).card := by
  classical
  rw [h.2.2 x]
  simp only [transition_eq, mul_add, sum_add_distrib, ← sum_mul, h.2.1, one_mul, sum_filter]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  split_ifs <;> ring

private theorem stationary_fiber (α : ℝ) (π : R → ℝ) (h : Stationary α π)
    {x y : R} (hxy : principal x = principal y) : π x = π y := by
  rw [stationarity_eq α π h x, stationarity_eq α π h y]
  have hs : univ.filter (fun z : R => x ∈ principal z) =
      univ.filter (fun z : R => y ∈ principal z) := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> intro hz
    · exact principal_subset hz (hxy ▸ self_mem y)
    · exact principal_subset hz (hxy.symm ▸ self_mem x)
  rw [hs]

end

end D5.S3.StatisticalMechanics.AyyerSingla.StationaryDenominator
