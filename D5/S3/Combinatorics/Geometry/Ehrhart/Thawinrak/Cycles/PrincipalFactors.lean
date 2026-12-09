/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/PrincipalFactors
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Principal Factors for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.CyclePolynomials
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace ThawinrakCycles

open Equiv Equiv.Perm Finset Polynomial
open scoped BigOperators

/-- Source arXiv:2612.13314v1, equation (34). -/
noncomputable def sourceR (r : ℕ) : ℚ[X] :=
  ∑ s ∈ range (r + 1), C (r.choose s : ℚ) * (C ((s : ℚ) + 1) * phi (s + 1))

theorem phi_succ_mul (a : ℕ) :
    C ((a : ℚ) + 1) * phi (a + 1) =
      (1 - C (a : ℚ) * (1 - X)) * phi a := by
  rw [phi, prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [mul_left_comm (C ((a : ℚ) + 1)), ← mul_assoc, ← map_mul]
  have hf : (a.factorial : ℚ) ≠ 0 := by positivity
  have ha : (a : ℚ) + 1 ≠ 0 := by positivity
  have he : ((↑a + 1) * (a.factorial : ℚ))⁻¹ * (↑a + 1) = (a.factorial : ℚ)⁻¹ := by
    field_simp
  rw [he, phi]
  ring

/-- The binomial factor calculation in source Lemma 4.7, with demand r+1. -/
theorem sourceT_mul (r : ℕ) : C ((r : ℚ) + 2) * sourceT r = X * sourceR r := by
  classical
  let A (s : ℕ) := C (r.choose s : ℚ) * (C ((s : ℚ) + 2) * phi (s + 2))
  let B (s : ℕ) := C (r.choose s : ℚ) * (C (s : ℚ) * phi (s + 1))
  have step (s : ℕ) :
      X * (C ((s : ℚ) + 1) * phi (s + 1)) =
        C ((s : ℚ) + 2) * phi (s + 2) + C (s : ℚ) * phi (s + 1) := by
    have h := phi_succ_mul (s + 1)
    push_cast at h
    rw [show (s : ℚ) + 1 + 1 = (s : ℚ) + 2 by ring] at h
    rw [h, map_add, map_one]
    ring
  have hb : (∑ s ∈ range (r + 1), B s) =
      ∑ s ∈ range (r + 1), C (r.choose s : ℚ) * (C ((r : ℚ) - s) * phi (s + 2)) := by
    rw [Finset.sum_range_succ']
    have hzero : B 0 = 0 := by simp [B]
    rw [hzero, add_zero, Finset.sum_range_succ]
    simp only [sub_self, map_zero, zero_mul, mul_zero, add_zero]
    apply sum_congr rfl
    intro s hs
    have hs' : s ≤ r := (mem_range.mp hs).le
    have hN := Nat.choose_succ_right_eq r s
    have hQ : (r.choose (s + 1) : ℚ) * ((s : ℚ) + 1) =
        (r.choose s : ℚ) * ((r : ℚ) - s) := by
      exact_mod_cast hN
    dsimp [B]
    rw [← mul_assoc, ← map_mul, Nat.cast_succ, hQ, map_mul, mul_assoc]
  calc
    _ = ∑ s ∈ range (r + 1), C ((r : ℚ) + 2) *
        (C ↑(r.choose s) * phi (s + 2)) := by rw [sourceT, mul_sum]
    _ = (∑ s ∈ range (r + 1), A s) + (∑ s ∈ range (r + 1), B s) := by
      rw [hb, ← sum_add_distrib]
      apply sum_congr rfl
      intro s _
      dsimp [A]
      rw [map_add, map_add, map_sub]
      ring
    _ = _ := by
      rw [← sum_add_distrib, sourceR, mul_sum]
      apply sum_congr rfl
      intro s _
      dsimp [A, B]
      rw [mul_left_comm X, step, mul_add]

/-- This isolates the application of the permutation expansion (38). -/
theorem principalSum_sourceT_of_cycleExpansion (r : ℕ)
    (hR : (∑ ρ : Perm (Fin r), cycleWeight geom (cycleLengths ρ)) =
      C (r.factorial : ℚ) * sourceR r) :
    principalSum r = C ((r + 2).factorial : ℚ) * sourceT r := by
  unfold principalSum
  rw [anchored_weighted_sum, hR, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_add, Nat.cast_add, map_mul, map_mul]
  norm_num only [Nat.cast_one]
  rw [show (r : ℚ) + 1 + 1 = (r : ℚ) + 2 by ring]
  rw [show (↑r + 1 : ℚ[X]) = C ((r : ℚ) + 1) by simp]
  calc
    _ = (C ((r : ℚ) + 1) * C (r.factorial : ℚ)) * (X * sourceR r) := by ring
    _ = _ := by rw [← sourceT_mul r]; ring


end ThawinrakCycles
