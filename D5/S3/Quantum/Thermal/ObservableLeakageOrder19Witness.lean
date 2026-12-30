/- GID: D5/S3/Quantum/Thermal/ObservableLeakageOrder19Witness
   generality: G
   mirror-B: D5/B/S3/Quantum/Thermal/ObservableLeakageOrder19Witness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit 4x4 Hermitian witness proving order-7 CH4 sharpness and order-19 matrix jet. -/

import D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Explicit 4x4 Hermitian witness for order-7 CH4 sharpness and order-19 matrix asymmetry

This module constructs the explicit zero-nested-radical `4 × 4` traceless
Hermitian matrix `H_ord19` annihilated by `λ^4 - 4400 λ^2 - 5280 λ + 1522224`
and proves:
1. Its off-diagonal moments `a_n = (H_ord19 ^ n)_{01}` obey
   `SatisfiesCH4 (-4400) 5280 1522224 a` with `zetaCoeff a m = 0` for
   `m ∈ {0, 1, 2}` and `zetaCoeff a 3 = -(2560 / 3) √7341026 < 0`, yielding the
   existential sharpness theorem `exists_order7_ch4_sharpness` showing that
   `zetaCoeff_all_zero_of_three_five_seven` cannot be strengthened to `m ≤ 2`.
2. Its diagonal matrix-power real parts satisfy the integer recurrence
   `ord19Rec` with initial data `(1, 11, 396, 4516)` and `(1, -13, 444, -7772)`,
   giving `diagTaylorCoeff μ ν k = 0` for `k = 1..5` and `-12419686400 / 7` at
   `k = 6`.
3. The combined matrix Cauchy product `matrixLeakageOddCoeff a μ ν N` vanishes
   identically for `1 ≤ N ≤ 8` (degrees `3, 5, …, 17`) and equals
   `(7948599296000 / 21) √7341026 ≠ 0` at `N = 9` (degree `19`). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators
open Finset Matrix
open D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff

namespace D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness

/-- Even diagonal Taylor coefficient `[t^{2k}] (|U_{22}(t)|^2 - |U_{11}(t)|^2)` expressed directly
from diagonal matrix moments `μ_n = Re((H^n)_{11})` and `ν_n = Re((H^n)_{00})`. -/
def diagTaylorCoeff (μ ν : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (2 * k + 1),
    ((-1 : ℝ) ^ (k + a) / ((a.factorial : ℝ) * ((2 * k - a).factorial : ℝ))) *
      (μ a * μ (2 * k - a) - ν a * ν (2 * k - a))

/-- Odd matrix-moment Cauchy product `(1/4) ∑_{m=1}^{N-1} ζ_{2m+1} D^{Taylor}_{2(N-m)}`. -/
def matrixLeakageOddCoeff (a : ℕ → ℂ) (μ ν : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / 4 : ℝ) * ∑ m ∈ Finset.Ico 1 N,
    zetaCoeff a m * diagTaylorCoeff μ ν (N - m)

/-- Integer Cayley-Hamilton linear recurrence for the diagonal moments of `H_ord19`. -/
def ord19Rec (x0 x1 x2 x3 : ℝ) : ℕ → ℝ
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | n + 4 => 4400 * ord19Rec x0 x1 x2 x3 (n + 2) +
             5280 * ord19Rec x0 x1 x2 x3 (n + 1) -
             1522224 * ord19Rec x0 x1 x2 x3 n

private def r19 : ℝ := Real.sqrt (490 / 11)
private def z19 : ℝ := Real.sqrt (1014 / 49)
private def w19 : ℝ := Real.sqrt (12856 / 539)
private def cI19 : ℝ := Real.sqrt (1292020576 / 814749)
private def cR19 : ℝ := (-12835864 / 26411) / (w19 * z19)

/-- Explicit zero-nested-radical `4 × 4` traceless Hermitian witness `H_ord19`
annihilated by `λ^4 - 4400 λ^2 - 5280 λ + 1522224`. -/
def H_ord19 : Matrix (Fin 4) (Fin 4) ℂ :=
  let h : ℝ := r19 * z19 / 2
  Matrix.of fun i j => match i, j with
    | 0, 0 => ((-13 : ℝ) : ℂ)
    | 0, 1 => (h : ℂ)
    | 0, 2 => (r19 : ℂ)
    | 0, 3 => 0
    | 1, 0 => (h : ℂ)
    | 1, 1 => ((11 : ℝ) : ℂ)
    | 1, 2 => (z19 : ℂ)
    | 1, 3 => (w19 : ℂ)
    | 2, 0 => (r19 : ℂ)
    | 2, 1 => (z19 : ℂ)
    | 2, 2 => ((-2070 / 49 : ℝ) : ℂ)
    | 2, 3 => (cR19 : ℂ) + (cI19 : ℂ) * Complex.I
    | 3, 0 => 0
    | 3, 1 => (w19 : ℂ)
    | 3, 2 => (cR19 : ℂ) - (cI19 : ℂ) * Complex.I
    | 3, 3 => ((2168 / 49 : ℝ) : ℂ)

private def H19_sq : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => ((444 : ℝ) : ℂ)
    | 0, 1 => 0
    | 0, 2 => (((-2200 / 49 : ℝ) * r19 : ℝ) : ℂ)
    | 0, 3 => (((r19 * (w19 * z19 / 2 + cR19) : ℝ) : ℂ) + ((cI19 * r19 : ℝ) : ℂ) * Complex.I)
    | 1, 0 => 0
    | 1, 1 => ((396 : ℝ) : ℂ)
    | 1, 2 => ((((-16456 / 507 : ℝ) * z19 : ℝ) : ℂ) - ((cI19 * w19 : ℝ) : ℂ) * Complex.I)
    | 1, 3 => ((((56034 / 1607 : ℝ) * w19 : ℝ) : ℂ) + ((cI19 * z19 : ℝ) : ℂ) * Complex.I)
    | 2, 0 => (((-2200 / 49 : ℝ) * r19 : ℝ) : ℂ)
    | 2, 1 => ((((-16456 / 507 : ℝ) * z19 : ℝ) : ℂ) + ((cI19 * w19 : ℝ) : ℂ) * Complex.I)
    | 2, 2 => ((191796 / 49 : ℝ) : ℂ)
    | 2, 3 => (((w19 * z19 + 2 * cR19 : ℝ) : ℂ) + ((2 * cI19 : ℝ) : ℂ) * Complex.I)
    | 3, 0 => (((r19 * (w19 * z19 / 2 + cR19) : ℝ) : ℂ) - ((cI19 * r19 : ℝ) : ℂ) * Complex.I)
    | 3, 1 => ((((56034 / 1607 : ℝ) * w19 : ℝ) : ℂ) - ((cI19 * z19 : ℝ) : ℂ) * Complex.I)
    | 3, 2 => (((w19 * z19 + 2 * cR19 : ℝ) : ℂ) - ((2 * cI19 : ℝ) : ℂ) * Complex.I)
    | 3, 3 => ((198244 / 49 : ℝ) : ℂ)

private def H19_cube : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => ((-7772 : ℝ) : ℂ)
    | 0, 1 =>
        ((((83930 / 507 : ℝ) * (r19 * z19) : ℝ) : ℂ) + ((cI19 * r19 * w19 : ℝ) : ℂ) * Complex.I)
    | 0, 2 =>
        ((((203940 / 49 : ℝ) * r19 : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * r19 * w19 * z19 * cI19 : ℝ) : ℂ) * Complex.I)
    | 0, 3 =>
        ((((1084 / 49 : ℝ) * (r19 * w19 * z19) - (32 / 49 : ℝ) * (r19 * cR19) : ℝ) : ℂ) -
          (((32 / 49 : ℝ) * (r19 * cI19) : ℝ) : ℂ) * Complex.I)
    | 1, 0 =>
        ((((83930 / 507 : ℝ) * (r19 * z19) : ℝ) : ℂ) - ((cI19 * r19 * w19 : ℝ) : ℂ) * Complex.I)
    | 1, 1 => ((4516 : ℝ) : ℂ)
    | 1, 2 =>
        ((((98828 / 39 : ℝ) * z19 : ℝ) : ℂ) - ((13 * cI19 * w19 : ℝ) : ℂ) * Complex.I)
    | 1, 3 =>
        ((((6726764 / 1607 : ℝ) * w19 : ℝ) : ℂ) +
          (((388 / 11 : ℝ) * cI19 * z19 : ℝ) : ℂ) * Complex.I)
    | 2, 0 =>
        ((((203940 / 49 : ℝ) * r19 : ℝ) : ℂ) +
          (((1 / 2 : ℝ) * r19 * w19 * z19 * cI19 : ℝ) : ℂ) * Complex.I)
    | 2, 1 =>
        ((((98828 / 39 : ℝ) * z19 : ℝ) : ℂ) + ((13 * cI19 * w19 : ℝ) : ℂ) * Complex.I)
    | 2, 2 => ((-8054824 / 49 : ℝ) : ℂ)
    | 2, 3 =>
        ((((292832 / 24843 : ℝ) * (w19 * z19) + (196132 / 49 : ℝ) * cR19 : ℝ) : ℂ) +
          (((44292 / 11 : ℝ) * cI19 : ℝ) : ℂ) * Complex.I)
    | 3, 0 =>
        ((((1084 / 49 : ℝ) * (r19 * w19 * z19) - (32 / 49 : ℝ) * (r19 * cR19) : ℝ) : ℂ) +
          (((32 / 49 : ℝ) * (r19 * cI19) : ℝ) : ℂ) * Complex.I)
    | 3, 1 =>
        ((((6726764 / 1607 : ℝ) * w19 : ℝ) : ℂ) -
          (((388 / 11 : ℝ) * cI19 * z19 : ℝ) : ℂ) * Complex.I)
    | 3, 2 =>
        ((((292832 / 24843 : ℝ) * (w19 * z19) + (196132 / 49 : ℝ) * cR19 : ℝ) : ℂ) -
          (((44292 / 11 : ℝ) * cI19 : ℝ) : ℂ) * Complex.I)
    | 3, 3 => ((8990528 / 49 : ℝ) : ℂ)

private lemma r19_sq : r19 ^ 2 = 490 / 11 := Real.sq_sqrt (by norm_num)
private lemma z19_sq : z19 ^ 2 = 1014 / 49 := Real.sq_sqrt (by norm_num)
private lemma w19_sq : w19 ^ 2 = 12856 / 539 := Real.sq_sqrt (by norm_num)
private lemma cI19_sq : cI19 ^ 2 = 1292020576 / 814749 := Real.sq_sqrt (by norm_num)
private lemma cR19_def : cR19 = (-12835864 / 26411 : ℝ) / (w19 * z19) := rfl
private lemma r19_cube : r19 ^ 3 = (490 / 11 : ℝ) * r19 := by rw [pow_succ, r19_sq]
private lemma z19_cube : z19 ^ 3 = (1014 / 49 : ℝ) * z19 := by rw [pow_succ, z19_sq]
private lemma w19_cube : w19 ^ 3 = (12856 / 539 : ℝ) * w19 := by rw [pow_succ, w19_sq]
private lemma cI19_cube : cI19 ^ 3 = (1292020576 / 814749 : ℝ) * cI19 := by rw [pow_succ, cI19_sq]
private lemma r19_four : r19 ^ 4 = (490 / 11 : ℝ) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, r19_sq]
private lemma z19_four : z19 ^ 4 = (1014 / 49 : ℝ) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, z19_sq]
private lemma w19_four : w19 ^ 4 = (12856 / 539 : ℝ) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, w19_sq]
private lemma cI19_four : cI19 ^ 4 = (1292020576 / 814749 : ℝ) ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, cI19_sq]
private lemma z19_ne : z19 ≠ 0 := by unfold z19; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
private lemma w19_ne : w19 ≠ 0 := by unfold w19; exact (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma H19_sq_row0 (j : Fin 4) : (H_ord19 * H_ord19) 0 j = H19_sq 0 j := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, H_ord19, H19_sq] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_sq_row1 (j : Fin 4) : (H_ord19 * H_ord19) 1 j = H19_sq 1 j := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, H_ord19, H19_sq] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_sq_row2 (j : Fin 4) : (H_ord19 * H_ord19) 2 j = H19_sq 2 j := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, H_ord19, H19_sq] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_sq_row3 (j : Fin 4) : (H_ord19 * H_ord19) 3 j = H19_sq 3 j := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, H_ord19, H19_sq] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_sq_eq : H_ord19 * H_ord19 = H19_sq := by
  ext i j; fin_cases i
  · exact H19_sq_row0 j
  · exact H19_sq_row1 j
  · exact H19_sq_row2 j
  · exact H19_sq_row3 j

private lemma H19_cube_row0 (j : Fin 4) : (H19_sq * H_ord19) 0 j = H19_cube 0 j := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, H_ord19, H19_sq, H19_cube] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_cube_row1 (j : Fin 4) : (H19_sq * H_ord19) 1 j = H19_cube 1 j := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, H_ord19, H19_sq, H19_cube] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_cube_row2 (j : Fin 4) : (H19_sq * H_ord19) 2 j = H19_cube 2 j := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, H_ord19, H19_sq, H19_cube] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_cube_row3 (j : Fin 4) : (H19_sq * H_ord19) 3 j = H19_cube 3 j := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, H_ord19, H19_sq, H19_cube] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_cube_eq : H19_sq * H_ord19 = H19_cube := by
  ext i j; fin_cases i
  · exact H19_cube_row0 j
  · exact H19_cube_row1 j
  · exact H19_cube_row2 j
  · exact H19_cube_row3 j

private lemma H19_ch_row0 (j : Fin 4) :
    (H19_cube * H_ord19 - ((4400 : ℝ) : ℂ) • H19_sq - ((5280 : ℝ) : ℂ) • H_ord19 +
      ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) 0 j = 0 := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, Fin.sum_univ_four,
      H_ord19, H19_sq, H19_cube] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_ch_row1 (j : Fin 4) :
    (H19_cube * H_ord19 - ((4400 : ℝ) : ℂ) • H19_sq - ((5280 : ℝ) : ℂ) • H_ord19 +
      ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) 1 j = 0 := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, Fin.sum_univ_four,
      H_ord19, H19_sq, H19_cube] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_ch_row2 (j : Fin 4) :
    (H19_cube * H_ord19 - ((4400 : ℝ) : ℂ) • H19_sq - ((5280 : ℝ) : ℂ) • H_ord19 +
      ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) 2 j = 0 := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, Fin.sum_univ_four,
      H_ord19, H19_sq, H19_cube] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_ch_row3 (j : Fin 4) :
    (H19_cube * H_ord19 - ((4400 : ℝ) : ℂ) • H19_sq - ((5280 : ℝ) : ℂ) • H_ord19 +
      ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) 3 j = 0 := by
  apply Complex.ext <;> (fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, Fin.sum_univ_four,
      H_ord19, H19_sq, H19_cube] <;>
    (try rw [cR19_def]) <;> field_simp [w19_ne, z19_ne] <;> ring_nf <;>
    (try rw [r19_four]) <;> (try rw [r19_cube]) <;> (try rw [r19_sq]) <;>
    (try rw [z19_four]) <;> (try rw [z19_cube]) <;> (try rw [z19_sq]) <;>
    (try rw [w19_four]) <;> (try rw [w19_cube]) <;> (try rw [w19_sq]) <;>
    (try rw [cI19_four]) <;> (try rw [cI19_cube]) <;> (try rw [cI19_sq]) <;> ring)

private lemma H19_ch :
    H_ord19 * H_ord19 * H_ord19 * H_ord19 -
      ((4400 : ℝ) : ℂ) • (H_ord19 * H_ord19) -
      ((5280 : ℝ) : ℂ) • H_ord19 +
      ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
  rw [H19_sq_eq, H19_cube_eq]
  ext i j; fin_cases i
  · exact H19_ch_row0 j
  · exact H19_ch_row1 j
  · exact H19_ch_row2 j
  · exact H19_ch_row3 j

private lemma H19_pow_rec : ∀ n : ℕ, 4 ≤ n →
    H_ord19 ^ n = ((4400 : ℝ) : ℂ) • (H_ord19 ^ (n - 2)) +
      ((5280 : ℝ) : ℂ) • (H_ord19 ^ (n - 3)) -
      ((1522224 : ℝ) : ℂ) • (H_ord19 ^ (n - 4)) := by
  intro n hn
  have h4 : H_ord19 ^ 4 = ((4400 : ℝ) : ℂ) • (H_ord19 ^ 2) +
      ((5280 : ℝ) : ℂ) • H_ord19 - ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hsub : H_ord19 ^ 4 - ((4400 : ℝ) : ℂ) • (H_ord19 ^ 2) -
        ((5280 : ℝ) : ℂ) • H_ord19 +
        ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
      simpa only [pow_succ, pow_two, pow_one, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
        using H19_ch
    apply eq_of_sub_eq_zero
    calc
      H_ord19 ^ 4 -
          (((4400 : ℝ) : ℂ) • (H_ord19 ^ 2) + ((5280 : ℝ) : ℂ) • H_ord19 -
            ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))
        = H_ord19 ^ 4 - ((4400 : ℝ) : ℂ) • (H_ord19 ^ 2) -
            ((5280 : ℝ) : ℂ) • H_ord19 +
            ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by abel
      _ = 0 := hsub
  calc
    H_ord19 ^ n = H_ord19 ^ ((n - 4) + 4) := by rw [Nat.sub_add_cancel hn]
    _ = H_ord19 ^ (n - 4) * H_ord19 ^ 4 := pow_add _ _ _
    _ = ((4400 : ℝ) : ℂ) • (H_ord19 ^ (n - 2)) + ((5280 : ℝ) : ℂ) • (H_ord19 ^ (n - 3)) -
        ((1522224 : ℝ) : ℂ) • (H_ord19 ^ (n - 4)) := by
          rw [h4, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.mul_smul, ← pow_add, ← pow_succ, Matrix.mul_one,
            show n - 4 + 2 = n - 2 by omega, show n - 4 + 1 = n - 3 by omega]

/-- Exact algebraic witness certificate for `H_ord19`:
Hermitian, traceless, annihilated by `λ^4 - 4400 λ^2 - 5280 λ + 1522224`,
off-diagonal sequence obeys `SatisfiesCH4 (-4400) 5280 1522224`, diagonal
moments follow `ord19Rec`, `diagTaylorCoeff` vanishes for `k = 1..5` and equals
`-12419686400 / 7` at `k = 6`, `zetaCoeff` vanishes for `m = 0, 1, 2` and equals
`-(2560 / 3) √7341026` at `m = 3`, and `matrixLeakageOddCoeff` vanishes for
`1 ≤ N ≤ 8` and equals `(7948599296000 / 21) √7341026` at `N = 9`. -/
theorem ord19_witness_certificate :
    H_ord19ᴴ = H_ord19 ∧
    H_ord19.trace = 0 ∧
    (H_ord19 * H_ord19 * H_ord19 * H_ord19 -
      ((4400 : ℝ) : ℂ) • (H_ord19 * H_ord19) -
      ((5280 : ℝ) : ℂ) • H_ord19 +
      ((1522224 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0) ∧
    SatisfiesCH4 (-4400) 5280 1522224 (fun n => (H_ord19 ^ n) 0 1) ∧
    (∀ n : ℕ, ((H_ord19 ^ n) 1 1).re = ord19Rec 1 11 396 4516 n) ∧
    (∀ n : ℕ, ((H_ord19 ^ n) 0 0).re = ord19Rec 1 (-13) 444 (-7772) n) ∧
    (∀ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
      diagTaylorCoeff (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) k = 0) ∧
    diagTaylorCoeff (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) 6 =
      -12419686400 / 7 ∧
    (∀ m ∈ ({0, 1, 2} : Finset ℕ), zetaCoeff (fun n => (H_ord19 ^ n) 0 1) m = 0) ∧
    zetaCoeff (fun n => (H_ord19 ^ n) 0 1) 3 = -(2560 / 3 : ℝ) * Real.sqrt 7341026 ∧
    (∀ N : ℕ, 1 ≤ N → N ≤ 8 →
      matrixLeakageOddCoeff (fun n => (H_ord19 ^ n) 0 1)
        (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) N = 0) ∧
    matrixLeakageOddCoeff (fun n => (H_ord19 ^ n) 0 1)
      (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) 9 =
      (7948599296000 / 21 : ℝ) * Real.sqrt 7341026 := by
  have hHerm : H_ord19ᴴ = H_ord19 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H_ord19, Matrix.conjTranspose_apply, Complex.conj_ofReal, sub_eq_add_neg]
  have hTr : H_ord19.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, H_ord19, Matrix.of_apply]
    norm_num
  have hH3_pow : H_ord19 ^ 3 = H19_cube := by
    rw [pow_succ, pow_two, H19_sq_eq, H19_cube_eq]
  have ha0 : (H_ord19 ^ 0) 0 1 = 0 := by simp
  have hch4 : SatisfiesCH4 (-4400) 5280 1522224 (fun n => (H_ord19 ^ n) 0 1) := by
    refine ⟨ha0, fun n hn => ?_⟩
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 1) (H19_pow_rec n hn)
    simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_neg, neg_mul, neg_neg] using h
  have hD_vanish : ∀ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
      diagTaylorCoeff (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) k = 0 := by
    intro k hk; fin_cases hk <;>
      norm_num [diagTaylorCoeff, ord19Rec, Finset.sum_range_succ, Nat.factorial]
  have hD12 : diagTaylorCoeff (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) 6 =
      -12419686400 / 7 := by
    norm_num [diagTaylorCoeff, ord19Rec, Finset.sum_range_succ, Nat.factorial]
  have hdiag_mu : ∀ n : ℕ, ((H_ord19 ^ n) 1 1).re = ord19Rec 1 11 396 4516 n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [ord19Rec]
      | 1 => simp [pow_one, H_ord19, ord19Rec]
      | 2 => rw [pow_two, H19_sq_eq]; simp [H19_sq, ord19Rec]
      | 3 => rw [hH3_pow]; simp [H19_cube, ord19Rec]
      | m + 4 =>
        rw [H19_pow_rec (m + 4) (by omega), ord19Rec]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
          show m + 4 - 4 = m by omega, Complex.sub_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
  have hdiag_nu : ∀ n : ℕ, ((H_ord19 ^ n) 0 0).re = ord19Rec 1 (-13) 444 (-7772) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [ord19Rec]
      | 1 => simp [pow_one, H_ord19, ord19Rec]
      | 2 => rw [pow_two, H19_sq_eq]; simp [H19_sq, ord19Rec]
      | 3 => rw [hH3_pow]; simp [H19_cube, ord19Rec]
      | m + 4 =>
        rw [H19_pow_rec (m + 4) (by omega), ord19Rec]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
          show m + 4 - 4 = m by omega, Complex.sub_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
  have ha1 : (H_ord19 ^ 1) 0 1 = ((r19 * z19 / 2 : ℝ) : ℂ) := by simp [pow_one, H_ord19]
  have ha2 : (H_ord19 ^ 2) 0 1 = 0 := by rw [pow_two, H19_sq_eq]; simp [H19_sq]
  have ha3_im : ((H_ord19 ^ 3) 0 1).im = cI19 * r19 * w19 := by
    rw [hH3_pow]; simp [H19_cube]
  have ha4 : (H_ord19 ^ 4) 0 1 = ((5280 : ℝ) : ℂ) * ((r19 * z19 / 2 : ℝ) : ℂ) := by
    rw [H19_pow_rec 4 le_rfl]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      show 4 - 2 = 2 by decide, show 4 - 3 = 1 by decide, show 4 - 4 = 0 by decide,
      ha2, ha1, ha0, mul_zero, zero_add, sub_zero]
  have ha6_im : ((H_ord19 ^ 6) 0 1).im = 5280 * (cI19 * r19 * w19) := by
    rw [H19_pow_rec 6 (by decide)]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      show 6 - 2 = 4 by decide, show 6 - 3 = 3 by decide, show 6 - 4 = 2 by decide,
      ha4, ha2, mul_zero, sub_zero, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, ha3_im]
    ring
  have hZ0 : ∀ m ∈ ({0, 1, 2} : Finset ℕ), zetaCoeff (fun n => (H_ord19 ^ n) 0 1) m = 0 := by
    intro m hm; fin_cases hm
    · unfold zetaCoeff
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        mul_zero, ha0, star_zero, zero_mul, Complex.zero_im]
    · unfold zetaCoeff
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        show 2 * 0 = 0 by decide, show 2 * 1 = 2 by decide, ha0, ha2, mul_zero, star_zero,
        zero_mul, add_zero, Complex.zero_im]
    · unfold zetaCoeff
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        show 2 * 0 = 0 by decide, show 2 * 1 = 2 by decide, show 2 * 2 = 4 by decide,
        show 2 * (2 - 2) + 1 = 1 by decide, ha0, ha2, ha4, ha1, mul_zero, star_zero,
        zero_mul, zero_add]
      simp [Complex.conj_ofReal, Complex.mul_im]
  have hZ3 : zetaCoeff (fun n => (H_ord19 ^ n) 0 1) 3 = -(2560 / 3 : ℝ) * Real.sqrt 7341026 := by
    have hprod_sqrt : z19 * w19 * cI19 = (16 / 49 : ℝ) * Real.sqrt 7341026 := by
      have hsq : (z19 * w19 * cI19) ^ 2 = ((16 / 49 : ℝ) * Real.sqrt 7341026) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, z19_sq, w19_sq, cI19_sq, Real.sq_sqrt (by norm_num)]
        norm_num
      have hnn1 : 0 ≤ z19 * w19 * cI19 := by unfold z19 w19 cI19; positivity
      have hnn2 : 0 ≤ (16 / 49 : ℝ) * Real.sqrt 7341026 := by positivity
      nlinarith
    unfold zetaCoeff
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [show 2 * 0 = 0 by decide, show 2 * 1 = 2 by decide, show 2 * 2 = 4 by decide,
      show 2 * 3 = 6 by decide, show 2 * (3 - 2) + 1 = 3 by decide,
      show 2 * (3 - 3) + 1 = 1 by decide, ha0, ha2, ha4, ha1]
    norm_num [Nat.factorial, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.star_def, Complex.conj_ofReal, ha3_im, ha6_im]
    calc
      _ = -(176 / 3 : ℝ) * r19 ^ 2 * (z19 * w19 * cI19) := by ring
      _ = -(176 / 3 : ℝ) * (490 / 11 : ℝ) * ((16 / 49 : ℝ) * Real.sqrt 7341026) := by
          rw [r19_sq, hprod_sqrt]
      _ = -(2560 / 3 * Real.sqrt 7341026) := by ring
  have hM_vanish : ∀ N : ℕ, 1 ≤ N → N ≤ 8 →
      matrixLeakageOddCoeff (fun n => (H_ord19 ^ n) 0 1)
        (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) N = 0 := by
    intro N _ hN8
    unfold matrixLeakageOddCoeff
    suffices hsum : ∑ m ∈ Finset.Ico 1 N,
        zetaCoeff (fun n => (H_ord19 ^ n) 0 1) m *
        diagTaylorCoeff (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) (N - m) = 0 by
      rw [hsum, mul_zero]
    apply Finset.sum_eq_zero; intro m hm
    have hmb := Finset.mem_Ico.mp hm
    by_cases hm2 : m ≤ 2
    · have hmem : m ∈ ({0, 1, 2} : Finset ℕ) := by
        have : m = 1 ∨ m = 2 := by omega
        rcases this with rfl | rfl <;> decide
      rw [hZ0 m hmem, zero_mul]
    · have hmem : N - m ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
        have : N - m = 1 ∨ N - m = 2 ∨ N - m = 3 ∨ N - m = 4 ∨ N - m = 5 := by omega
        rcases this with h | h | h | h | h <;> rw [h] <;> decide
      rw [hD_vanish (N - m) hmem, mul_zero]
  have hM9 : matrixLeakageOddCoeff (fun n => (H_ord19 ^ n) 0 1)
      (ord19Rec 1 11 396 4516) (ord19Rec 1 (-13) 444 (-7772)) 9 =
      (7948599296000 / 21 : ℝ) * Real.sqrt 7341026 := by
    unfold matrixLeakageOddCoeff
    rw [Finset.sum_eq_single 3]
    · rw [show 9 - 3 = 6 by decide, hZ3, hD12]; ring
    · intro m hm hne
      have hmb := Finset.mem_Ico.mp hm
      by_cases hm2 : m ≤ 2
      · have hmem : m ∈ ({0, 1, 2} : Finset ℕ) := by
          have : m = 1 ∨ m = 2 := by omega
          rcases this with rfl | rfl <;> decide
        rw [hZ0 m hmem, zero_mul]
      · have hmem : 9 - m ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
          have : 9 - m = 1 ∨ 9 - m = 2 ∨ 9 - m = 3 ∨ 9 - m = 4 ∨ 9 - m = 5 := by omega
          rcases this with h | h | h | h | h <;> rw [h] <;> decide
        rw [hD_vanish (9 - m) hmem, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨by decide, by decide⟩) hnot
  exact ⟨hHerm, hTr, H19_ch, hch4, hdiag_mu, hdiag_nu, hD_vanish, hD12, hZ0, hZ3, hM_vanish, hM9⟩

/-- Existential sharpness of the order-7 off-diagonal Cayley-Hamilton cutoff:
there exists a real traceless degree-4 CH sequence whose odd asymmetry vanishes
at orders `1, 3, 5` (`m = 0, 1, 2`) yet is strictly negative at order `7` (`m = 3`). -/
theorem exists_order7_ch4_sharpness :
    ∃ (e2 e3 e4 : ℝ) (a : ℕ → ℂ),
      SatisfiesCH4 e2 e3 e4 a ∧
      zetaCoeff a 0 = 0 ∧ zetaCoeff a 1 = 0 ∧ zetaCoeff a 2 = 0 ∧
      zetaCoeff a 3 < 0 := by
  have hc := ord19_witness_certificate
  refine ⟨-4400, 5280, 1522224, fun n => (H_ord19 ^ n) 0 1, hc.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.1 0 (by decide),
    hc.2.2.2.2.2.2.2.2.1 1 (by decide),
    hc.2.2.2.2.2.2.2.2.1 2 (by decide), ?_⟩
  rw [hc.2.2.2.2.2.2.2.2.2.1]
  have hsq : 0 < Real.sqrt 7341026 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

end D5.S3.Quantum.Thermal.ObservableLeakageOrder19Witness
