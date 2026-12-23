/- GID: D5/S3/Quantum/Matrix/Jacobi/SeparatedExponentialKernel
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Jacobi/SeparatedExponentialKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-sided quadratic bounds for the exponential kernel of separated real frequencies. -/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential correlations on an ordered spectrum. The boundary correction in the
induction is the scalar elimination of a bidiagonal innovation operator. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
namespace D5.S3.Quantum.Matrix.Jacobi.SeparatedExponentialKernel

private def energy (N : ℕ) (freq c : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ range N, ∑ j ∈ range N, c i * c j * Real.exp (-s * |freq i - freq j|)

private def boundary (N : ℕ) (freq c : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ i ∈ range N, c i * Real.exp (-s * (freq (N - 1) - freq i))

private theorem step_lower (q r x z : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : 0 ≤ r) (hrq : r ≤ q) :
    (1 - q) * x ^ 2 + q * (1 + q) * (x + r * z) ^ 2 ≤
      (1 + q) * (x ^ 2 + 2 * r * x * z) + q * (1 + q) * z ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr hq1)
    (add_nonneg (mul_nonneg hr (sq_nonneg (x + (1 + q) * z)))
      (mul_nonneg (sub_nonneg.mpr hrq) (add_nonneg (sq_nonneg x) (sq_nonneg ((1 + q) * z)))))
  have h' := mul_nonneg (mul_nonneg hq (by linarith : 0 ≤ 1 + q))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hrq) (add_nonneg hq hr)) (sq_nonneg z))
  linarith only [h, h', show
      (1 + q) * (x ^ 2 + 2 * r * x * z) + q * (1 + q) * z ^ 2 -
      ((1 - q) * x ^ 2 + q * (1 + q) * (x + r * z) ^ 2) =
      (1 - q) * (r * (x + (1 + q) * z) ^ 2 +
        (q - r) * (x ^ 2 + ((1 + q) * z) ^ 2)) +
        q * (1 + q) * ((q - r) * (q + r) * z ^ 2) by ring]

private theorem step_upper (q r x z : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : 0 ≤ r) (hrq : r ≤ q) :
    (1 - q) * (x ^ 2 + 2 * r * x * z) + q * (1 - q) * (x + r * z) ^ 2 ≤
      (1 + q) * x ^ 2 + q * (1 - q) * z ^ 2 := by
  have h := mul_nonneg (by linarith : 0 ≤ 1 + q)
    (add_nonneg (mul_nonneg hr (sq_nonneg (x - (1 - q) * z)))
      (mul_nonneg (sub_nonneg.mpr hrq) (add_nonneg (sq_nonneg x) (sq_nonneg ((1 - q) * z)))))
  have h' := mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hq1))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hrq) (add_nonneg hq hr)) (sq_nonneg z))
  linarith only [h, h', show
      (1 + q) * x ^ 2 + q * (1 - q) * z ^ 2 -
      ((1 - q) * (x ^ 2 + 2 * r * x * z) + q * (1 - q) * (x + r * z) ^ 2) =
      (1 + q) * (r * (x - (1 - q) * z) ^ 2 +
        (q - r) * (x ^ 2 + ((1 - q) * z) ^ 2)) +
        q * (1 - q) * ((q - r) * (q + r) * z ^ 2) by ring]

private theorem energy_step (N : ℕ) (freq c : ℕ → ℝ) (s : ℝ)
    (hmono : ∀ i, i < N → freq i ≤ freq N) :
    energy (N + 1) freq c s = energy N freq c s + c N ^ 2 +
      2 * c N * (∑ i ∈ range N, c i * Real.exp (-s * (freq N - freq i))) := by
  unfold energy
  rw [sum_range_succ]
  simp_rw [sum_range_succ (n := N)]
  rw [sum_add_distrib]
  have h1 : (∑ i ∈ range N, c i * c N * Real.exp (-s * |freq i - freq N|)) =
      c N * (∑ i ∈ range N, c i * Real.exp (-s * (freq N - freq i))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono i (mem_range.mp hi)))]
    ring
  have h2 : (∑ i ∈ range N, c N * c i * Real.exp (-s * |freq N - freq i|)) =
      c N * (∑ i ∈ range N, c i * Real.exp (-s * (freq N - freq i))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [abs_of_nonneg (sub_nonneg.mpr (hmono i (mem_range.mp hi)))]
    ring
  rw [h1, h2]
  simp
  ring

private theorem boundary_factor (N : ℕ) (freq c : ℕ → ℝ) (s : ℝ) :
    (∑ i ∈ range (N + 1), c i * Real.exp (-s * (freq (N + 1) - freq i))) =
      Real.exp (-s * (freq (N + 1) - freq N)) * boundary (N + 1) freq c s := by
  unfold boundary
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show -s * (freq (N + 1) - freq i) =
    -s * (freq (N + 1) - freq N) + -s * (freq N - freq i) by ring, Real.exp_add]
  simp
  ring

private theorem boundary_step (N : ℕ) (freq c : ℕ → ℝ) (s : ℝ) :
    boundary (N + 2) freq c s =
      c (N + 1) + Real.exp (-s * (freq (N + 1) - freq N)) * boundary (N + 1) freq c s := by
  conv_lhs => unfold boundary
  rw [show N + 2 - 1 = N + 1 by omega, show N + 2 = (N + 1) + 1 by omega,
    sum_range_succ, boundary_factor]
  simp [add_comm]

/-- Uniform exponential-kernel bounds on every initial segment of a monotone,
δ-separated spectrum. The constants are the two endpoints of the infinite
equally spaced exponential correlation spectrum. -/
theorem exponential_quadratic_bounds (N : ℕ) (freq c : ℕ → ℝ) (s δ : ℝ)
    (hs : 0 ≤ s) (hδ : 0 < δ) (hsep : ∀ i, i + 1 < N → δ ≤ freq (i + 1) - freq i) :
    let q := Real.exp (-s * δ)
    (1 - q) * (∑ i ∈ range N, c i ^ 2) ≤
      (1 + q) * (∑ i ∈ range N, ∑ j ∈ range N,
        c i * c j * Real.exp (-s * |freq i - freq j|)) ∧
    (1 - q) * (∑ i ∈ range N, ∑ j ∈ range N,
        c i * c j * Real.exp (-s * |freq i - freq j|)) ≤
      (1 + q) * (∑ i ∈ range N, c i ^ 2) := by
  let q := Real.exp (-s * δ)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j < N) : freq i ≤ freq j := by
    induction hij with
    | refl => exact le_rfl
    | @step k hik ih =>
      exact (ih (by omega)).trans (by linarith [hsep k hj])
  have hr (n : ℕ) : 0 ≤ Real.exp (-s * (freq (n + 1) - freq n)) := (Real.exp_pos _).le
  have hrq (n : ℕ) (hn : n + 1 < N) : Real.exp (-s * (freq (n + 1) - freq n)) ≤ q :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs (sub_nonneg.mpr (hsep n hn))])
  have invariant (n : ℕ) (hn : n ≤ N) :
      (1 - q) * (∑ i ∈ range n, c i ^ 2) +
        q * (1 + q) * boundary n freq c s ^ 2 ≤ (1 + q) * energy n freq c s ∧
      (1 - q) * energy n freq c s + q * (1 - q) * boundary n freq c s ^ 2 ≤
        (1 + q) * (∑ i ∈ range n, c i ^ 2) := by
    induction n with
    | zero => simp [boundary, energy]
    | succ n ih =>
      cases n with
      | zero =>
        simp [boundary, energy]
        constructor
        · nlinarith [mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hq1)) (sq_nonneg (c 0))]
        · nlinarith [mul_nonneg (mul_nonneg hq (by linarith : 0 ≤ 1 + q)) (sq_nonneg (c 0))]
      | succ n =>
        rw [energy_step _ _ _ _ (fun i hi => hmono i _ hi.le (by omega)),
          boundary_step, boundary_factor, sum_range_succ]
        have ih' := ih (by omega)
        let r := Real.exp (-s * (freq (n + 1) - freq n))
        let z := boundary (n + 1) freq c s
        have hl := step_lower q r (c (n + 1)) z hq hq1 (hr n) (hrq n (by omega))
        have hu := step_upper q r (c (n + 1)) z hq hq1 (hr n) (hrq n (by omega))
        dsimp [r, z] at hl hu
        constructor <;> nlinarith only [ih'.1, ih'.2, hl, hu]
  have h := invariant N le_rfl
  change (1 - q) * (∑ i ∈ range N, c i ^ 2) ≤ (1 + q) * energy N freq c s ∧
      (1 - q) * energy N freq c s ≤ (1 + q) * (∑ i ∈ range N, c i ^ 2)
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hq (by linarith)) (sq_nonneg _))).trans h.1
  · exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hq1)) (sq_nonneg _))).trans h.2

#print axioms exponential_quadratic_bounds
end D5.S3.Quantum.Matrix.Jacobi.SeparatedExponentialKernel
