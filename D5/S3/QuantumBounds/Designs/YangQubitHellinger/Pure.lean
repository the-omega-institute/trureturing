/- GID: D5/S3/QuantumBounds/Designs/YangQubitHellinger/Pure
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/YangQubitHellinger/Pure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the trace and product identities of pure qubit density matrices. -/

import D5.S3.Quantum.PureState.PureStateHandshake
import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Scalar
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix
open D5.S3.Quantum.PureState.PureStateHandshake (rankOneDensity pure_state_handshake)
open scoped BigOperators

namespace D5.S3.QuantumBounds.Designs.YangQubitHellinger

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev QubitVector := Fin 2 → ℂ

theorem density_trace (x : QubitVector) (hx : star x ⬝ᵥ x = 1) :
    trace (rankOneDensity x) = 1 := by
  rw [rankOneDensity, trace_vecMulVec, dotProduct_comm, hx]

theorem trace_identity_qubit : trace (1 : QubitMatrix) = 2 := by
  norm_num

theorem trace_density_mul (x y : QubitVector) :
    trace (rankOneDensity x * rankOneDensity y) = (Complex.normSq (star x ⬝ᵥ y) : ℂ) := by
  rw [rankOneDensity, rankOneDensity, vecMulVec_mul_vecMulVec, trace_vecMulVec]
  have hstar : x ⬝ᵥ star y = star (star x ⬝ᵥ y) := by
    simp [dotProduct, star_mul, Pi.star_apply, mul_comm]
  rw [dotProduct_smul, hstar]
  rw [smul_eq_mul, mul_comm]; exact Complex.normSq_eq_conj_mul_self.symm

theorem trace_density_range (x y : QubitVector)
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    0 ≤ (trace (rankOneDensity x * rankOneDensity y)).re ∧ (trace (rankOneDensity x * rankOneDensity y)).re ≤ 1 := by
  rw [trace_density_mul, Complex.ofReal_re]
  refine ⟨Complex.normSq_nonneg _, ?_⟩
  have hunit (u : QubitVector) (hu : star u ⬝ᵥ u = 1) :
      Complex.normSq (u 0) + Complex.normSq (u 1) = 1 := by
    have hre := congrArg Complex.re hu
    simpa [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self] using hre
  have hlag :
      Complex.normSq (star x ⬝ᵥ y) + Complex.normSq (x 0 * y 1 - x 1 * y 0) =
        (Complex.normSq (x 0) + Complex.normSq (x 1)) *
        (Complex.normSq (y 0) + Complex.normSq (y 1)) := by
    simp [dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
    ring
  rw [hunit x hx, hunit y hy, mul_one] at hlag
  linarith only [hlag, Complex.normSq_nonneg (x 0 * y 1 - x 1 * y 0)]

theorem traceless_matrix (A : QubitMatrix) (h : trace A = 0) :
    A 1 1 = -A 0 0 := by
  rw [Matrix.trace_fin_two] at h
  linear_combination h

theorem traceless_square (A : QubitMatrix) (h : trace A = 0) :
    A * A = (A 0 0 ^ 2 + A 0 1 * A 1 0) • (1 : QubitMatrix) := by
  have h11 := traceless_matrix A h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h11] <;> ring

theorem qubit_state_algebra (x y : QubitVector)
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
    let ρ := rankOneDensity x
    let σ := rankOneDensity y
    let X := ρ - σ
    let Y := ρ + σ - 1
    let ε := 1 - (trace (ρ * σ)).re
    trace X = 0 ∧ trace Y = 0 ∧
      X * X = (ε : ℂ) • (1 : QubitMatrix) ∧
      Y * Y = ((1 - ε : ℝ) : ℂ) • (1 : QubitMatrix) ∧ X * Y = -(Y * X) := by
  dsimp only
  let ρ := rankOneDensity x
  let σ := rankOneDensity y
  let X : QubitMatrix := ρ - σ
  let Y : QubitMatrix := ρ + σ - 1
  let ε : ℝ := 1 - (trace (ρ * σ)).re
  change trace X = 0 ∧ trace Y = 0 ∧
      X * X = (ε : ℂ) • (1 : QubitMatrix) ∧
      Y * Y = ((1 - ε : ℝ) : ℂ) • (1 : QubitMatrix) ∧ X * Y = -(Y * X)
  have hρ : trace ρ = 1 := density_trace x hx
  have hσ : trace σ = 1 := density_trace y hy
  have hρ₂ : ρ * ρ = ρ := (pure_state_handshake x hx (0 : QubitMatrix)).1
  have hσ₂ : σ * σ = σ := (pure_state_handshake y hy (0 : QubitMatrix)).1
  have ht : ((trace (ρ * σ)).re : ℂ) = trace (ρ * σ) := by
    change ((trace (rankOneDensity x * rankOneDensity y)).re : ℂ) = _
    rw [trace_density_mul, Complex.ofReal_re]
  have hX : trace X = 0 := by simp [X, hρ, hσ]
  have hY : trace Y = 0 := by norm_num [Y, hρ, hσ, trace_identity_qubit]
  have hXX : trace (X * X) = 2 * (ε : ℂ) := by
    unfold X ε
    simp only [sub_mul, mul_sub, trace_sub, hρ₂, hσ₂, hρ, hσ, Complex.ofReal_sub,
      Complex.ofReal_one, ht, trace_mul_comm σ ρ]
    ring
  have hYY : trace (Y * Y) = 2 * ((1 - ε : ℝ) : ℂ) := by
    unfold Y ε
    simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, trace_sub, trace_add,
      hρ₂, hσ₂, hρ, hσ, trace_identity_qubit, Complex.ofReal_sub, Complex.ofReal_one, ht,
      trace_mul_comm σ ρ]
    ring
  have hsquare (A : QubitMatrix) (hA : trace A = 0) (c : ℂ)
      (htA : trace (A * A) = 2 * c) : A * A = c • (1 : QubitMatrix) := by
    have hs := traceless_square A hA
    rw [hs, trace_smul, trace_identity_qubit, smul_eq_mul] at htA
    have heq : A 0 0 ^ 2 + A 0 1 * A 1 0 = c := by linear_combination htA / 2
    rw [hs, heq]
  refine ⟨hX, hY, hsquare X hX _ hXX, hsquare Y hY _ hYY, ?_⟩
  unfold X Y
  simp only [sub_mul, mul_sub, add_mul, mul_add, mul_one, one_mul, hρ₂, hσ₂]
  abel


theorem equal_density_endpoint (x y : QubitVector)
    (hx : star x ⬝ᵥ x = 1) (heq : rankOneDensity x = rankOneDensity y) :
    1 - (trace (rankOneDensity x * rankOneDensity y)).re = 0 := by
  rw [← heq, (pure_state_handshake x hx (0 : QubitMatrix)).1, density_trace x hx, Complex.one_re, sub_self]

theorem trace_density_real (x y : QubitVector) :
    ((trace (rankOneDensity x * rankOneDensity y)).re : ℂ) = trace (rankOneDensity x * rankOneDensity y) := by
  rw [trace_density_mul, Complex.ofReal_re]

theorem born_coordinates (x y z : QubitVector) (hz : star z ⬝ᵥ z = 1) :
    let B := (trace ((rankOneDensity x - rankOneDensity y) * rankOneDensity z)).re
    let v := (trace ((rankOneDensity x + rankOneDensity y - 1) * rankOneDensity z)).re
    1 + v + B = 2 * (trace (rankOneDensity x * rankOneDensity z)).re ∧
    1 + v - B = 2 * (trace (rankOneDensity y * rankOneDensity z)).re := by
  simp only [sub_mul, add_mul, one_mul, trace_sub, trace_add, density_trace z hz,
    Complex.add_re, Complex.sub_re, Complex.one_re]
  constructor <;> ring

end D5.S3.QuantumBounds.Designs.YangQubitHellinger
