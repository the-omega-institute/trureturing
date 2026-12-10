/- GID: D5/S3/Zeros/Symmetry/FiniteLaguerreCutoffObstruction
   generality: G
   mirror-B: D5/B/S3/Zeros/Symmetry/FiniteLaguerreCutoffObstruction
   mirror-E: none(waiver:uniform-polynomial-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Zeros/Symmetry/FiniteLaguerreCutoffObstruction.claim; result=D5/S3/Zeros/Symmetry/FiniteLaguerreCutoffObstruction.result; claim=D5/S3/Zeros/Symmetry/FiniteLaguerreCutoffObstruction.claim
   digest: No finite all-center generalized Laguerre cutoff detects all nonreal polynomial zeros. -/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega
public import Lean.Elab.Tactic.NormCast
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Data.Nat.Choose.Basic

public section

/-! Uniform finite Laguerre cutoffs fail for an explicit even polynomial family. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Zeros.Symmetry.FiniteLaguerreCutoffObstruction

open Polynomial

/-- The full vertical product; its coefficient at `2*k` is the generalized
Laguerre expression of order `k`. -/
def verticalProduct (p : ℝ[X]) (x : ℝ) : ℂ[X] :=
  (p.map Complex.ofRealHom).comp (C (x : ℂ) + C Complex.I * X) *
    (p.map Complex.ofRealHom).comp (C (x : ℂ) - C Complex.I * X)

/-- Some fixed finite cutoff suffices for every nonzero even real polynomial,
with the tests imposed at every real center. -/
def claim : Prop :=
  ∃ N : ℕ, ∀ p : ℝ[X], p ≠ 0 →
    (∀ x : ℝ, p.eval (-x) = p.eval x) →
    (∀ (x : ℝ) (k : ℕ), k ≤ N →
      0 ≤ ((verticalProduct p x).coeff (2 * k)).re) →
    ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → z.im = 0

private def witness (N : ℕ) : ℝ[X] := X ^ (2 * N) * (X ^ 2 + 1)

private def row (m : ℕ) (a : ℝ) : ℝ[X] :=
  (X + C a) ^ (m + 2) + C (2 * a + 1) * (X + C a) ^ m -
    C 2 * (X * (X + C a) ^ m)

private theorem row_nonnegative (N k : ℕ) (hk : k ≤ N) (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ (row (2 * N) a).coeff k := by
  cases k with
  | zero =>
    simp only [row, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero,
      coeff_X_add_C_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_zero,
      sub_zero, Nat.sub_zero]
    positivity
  | succ j =>
    have hj : j < N := by omega
    have hc : ((2 * N).choose j : ℝ) ≤ (2 * N).choose (j + 1) := by
      exact_mod_cast Nat.choose_le_succ_of_lt_half_left (n := 2 * N) (r := j) (by omega)
    have he : 2 * N - j = (2 * N - (j + 1)) + 1 := by omega
    simp only [row, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul,
      coeff_X_add_C_pow]
    rw [he, pow_succ]
    have hmain : 0 ≤ a ^ (2 * N + 2 - (j + 1)) *
        (((2 * N + 2).choose (j + 1) : ℕ) : ℝ) := by positivity
    have hzero : 0 ≤ a ^ (2 * N - (j + 1)) *
        (((2 * N).choose (j + 1) : ℕ) : ℝ) := by positivity
    have hgap : 0 ≤ 2 * (a ^ (2 * N - (j + 1)) * a) *
        (((2 * N).choose (j + 1) : ℝ) - (2 * N).choose j) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hc)
    nlinarith

private theorem vertical_witness (N : ℕ) (x : ℝ) :
    verticalProduct (witness N) x =
      ((row (2 * N) (x ^ 2)).map Complex.ofRealHom).comp (X ^ 2) := by
  let a : ℂ[X] := C (x : ℂ)
  let b : ℂ[X] := C Complex.I * X
  have hb : b ^ 2 = -(X ^ 2) := by
    dsimp [b]
    rw [mul_pow, ← C_pow, Complex.I_sq]
    simp
  have hbase : (a + b) * (a - b) = X ^ 2 + C ((x : ℂ) ^ 2) := by
    have ha : a ^ 2 = C ((x : ℂ) ^ 2) := by simp [a]
    linear_combination ha - hb
  have hquad : ((a + b) ^ 2 + 1) * ((a - b) ^ 2 + 1) =
      (X ^ 2 + C ((x : ℂ) ^ 2)) ^ 2 +
        C (2 * (x : ℂ) ^ 2 + 1) - 2 * X ^ 2 := by
    have ha : a ^ 2 = C ((x : ℂ) ^ 2) := by simp [a]
    have hc : C (2 * (x : ℂ) ^ 2 + 1) = 2 * a ^ 2 + 1 := by simp [a, C_ofNat]
    rw [hc, ← ha]
    linear_combination (b ^ 2 - X ^ 2 - 2 * a ^ 2 + 2) * hb
  simp only [verticalProduct, witness, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, mul_comp, pow_comp,
    X_comp, add_comp, one_comp]
  change ((a + b) ^ (2 * N) * ((a + b) ^ 2 + 1)) *
      ((a - b) ^ (2 * N) * ((a - b) ^ 2 + 1)) = _
  rw [show ((a + b) ^ (2 * N) * ((a + b) ^ 2 + 1)) *
      ((a - b) ^ (2 * N) * ((a - b) ^ 2 + 1)) =
      ((a + b) * (a - b)) ^ (2 * N) *
        (((a + b) ^ 2 + 1) * ((a - b) ^ 2 + 1)) by rw [mul_pow]; ring]
  rw [hbase, hquad]
  simp only [row, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, sub_comp, add_comp,
    pow_comp, mul_comp, X_comp, C_comp, Complex.ofRealHom_eq_coe]
  norm_cast
  simp only [C_ofNat]
  ring

private theorem witness_nonnegative (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    0 ≤ ((verticalProduct (witness N) x).coeff (2 * k)).re := by
  rw [vertical_witness]
  change 0 ≤ ((Polynomial.expand ℂ 2
    ((row (2 * N) (x ^ 2)).map Complex.ofRealHom)).coeff (2 * k)).re
  rw [Polynomial.coeff_expand_mul' (by decide : 0 < 2)]
  simp only [coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
  exact row_nonnegative N k hk (x ^ 2) (sq_nonneg x)

/-- Arbitrarily long finite initial segments of the all-center Laguerre
inequalities hold for nonzero even polynomials with nonreal roots. -/
theorem result : ¬ claim := by
  rintro ⟨N, hN⟩
  have hp : witness N ≠ 0 := by
    intro hz
    have h := congrArg (Polynomial.eval (1 : ℝ)) hz
    norm_num [witness] at h
  have heven (x : ℝ) : (witness N).eval (-x) = (witness N).eval x := by
    simp [witness, pow_mul]
  have h := hN (witness N) hp heven (fun x k hk => witness_nonnegative N k hk x)
  have hz : (((witness N).map Complex.ofRealHom).eval Complex.I) = 0 := by
    simp [witness, Complex.I_sq]
  have hi := h Complex.I hz
  norm_num at hi

#print axioms result

end D5.S3.Zeros.Symmetry.FiniteLaguerreCutoffObstruction
