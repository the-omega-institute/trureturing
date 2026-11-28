/- GID: D5/S3/VertexAlgebra/StateField/C48MLDEUniqueness
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48MLDEUniqueness
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The constant coefficient determines formal solutions of the c = 48 fourth-order MLDE. -/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import OmegaBuild.Commands

/-!
# Uniqueness for the normalized c = 48 MLDE

Write the character as `q⁻² f` with `f : PowerSeries ℂ`. The operators below act
on `f` after factoring out `q⁻²` in Tuite and Van's fourth-order equation.
[Fourth-order equation in Section 6](https://arxiv.org/html/1401.5229#S6.EGx37)

For fixed coefficient series with the prescribed Eisenstein constant terms,
the degree-`n` coefficient of the first possible difference is multiplied by
the indicial value at `n - 2`. The only integral indicial root is `-2`, so
equality of constant coefficients gives uniqueness.
-/

compile_only_with_mathlib

public section

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48MLDEUniqueness

open PowerSeries (X coeff constantCoeff)

noncomputable section

abbrev Series := PowerSeries ℂ

private def euler : Series →ₗ[ℂ] Series :=
  (LinearMap.mulLeft ℂ X).comp (PowerSeries.derivative : Derivation ℂ Series Series).toLinearMap

/-- The iterated Serre derivative on the series after factoring out `q⁻²`. -/
private def D (E2 : Series) : ℕ → Series →ₗ[ℂ] Series
  | 0 => LinearMap.id
  | m + 1 =>
    (euler - (2 : ℂ) • LinearMap.id + (2 * (m : ℂ)) • LinearMap.mulLeft ℂ E2).comp
      (D E2 m)

/-- On the factored series, the Euler operator is shifted by `-2`. -/
private theorem D_succ_apply (E2 : Series) (m : ℕ) (f : Series) :
    D E2 (m + 1) f =
      X * PowerSeries.derivative (D E2 m f) - (2 : ℂ) • D E2 m f +
        (2 * (m : ℂ)) • (E2 * D E2 m f) := by
  simp only [D, euler, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe]

private def a4 : ℂ := 578 * 48 - 7
private def a2 : ℂ := (5 / 2) * (168 * 48 ^ 3 + 2979 * 48 ^ 2 + 15884 * 48 - 4936)
private def a1 : ℂ :=
  (35 / 2) * (25 * 48 ^ 4 + 661 * 48 ^ 3 + 4368 * 48 ^ 2 + 10852 * 48 + 1144)
private def a0 : ℂ :=
  (75 / 16) * 48 * (14 * 48 ^ 4 + 425 * 48 ^ 3 + 3672 * 48 ^ 2 + 5568 * 48 + 9216)

/-- Tuite–Van's fourth-order MLDE operator specialized to c = 48. -/
def mlde (E2 E4 E6 : Series) : Series →ₗ[ℂ] Series :=
  a4 • D E2 4 - a2 • (LinearMap.mulLeft ℂ E4).comp (D E2 2) -
    a1 • (LinearMap.mulLeft ℂ E6).comp (D E2 1) - a0 • LinearMap.mulLeft ℂ (E4 ^ 2)

private def indicialD : ℕ → ℂ → ℂ
  | 0, _ => 1
  | m + 1, x => (x - (m : ℂ) / 6) * indicialD m x

/-- The indicial polynomial in the exponent of the original Laurent series. -/
private def indicial (x : ℂ) : ℂ :=
  a4 * indicialD 4 x - a2 * (1 / 720) * indicialD 2 x -
    a1 * (-1 / 30240) * indicialD 1 x - a0 * (1 / 720) ^ 2

private theorem indicial_factorization (x : ℂ) :
    indicial x = (x + 2) * (27737 * (x - 1) ^ 3 + 712 * (x - 1) + 225) := by
  simp only [indicial, indicialD, a4, a2, a1, a0]
  ring

private theorem indicial_ne_zero_of_int {x : ℤ} (hx : x ≠ -2) :
    indicial (x : ℂ) ≠ 0 := by
  have hlinear : x + 2 ≠ 0 := by omega
  have hcubic : 27737 * (x - 1) ^ 3 + 712 * (x - 1) + 225 ≠ 0 := by
    by_cases h : 1 ≤ x
    · have hpow : 0 ≤ (x - 1) ^ 3 := pow_nonneg (by omega) _
      exact ne_of_gt (by omega)
    · have hpow : (x - 1) ^ 3 ≤ 0 := by
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by omega)
      exact ne_of_lt (by omega)
  rw [indicial_factorization]
  exact mul_ne_zero (by exact_mod_cast hlinear) (by exact_mod_cast hcubic)

private theorem coeff_euler (n : ℕ) (f : Series) :
    coeff n (X * PowerSeries.derivative f) = (n : ℂ) * coeff n f := by
  cases n with
  | zero => simp only [PowerSeries.coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]

/-- In the degree-`n` convolution, only `(0, n)` can survive. -/
private theorem coeff_mul_of_prefix {A f : Series} {n : ℕ}
    (hf : ∀ k < n, coeff k f = 0) :
    coeff n (A * f) = constantCoeff A * coeff n f := by
  rw [PowerSeries.coeff_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine Finset.sum_eq_single_of_mem (0, n)
    (Finset.mem_antidiagonal.mpr (Nat.zero_add n)) ?_
  rintro ⟨i, j⟩ hij hne
  have hsum : i + j = n := Finset.mem_antidiagonal.mp hij
  have hi : i ≠ 0 := by
    intro h
    subst i
    simp only [zero_add] at hsum
    subst j
    exact hne rfl
  rw [hf j (by omega), mul_zero]

private theorem coeff_D {E2 f : Series} (h2 : constantCoeff E2 = -1 / 12)
    (m : ℕ) {n : ℕ} (hf : ∀ k < n, coeff k f = 0) :
    coeff n (D E2 m f) = indicialD m ((n : ℂ) - 2) * coeff n f := by
  induction m generalizing n with
  | zero => simp only [D, LinearMap.id_apply, indicialD, one_mul]
  | succ m ih =>
    have hprefix : ∀ k < n, coeff k (D E2 m f) = 0 := by
      intro k hk
      rw [ih (n := k) (fun j hj => hf j (hj.trans hk)), hf k hk, mul_zero]
    simp only [D_succ_apply, map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
      coeff_euler, coeff_mul_of_prefix hprefix, h2, ih hf, indicialD]
    ring

/-- The first potentially nonzero coefficient is multiplied by the indicial value. -/
private theorem coeff_mlde_of_prefix {E2 E4 E6 f : Series}
    (h2 : constantCoeff E2 = -1 / 12) (h4 : constantCoeff E4 = 1 / 720)
    (h6 : constantCoeff E6 = -1 / 30240) {n : ℕ} (hf : ∀ k < n, coeff k f = 0) :
    coeff n (mlde E2 E4 E6 f) = indicial ((n : ℂ) - 2) * coeff n f := by
  have hprefix (m : ℕ) : ∀ k < n, coeff k (D E2 m f) = 0 := by
    intro k hk
    rw [coeff_D h2 m (n := k) (fun j hj => hf j (hj.trans hk)), hf k hk, mul_zero]
  have hD (m : ℕ) := coeff_D h2 m hf
  simp only [mlde, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_mul_of_prefix (hprefix 2), coeff_mul_of_prefix (hprefix 1),
    coeff_mul_of_prefix hf, hD, map_pow, h4, h6, indicial]
  ring

/-- In particular, two solutions normalized to constant coefficient one coincide. -/
theorem eq_of_solutions {E2 E4 E6 f g : Series}
    (h2 : constantCoeff E2 = -1 / 12) (h4 : constantCoeff E4 = 1 / 720)
    (h6 : constantCoeff E6 = -1 / 30240)
    (hf : mlde E2 E4 E6 f = 0) (hg : mlde E2 E4 E6 g = 0)
    (hfg : constantCoeff f = constantCoeff g) : f = g := by
  have hsol : mlde E2 E4 E6 (f - g) = 0 := by
    rw [map_sub, hf, hg, sub_self]
  have hzero (n : ℕ) : coeff n (f - g) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst n
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hfg, sub_self]
      · have hx : (n : ℤ) - 2 ≠ -2 := by omega
        have hne : indicial ((n : ℂ) - 2) ≠ 0 := by
          simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_two] using
            indicial_ne_zero_of_int hx
        have hcoeff := coeff_mlde_of_prefix h2 h4 h6 ih
        rw [hsol, map_zero] at hcoeff
        exact (mul_eq_zero.mp hcoeff.symm).resolve_left hne
  apply PowerSeries.ext
  intro n
  exact sub_eq_zero.mp (by simpa only [map_sub] using hzero n)

end

end D5.S3.VertexAlgebra.StateField.C48MLDEUniqueness
