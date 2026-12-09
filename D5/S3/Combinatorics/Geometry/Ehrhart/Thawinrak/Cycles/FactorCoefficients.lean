/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/FactorCoefficients
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Factor Coefficients for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.CycleGeneratingFunctions
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false

namespace ThawinrakCycles

open PowerSeries Finset
open scoped BigOperators

private noncomputable def falling (u d : ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ)⁻¹ * ∏ i ∈ range n, (u - i * d)

private noncomputable abbrev fallingSeries (u d : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (falling u d)

private noncomputable abbrev geometric : PowerSeries ℚ := PowerSeries.mk 1

private noncomputable abbrev scaledGeom (w : ℚ) : PowerSeries ℚ := rescale w geometric

private noncomputable abbrev eulerArg : PowerSeries ℚ := geometric * X

private noncomputable abbrev expOf (f : PowerSeries ℚ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst f

private theorem geometric_inv : geometric * (1 - X) = 1 :=
  mk_one_mul_one_sub_eq_one ℚ

private theorem scaledGeom_inv (w : ℚ) : scaledGeom w * (1 - C w * X) = 1 := by
  have h := congrArg (rescale w) geometric_inv
  simpa only [map_mul, map_sub, map_one, rescale_X] using h

private theorem eulerArg_constant : constantCoeff eulerArg = 0 := by
  rw [map_mul, constantCoeff_X, mul_zero]

private theorem eulerArg_hasSubst : HasSubst eulerArg := .of_constantCoeff_zero eulerArg_constant

private theorem derivative_geometric : derivative geometric = geometric ^ 2 := by
  have h := congrArg (derivative (R := ℚ)) geometric_inv
  rw [Derivation.leibniz, derivative_one, map_sub, derivative_one, derivative_X] at h
  simp only [smul_eq_mul, zero_sub, mul_neg, mul_one] at h
  calc
    derivative geometric = (derivative geometric * (1 - X) + -geometric) * geometric +
        geometric ^ 2 := by
      rw [add_mul, mul_assoc (derivative geometric), mul_comm (1 - X), geometric_inv]
      ring
    _ = _ := by
      rw [show derivative geometric * (1 - X) + -geometric = 0 by
        simpa only [add_comm, mul_comm] using h, zero_mul, zero_add]

private theorem derivative_eulerArg : derivative eulerArg = geometric ^ 2 := by
  have h : geometric * X + 1 = geometric := by
    rw [← geometric_inv, mul_sub, mul_one]
    ring
  rw [Derivation.leibniz, derivative_geometric, derivative_X]
  simp only [smul_eq_mul, mul_one]
  calc
    _ = geometric * (geometric * X + 1) := by ring
    _ = _ := by rw [h, pow_two]

private theorem falling_succ (u d : ℚ) (n : ℕ) :
    falling u d (n + 1) * (n + 1) = (u - n * d) * falling u d n := by
  unfold falling
  rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  simp only [mul_comm]

private theorem fallingSeries_ode (u d : ℚ) :
    (1 + C d * X) * derivative (fallingSeries u d) = C u * fallingSeries u d := by
  ext n
  rw [add_mul, one_mul, mul_assoc (C d), map_add,
    coeff_derivative, coeff_mk, coeff_C_mul, coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul]
    simpa using falling_succ u d 0
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mk]
    rw [falling_succ u d (n + 1)]
    push_cast
    ring

private noncomputable abbrev eulerSeries (u w : ℚ) : PowerSeries ℚ :=
  (fallingSeries u (1 - w)).subst eulerArg

private theorem euler_const (u w : ℚ) : constantCoeff (eulerSeries u w) = 1 := by
  change MvPowerSeries.constantCoeff _ = _
  rw [constantCoeff_subst_of_constantCoeff_zero eulerArg_constant]
  simp [falling]

private theorem euler_ode (u w : ℚ) :
    derivative (eulerSeries u w) =
      eulerSeries u w * (C u * (geometric * scaledGeom w)) := by
  let alg : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom eulerArg_hasSubst
  have h := congrArg alg (fallingSeries_ode u (1 - w))
  simp only [map_mul, map_add, map_one, alg, coe_substAlgHom, subst_C, subst_X eulerArg_hasSubst] at h
  change (1 + C (1 - w) * eulerArg) *
    (derivative (fallingSeries u (1 - w))).subst eulerArg =
    C u * eulerSeries u w at h
  have hfac : 1 + C (1 - w) * eulerArg = (1 - C w * X) * geometric := by
    conv_lhs => rw [← geometric_inv]
    rw [map_sub, map_one]
    ring
  have hinv : (geometric * (1 - C w * X)) * (scaledGeom w * (1 - X)) = 1 := by
    calc
      _ = (geometric * (1 - X)) * (scaledGeom w * (1 - C w * X)) := by ring
      _ = _ := by rw [geometric_inv, scaledGeom_inv, mul_one]
  rw [hfac] at h
  have h' := congrArg (fun f => f * (scaledGeom w * (1 - X))) h
  have hb : (derivative (fallingSeries u (1 - w))).subst eulerArg =
      (C u * eulerSeries u w) * (scaledGeom w * (1 - X)) := by
    change _ * _ * _ = _ at h'
    rw [mul_right_comm, mul_comm (1 - C w * X), hinv, one_mul] at h'
    exact h'
  change derivative ((fallingSeries u (1 - w)).subst eulerArg) = _
  rw [derivative_subst eulerArg_hasSubst, hb, derivative_eulerArg]
  calc
    _ = (eulerSeries u w * (C u * (geometric * scaledGeom w))) *
          (geometric * (1 - X)) := by ring
    _ = _ := by rw [geometric_inv, mul_one]

private theorem ode_unique {F G H : PowerSeries ℚ}
    (h0 : constantCoeff F = constantCoeff G)
    (hF : derivative F = F * H) (hG : derivative G = G * H) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hs : coeff n (F * H) = coeff n (G * H) := by
        rw [coeff_mul, coeff_mul]
        apply sum_congr rfl
        intro ij hij
        have hij' := mem_antidiagonal.mp hij
        rw [ih ij.1 (by omega)]
      have hf := congrArg (coeff n) hF
      have hg := congrArg (coeff n) hG
      rw [coeff_derivative] at hf hg
      exact mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0)
        (hf.trans (hs.trans hg.symm))

private theorem expOf_ode {B : PowerSeries ℚ} (hB : constantCoeff B = 0) :
    derivative (expOf B) = expOf B * derivative B := by
  rw [derivative_subst (.of_constantCoeff_zero hB), derivative_exp]

private theorem expOf_const {B : PowerSeries ℚ} (hB : constantCoeff B = 0) :
    constantCoeff (expOf B) = 1 := by
  change MvPowerSeries.constantCoeff _ = _
  rw [constantCoeff_subst_of_constantCoeff_zero hB]
  simp

private noncomputable abbrev auxiliaryExponent (u w : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun r => (u * ∑ j ∈ range r, w ^ j) / r

private noncomputable abbrev principalExponent (w : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun r => (∑ j ∈ range (r + 1), w ^ j) / r

private theorem coeff_geom_product (w : ℚ) (n : ℕ) :
    coeff n (geometric * scaledGeom w) = ∑ j ∈ range (n + 1), w ^ j := by
  rw [mul_comm geometric, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [coeff_rescale]

private theorem aux_ode (u w : ℚ) :
    derivative (auxiliaryExponent u w) = C u * (geometric * scaledGeom w) := by
  ext n
  rw [coeff_derivative, coeff_mk, coeff_C_mul, coeff_geom_product, Nat.cast_succ]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

private theorem principal_ode (w : ℚ) :
    derivative (principalExponent w) = geometric + C w * (geometric * scaledGeom w) := by
  ext n
  rw [coeff_derivative, coeff_mk, map_add, coeff_mk, coeff_C_mul, coeff_geom_product, Nat.cast_succ]
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hn, sum_range_succ']
  simp only [Pi.one_apply, pow_zero, pow_succ', ← mul_sum, add_comm]

private theorem auxiliary_euler_exp (u w : ℚ) :
    eulerSeries u w = expOf (auxiliaryExponent u w) := by
  have h0 : constantCoeff (auxiliaryExponent u w) = 0 := by
    simp
  apply ode_unique (H := derivative (auxiliaryExponent u w))
  · rw [euler_const, expOf_const h0]
  · rw [aux_ode, euler_ode]
  · exact expOf_ode h0

private theorem principal_euler_exp (w : ℚ) :
    geometric * eulerSeries w w = expOf (principalExponent w) := by
  have h0 : constantCoeff (principalExponent w) = 0 := by
    simp
  apply ode_unique (H := derivative (principalExponent w))
  · rw [map_mul, euler_const, expOf_const h0, mul_one]
    simp
  · rw [Derivation.leibniz, derivative_geometric, euler_ode, principal_ode]
    simp only [smul_eq_mul]
    ring
  · exact expOf_ode h0

/-- Division-free generating function identity underlying source (48). -/
theorem auxiliary_series_identity (v : ℕ) (w : ℚ) :
    (PowerSeries.mk fun n => (psi n v).eval w).subst (PowerSeries.mk 1 * X) =
      (PowerSeries.exp ℚ).subst (PowerSeries.mk fun r =>
        ((v : ℚ) * ∑ j ∈ range r, w ^ (j + 1)) / r) := by
  have h (n : ℕ) : (psi n v).eval w = falling ((v : ℚ) * w) (1 - w) n := by
    change Polynomial.evalRingHom w (psi n v) = _
    simp only [psi, falling, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  simp_rw [h]
  rw [show (fallingSeries ((v : ℚ) * w) (1 - w)).subst eulerArg = _ from auxiliary_euler_exp _ _]
  apply congrArg (fun b : PowerSeries ℚ => (PowerSeries.exp ℚ).subst b)
  ext r
  simp only [coeff_mk, pow_succ', ← mul_sum, mul_assoc]

/-- Division-free generating function identity underlying source (36). -/
theorem principal_series_identity (w : ℚ) :
    (PowerSeries.mk 1) * ((PowerSeries.mk fun n => (psi n 1).eval w).subst
      (PowerSeries.mk 1 * X)) =
      (PowerSeries.exp ℚ).subst (PowerSeries.mk fun r =>
        (∑ j ∈ range (r + 1), w ^ j) / r) := by
  have h := auxiliary_series_identity 1 w
  have hs : (PowerSeries.mk fun n => (psi n 1).eval w).subst eulerArg = eulerSeries w w := by
    rw [h, auxiliary_euler_exp]
    congr 2
    funext r
    simp only [Nat.cast_one, one_mul, pow_succ', ← mul_sum]
  rw [hs, principal_euler_exp]


end ThawinrakCycles
