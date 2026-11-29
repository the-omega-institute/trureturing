/- GID: D5/S3/Geometry/FixedCarrierGramRank/Rotation
   generality: G
   mirror-B: D5/B/S3/Geometry/FixedCarrierGramRank/Rotation
   mirror-E: none(waiver:exact-symbolic-construction)
   anchors: []
   utility: none
   digest: Construct rational rotations and cyclic coordinates for the fixed-carrier kernels. -/

module

import OmegaBuild.Commands
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring

/-!
Omega original.

Rational rotation powers and the order-six rotation in quadratic algebras.
-/

compile_only_with_mathlib

set_option autoImplicit false

public section

namespace Omega.Geometry.FixedCarrierGramRank

open QuadraticAlgebra

/-- The rational quadratic algebra with generator squaring to `-q`. -/
abbrev Plane (q : ℚ) := QuadraticAlgebra ℚ (-q) 0

/-- Real coordinates away from the five possible rational cosines of torsion rotations. -/
@[expose] def Admissible (r : ℚ) : Prop :=
  -1 < r ∧ r < 1 ∧ r ≠ -1 / 2 ∧ r ≠ 0 ∧ r ≠ 1 / 2

@[expose] def rotation (q c s : ℚ) (h : c ^ 2 + q * s ^ 2 = 1) :
    unitary (Plane q) :=
  ⟨⟨c, s⟩, mem_unitary (by
    simp [norm_def]
    nlinarith only [h])⟩

@[expose] def turn (r : ℚ) : unitary (Plane (1 - r ^ 2)) :=
  rotation (1 - r ^ 2) r 1 (by ring)

@[expose] def angle (r : ℚ) (n : ℤ) : Plane (1 - r ^ 2) :=
  ↑(turn r ^ n)

theorem plane_norm {q : ℚ} (u : unitary (Plane q)) :
    (u.val.re)^2 + q * (u.val.im)^2 = 1 := by
  simpa [norm_def, pow_two, mul_assoc] using norm_eq_one u.property

theorem plane_re_div {q : ℚ} (u v : unitary (Plane q)) :
    (u.val.re * v.val.re + q * u.val.im * v.val.im) = (u / v).val.re := by
  change _ = ((u * v⁻¹).val).re
  change _ = (u.val * star v.val).re
  simp

theorem plane_re_bound {q : ℚ} (hq : 0 ≤ q) (u : unitary (Plane q)) :
    |u.val.re| ≤ 1 := by
  have h := plane_norm u
  have hnonneg := mul_nonneg hq (sq_nonneg u.val.im)
  rw [abs_le]
  constructor <;> nlinarith only [h, hnonneg]

private theorem plane_im_eq_zero {q : ℚ} (hq : 0 < q) (u : unitary (Plane q))
    (hu : |u.val.re| = 1) : u.val.im = 0 := by
  have h := plane_norm u
  have hs : u.val.re ^ 2 = 1 := by
    rw [← sq_abs, hu]
    norm_num
  rw [hs, add_eq_left, mul_eq_zero] at h
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (h.resolve_left hq.ne')

theorem parameter_pos {r : ℚ} (hlo : -1 < r) (hhi : r < 1) : 0 < 1 - r ^ 2 := by
  nlinarith only [mul_pos (show 0 < 1 + r by linarith [hlo])
    (show 0 < 1 - r by linarith [hhi])]

theorem angle_recurrence (r : ℚ) (n : ℤ) :
    (angle r (n + 2)).re = 2 * r * (angle r (n + 1)).re - (angle r n).re := by
  have h (k : ℤ) : angle r (k + 1) = angle r k * (turn r).val := by
    simp [angle, zpow_add]
  rw [show n + 2 = n + 1 + 1 by omega, h, h]
  change (_ * (⟨r, 1⟩ : Plane (1 - r ^ 2)) * ⟨r, 1⟩).re =
    2 * r * (_ * (⟨r, 1⟩ : Plane (1 - r ^ 2))).re - _
  simp
  ring

@[simp] theorem angle_zero (r : ℚ) : angle r 0 = 1 := by simp [angle]
@[simp] theorem angle_one (r : ℚ) : (angle r 1).re = r := by simp [angle, turn, rotation]

/-- Twice an admissible rational coordinate is not an algebraic integer. -/
theorem Admissible.two_mul_not_integral {r : ℚ} (hr : Admissible r) :
    ¬ IsIntegral ℤ (2 * r) := by
  rintro h
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  change (k : ℚ) = 2 * r at hk
  have hlo : (-2 : ℚ) < (k : ℚ) := by linarith [hr.1]
  have hhi : (k : ℚ) < 2 := by linarith [hr.2.1]
  have hlo' : -2 < k := by exact_mod_cast hlo
  have hhi' : k < 2 := by exact_mod_cast hhi
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with he | he | he
  · apply hr.2.2.1
    norm_num [he] at hk
    linarith only [hk]
  · apply hr.2.2.2.1
    norm_num [he] at hk
    linarith only [hk]
  · apply hr.2.2.2.2
    norm_num [he] at hk
    linarith only [hk]

/-- A quadratic-algebra element is integral over the base exactly when its trace and norm are. -/
theorem isIntegral_iff_trace_norm {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] {a b : R} (z : QuadraticAlgebra R a b) :
    IsIntegral A z ↔ IsIntegral A (trace z) ∧ IsIntegral A (norm z) := by
  let Q := QuadraticAlgebra R a b
  constructor
  · intro hz
    let conj : Q →ₐ[R] Q :=
      { starRingEnd Q with
        commutes' := fun r => by
          change star (QuadraticAlgebra.C r : Q) = QuadraticAlgebra.C r
          ext <;> simp }
    have hzstar : IsIntegral A (star z) := hz.map (conj.restrictScalars A)
    have descend {r : R} (hr : IsIntegral A (algebraMap R Q r)) : IsIntegral A r :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A R Q)
        QuadraticAlgebra.algebraMap_injective).mp hr
    exact ⟨descend (algebraMap_trace_eq_add_star z ▸ hz.add hzstar),
      descend (algebraMap_norm_eq_mul_star z ▸ hz.mul hzstar)⟩
  · rintro ⟨htrace, hnorm⟩
    let S := integralClosure A R
    let t : S := ⟨trace z, htrace⟩
    let n : S := ⟨norm z, hnorm⟩
    apply isIntegral_trans (A := S) z
    open Polynomial in
    refine ⟨X ^ 2 + (C (-t) * X + C n), monic_X_pow_add degree_linear_lt, ?_⟩
    simpa [map_add, map_mul, map_pow, add_assoc, sub_eq_add_neg, Algebra.smul_def,
      Subalgebra.algebraMap_def, S, t, n] using sq_sub_trace_smul_add_norm_eq_zero z

theorem angle_re_strict {r : ℚ} (hr : Admissible r) {n : ℤ} (hn : n ≠ 0) :
    |(angle r n).re| < 1 := by
  refine lt_of_le_of_ne (plane_re_bound (parameter_pos hr.1 hr.2.1).le (turn r ^ n)) ?_
  intro he
  have him := plane_im_eq_zero (parameter_pos hr.1 hr.2.1) (turn r ^ n) he
  have hsq : (angle r n).re ^ 2 = 1 := by
    rw [← sq_abs, he]
    norm_num
  have hpower : (turn r ^ n)^2 = 1 := by
    apply Subtype.ext
    change angle r n ^ 2 = 1
    change (angle r n).im = 0 at him
    ext <;> simp [pow_two, him]
    linarith only [hsq]
  have hturn : IsOfFinOrder (turn r) := by
    apply isOfFinOrder_iff_zpow_eq_one.mpr
    refine ⟨n * 2, by omega, ?_⟩
    rw [zpow_mul]
    exact hpower
  apply hr.two_mul_not_integral
  obtain ⟨k, hk, hpow⟩ := (Submonoid.isOfFinOrder_coe.mpr hturn).exists_pow_eq_one
  have hi : IsIntegral ℤ (turn r).val := IsIntegral.of_pow hk (hpow ▸ isIntegral_one)
  have htrace := ((isIntegral_iff_trace_norm (A := ℤ) _).mp hi).1
  simpa only [trace_def, zero_mul, add_zero, turn, rotation] using htrace

@[expose] def cyclicRe (k : ZMod 6) : ℚ :=
  (![1, 1 / 2, -1 / 2, -1, -1 / 2, 1 / 2] : Fin 6 → ℚ) k

@[expose] def cyclicIm (k : ZMod 6) : ℚ :=
  (![0, 1 / 2, 1 / 2, 0, -1 / 2, -1 / 2] : Fin 6 → ℚ) k

theorem cyclic_re_sub :
    ∀ k h : ZMod 6, cyclicRe (k - h) = cyclicRe k * cyclicRe h + 3 * cyclicIm k * cyclicIm h := by
  decide +kernel

theorem cyclic_bound : ∀ k : ZMod 6, |cyclicRe k| ≤ 1 := by
  intro k
  fin_cases k <;> norm_num [cyclicRe]

theorem cyclic_re_one : ∀ k : ZMod 6, cyclicRe k = 1 ↔ k = 0 := by
  decide +kernel

theorem angle_re_sub (r : ℚ) (n m : ℤ) :
    (angle r (n - m)).re =
      (angle r n).re * (angle r m).re + (1 - r ^ 2) * (angle r n).im * (angle r m).im := by
  rw [angle, zpow_sub]
  exact (plane_re_div (turn r ^ n) (turn r ^ m)).symm

theorem angle_two (r : ℚ) : (angle r 2).re = 2 * r ^ 2 - 1 := by
  simpa [re_one, pow_two, mul_assoc] using angle_recurrence r 0

theorem angle_neg_one (r : ℚ) : (angle r (-1)).re = r := by
  rw [show (-1 : ℤ) = -(1 : ℤ) by norm_num, angle, zpow_neg]
  change (star (↑(turn r ^ (1 : ℤ)) : Plane (1 - r ^ 2))).re = _
  simp [turn, rotation]

end Omega.Geometry.FixedCarrierGramRank
