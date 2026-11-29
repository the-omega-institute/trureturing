/- GID: D5/S3/Combinatorics/Permanental/SunTrigonometric/OddCyclicTrigColumns
   generality: G
   mirror-B: none(waiver:covered-by-sun-trigonometric-permanents-blueprint)
   mirror-E: none(waiver:direct-lean-proof-component)
   anchors: []
   utility: none
   digest: Integral group algebra columns encode the sine and tangent ratios. -/

module

public import D5.S3.Combinatorics.Permanental.SunTrigonometric.OddCyclicPermanent
public import D5.S3.Combinatorics.Permanental.SunTrigonometric.OddCyclicTrigProducts
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Sine and tangent ratios at odd-order characters have integer coefficients in
the cyclic group algebra. The alternating geometric sum constructs the
tangent coefficients without dividing in the group algebra.
-/

public section

noncomputable section

open Finset

namespace Omega.OddCyclic

private def basis {n : ℕ} (k : ZMod n) : AddMonoidAlgebra ℤ (ZMod n) :=
  AddMonoidAlgebra.single k 1

@[simp] private theorem basis_zero {n : ℕ} : basis (0 : ZMod n) = 1 := rfl

@[simp] private theorem basis_add {n : ℕ} (a b : ZMod n) :
    basis (a + b) = basis a * basis b := by
  simp [basis, AddMonoidAlgebra.single_mul_single]

@[simp] private theorem basis_pow {n : ℕ} (a : ZMod n) (r : ℕ) :
    basis a ^ r = basis (r • a) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ih, succ_nsmul, basis_add]

@[simp] private theorem invert_basis {n : ℕ} (a : ZMod n) : invert (basis a) = basis (-a) :=
  invert_single _ _

@[simp] private theorem augmentation_basis {n : ℕ} (a : ZMod n) : augmentation (basis a) = 1 :=
  augmentation_single _ _

@[simp] private theorem evaluate_basis {n : ℕ} [NeZero n] (j a : ZMod n) :
    evaluate j (basis a) = ZMod.stdAddChar (j * a) := by simp [basis]

/-- The finite Laurent polynomial for `sin(k x) / sin x`. -/
def sineColumn {n : ℕ} : ℕ → AddMonoidAlgebra ℤ (ZMod n)
  | 0 => 0
  | 1 => 1
  | k + 2 => (basis 1 + basis (-1)) * sineColumn (k + 1) - sineColumn k

theorem invert_sineColumn {n : ℕ} (k : ℕ) : invert (sineColumn (n := n) k) = sineColumn k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [sineColumn]
  | one => simp [sineColumn]
  | more k h₀ h₁ => simp [sineColumn, h₀, h₁, add_comm]

theorem augmentation_sineColumn {n : ℕ} (k : ℕ) :
    augmentation (sineColumn (n := n) k) = (k : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [sineColumn]
  | one => simp [sineColumn]
  | more k h₀ h₁ =>
    simp only [sineColumn, map_sub, map_mul, map_add, augmentation_basis, h₀, h₁,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

private def geom {R : Type*} [Ring R] (z : R) (k : ℕ) : R := ∑ r ∈ range k, z ^ r

private def monomial {n : ℕ} (k : ℕ) : AddMonoidAlgebra ℤ (ZMod n) :=
  basis (k : ZMod n)

/-- The integral group-algebra coefficient for the tangent ratio. -/
def tangentColumn (m k : ℕ) : AddMonoidAlgebra ℤ (ZMod (m + m + 1)) :=
  1 + (geom (monomial 1) k - 1) * geom (-monomial k) (m + m + 1)

private theorem geom_monomial_mul {n : ℕ} (k : ℕ) :
    geom (monomial (n := n) 1) k * (monomial 1 - 1) = monomial k - 1 := by
  simpa [geom, monomial, nsmul_eq_mul] using geom_sum_mul (monomial (n := n) 1) k

private theorem alternating_geom_mul (m k : ℕ) :
    geom (-monomial (n := m + m + 1) k) (m + m + 1) * (1 + monomial k) = 2 := by
  have hp : monomial (n := m + m + 1) k ^ (m + m + 1) = 1 := by
    simp [monomial, nsmul_eq_mul]
  have ho : Odd (m + m + 1) := ⟨m, by omega⟩
  have h := geom_sum_mul_neg (-monomial (n := m + m + 1) k) (m + m + 1)
  simpa [geom, ho.neg_pow, hp, one_add_one_eq_two] using h

private theorem tangentColumn_mul (m k : ℕ) :
    tangentColumn m k * (1 + monomial k) = (1 + monomial 1) * geom (monomial 1) k := by
  have h := geom_monomial_mul (n := m + m + 1) k
  unfold tangentColumn
  rw [add_mul, one_mul, mul_assoc, alternating_geom_mul]
  linear_combination -h

theorem augmentation_tangentColumn (m k : ℕ) :
    augmentation (tangentColumn m k) = (k : ℤ) := by
  have h := congrArg (augmentation (n := m + m + 1)) (tangentColumn_mul m k)
  simp only [map_mul, map_add, map_one, monomial, augmentation_basis, geom, map_sum, map_pow,
    one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  linarith

private theorem geom_invert_mul {n : ℕ} (k : ℕ) :
    (1 + basis (-1 : ZMod n)) * geom (basis (-1 : ZMod n)) k =
      basis (-(k : ZMod n)) * ((1 + basis (1 : ZMod n)) * geom (basis (1 : ZMod n)) k) := by
  cases k with
  | zero => simp [geom]
  | succ k =>
    have hg : geom (basis (-1 : ZMod n)) (k + 1) =
        basis (-(k : ZMod n)) * geom (basis (1 : ZMod n)) (k + 1) := by
      unfold geom
      rw [Finset.mul_sum, ← Finset.sum_flip]
      apply Finset.sum_congr rfl
      intro r hr
      rw [mem_range] at hr
      rw [basis_pow, basis_pow, ← basis_add]
      congr 1
      simp only [nsmul_eq_mul, mul_neg, mul_one, Nat.cast_sub (by omega : r ≤ k)]
      abel
    rw [hg, ← mul_assoc, ← mul_assoc (basis _)]
    congr 1
    rw [add_mul, one_mul, ← basis_add, mul_add, mul_one, ← basis_add]
    have h₁ : (-1 : ZMod n) + -(k : ZMod n) = -((k + 1 : ℕ) : ZMod n) := by
      push_cast
      ring
    have h₂ : -((k + 1 : ℕ) : ZMod n) + 1 = -(k : ZMod n) := by
      push_cast
      ring
    rw [h₁, h₂]
    exact add_comm _ _

theorem invert_tangentColumn (m k : ℕ) : invert (tangentColumn m k) = tangentColumn m k := by
  have h := congrArg (invert (n := m + m + 1)) (tangentColumn_mul m k)
  simp only [map_mul, map_add, map_one, monomial, invert_basis, geom, map_sum, map_pow] at h
  have hg := geom_invert_mul (n := m + m + 1) k
  simp only [Nat.cast_one] at h
  unfold geom at hg
  rw [hg] at h
  have hc : basis (k : ZMod (m + m + 1)) * basis (-(k : ZMod (m + m + 1))) = 1 := by
    rw [← basis_add, add_neg_cancel, basis_zero]
  have hx : basis (k : ZMod (m + m + 1)) * (1 + basis (-(k : ZMod (m + m + 1)))) =
      1 + basis (k : ZMod (m + m + 1)) := by
    rw [mul_add, mul_one, hc]
    exact add_comm _ _
  have he : invert (tangentColumn m k) * (1 + monomial k) =
      (1 + monomial 1) * geom (monomial 1) k := by
    calc
      _ = basis (k : ZMod (m + m + 1)) *
          (invert (tangentColumn m k) * (1 + basis (-(k : ZMod (m + m + 1))))) := by
        rw [mul_left_comm, hx]
        rfl
      _ = _ := by rw [h, ← mul_assoc, hc, one_mul]; rfl
  have heq : (invert (tangentColumn m k) - tangentColumn m k) * (1 + monomial k) = 0 := by
    rw [sub_mul, he, tangentColumn_mul, sub_self]
  have hz := congrArg (fun a => a * geom (-monomial k) (m + m + 1)) heq
  rw [zero_mul, mul_assoc, mul_comm (1 + monomial k), alternating_geom_mul,
    mul_two] at hz
  apply sub_eq_zero.mp
  ext j
  have hj := congrArg (fun a : AddMonoidAlgebra ℤ (ZMod (m + m + 1)) => a.coeff j) hz
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hj
  change _ = (0 : ℤ) at hj
  change _ = (0 : ℤ)
  omega

private def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

private theorem character_nat (m : ℕ) (j : Fin m) (k : ℕ) :
    (ZMod.stdAddChar (N := m + m + 1)) (positive m j * (k : ZMod (m + m + 1))) =
      phase (2 * angle m j * k) := by
  have h := ZMod.stdAddChar_coe (N := m + m + 1) ((j.val + 1 : ℤ) * (k : ℤ))
  push_cast at h
  unfold phase angle
  convert h using 2 <;> push_cast <;> ring

private theorem character_neg (m : ℕ) (j : Fin m) :
    (ZMod.stdAddChar (N := m + m + 1)) (-positive m j) = phase (-(2 * angle m j)) := by
  have h := ZMod.stdAddChar_coe (N := m + m + 1) (-(j.val + 1 : ℤ))
  push_cast at h
  unfold phase angle
  convert h using 2 <;> push_cast <;> ring

private theorem phase_add_phase_neg (x : ℝ) :
    phase x + phase (-x) = 2 * (Real.cos x : ℂ) := by
  unfold phase
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- At a positive-half character, the sine column times the first sine entry
is the corresponding sine matrix entry. -/
theorem evaluate_sineColumn_mul (m : ℕ) (j : Fin m) (k : ℕ) :
    evaluate (positive m j) (sineColumn k) * (Real.sin (2 * angle m j) : ℂ) =
      (Real.sin (2 * angle m j * k) : ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [sineColumn]
  | one => simp [sineColumn]
  | more k h₀ h₁ =>
    let x := 2 * angle m j
    have hplus : ZMod.stdAddChar (positive m j) = phase x := by
      simpa [x] using character_nat m j 1
    have hminus : ZMod.stdAddChar (-positive m j) = phase (-x) := character_neg m j
    simp only [sineColumn, map_add, map_sub, map_mul, evaluate_basis, mul_one, mul_neg,
      hplus, hminus, phase_add_phase_neg, sub_mul, mul_assoc, h₀, h₁]
    have hs := Real.sin_add_sin (x := x * (k + 2)) (y := x * k)
    rw [show (x * (k + 2) + x * k) / 2 = x * (k + 1) by ring,
      show (x * (k + 2) - x * k) / 2 = x by ring] at hs
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hsc : (Real.sin (x * (k + 2)) : ℂ) + (Real.sin (x * k) : ℂ) =
        2 * (Real.sin (x * (k + 1)) : ℂ) * (Real.cos x : ℂ) := by
      exact_mod_cast hs
    simp only [← mul_assoc]
    change 2 * (Real.cos x : ℂ) * (Real.sin (x * (k + 1)) : ℂ) -
      (Real.sin (x * k) : ℂ) = (Real.sin (x * (k + 2)) : ℂ)
    linear_combination -hsc

private theorem phase_double_sub (x : ℝ) :
    phase (2 * x) - 1 = phase x * (2 * (Real.sin x : ℂ) * Complex.I) := by
  have hp := phase_add x (-x)
  rw [add_neg_cancel] at hp
  have h0 : phase 0 = 1 := by simp [phase]
  rw [h0] at hp
  rw [two_mul x, phase_add, hp, ← mul_sub]
  congr 1
  unfold phase
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private theorem phase_double_add (x : ℝ) :
    1 + phase (2 * x) = phase x * (2 * (Real.cos x : ℂ)) := by
  have hp := phase_add x (-x)
  rw [add_neg_cancel] at hp
  have h0 : phase 0 = 1 := by simp [phase]
  rw [h0] at hp
  rw [two_mul x, phase_add, hp, ← mul_add, add_comm (phase (-x)), phase_add_phase_neg]

/-- At a positive-half character, the tangent column times the first tangent
entry is the corresponding tangent matrix entry. -/
theorem evaluate_tangentColumn_mul (m : ℕ) (j : Fin m) (k : ℕ) :
    evaluate (positive m j) (tangentColumn m k) * (Real.tan (angle m j) : ℂ) =
      (Real.tan (angle m j * k) : ℂ) := by
  let x := angle m j
  let y := x * k
  let v := evaluate (positive m j) (tangentColumn m k)
  let G := geom (monomial (n := m + m + 1) 1) k
  have hm (r : ℕ) : evaluate (positive m j) (monomial r) = phase (2 * x * r) := by
    simpa [monomial, x] using character_nat m j r
  have h₁ : evaluate (positive m j) (monomial 1) = phase (2 * x) := by simpa using hm 1
  have hk : evaluate (positive m j) (monomial k) = phase (2 * y) := by
    rw [hm, show 2 * x * k = 2 * y by unfold y; ring]
  have h := congrArg (evaluate (positive m j)) (tangentColumn_mul m k)
  have hg := congrArg (evaluate (positive m j)) (geom_monomial_mul (n := m + m + 1) k)
  change evaluate (positive m j) (G * (monomial 1 - 1)) = _ at hg
  change evaluate (positive m j) (tangentColumn m k * (1 + monomial k)) =
    evaluate (positive m j) ((1 + monomial 1) * G) at h
  simp only [map_mul, map_sub, map_add, map_one, hk, h₁] at h hg
  change v * (1 + phase (2 * y)) = (1 + phase (2 * x)) * evaluate (positive m j) G at h
  have he : v * (1 + phase (2 * y)) * (phase (2 * x) - 1) =
      (1 + phase (2 * x)) * (phase (2 * y) - 1) := by rw [h, mul_assoc, hg]
  have hcy : (Real.cos y : ℂ) ≠ 0 := by
    have htwo := congrArg (evaluate (positive m j)) (alternating_geom_mul m k)
    simp only [map_mul, map_add, map_one, map_ofNat, hk, phase_double_add] at htwo
    intro hz
    rw [hz, mul_zero, mul_zero, mul_zero] at htwo
    norm_num at htwo
  have hx : -(Real.pi / 2) < x := by linarith [angle_pos m j, Real.pi_pos]
  have hcx : (Real.cos x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.cos_pos_of_mem_Ioo ⟨hx, angle_lt_half_pi m j⟩).ne'
  have hphase (u : ℝ) : phase u ≠ 0 := Complex.exp_ne_zero _
  rw [phase_double_add, phase_double_add, phase_double_sub, phase_double_sub] at he
  have he' : v * (Real.sin x : ℂ) * (Real.cos y : ℂ) =
      (Real.sin y : ℂ) * (Real.cos x : ℂ) := by
    apply mul_left_cancel₀ (show phase x * phase y * 4 * Complex.I ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hphase _) (hphase _)) (by norm_num))
        Complex.I_ne_zero)
    linear_combination he
  change v * (Real.tan x : ℂ) = (Real.tan y : ℂ)
  simp only [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  field_simp
  linear_combination he'

end Omega.OddCyclic
