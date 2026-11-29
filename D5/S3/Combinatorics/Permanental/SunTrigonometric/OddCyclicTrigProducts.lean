/- GID: D5/S3/Combinatorics/Permanental/SunTrigonometric/OddCyclicTrigProducts
   generality: G
   mirror-B: none(waiver:covered-by-sun-trigonometric-permanents-blueprint)
   mirror-E: none(waiver:direct-lean-proof-component)
   anchors: []
   utility: none
   digest: Primitive-root products give the two positive first-column normalizations. -/

module

import OmegaBuild.Commands

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Positive half-products of sine and tangent at odd order, obtained from the
primitive-root product and the sine double-angle formula.
-/

compile_only_with_mathlib

@[expose] public section

namespace Omega.OddCyclic

open Finset

/-- The half-angle at the positive index `i.val + 1`. -/
noncomputable def angle (m : ℕ) (i : Fin m) : ℝ :=
  Real.pi * (i.val + 1 : ℝ) / (m + m + 1 : ℕ)

theorem angle_pos (m : ℕ) (i : Fin m) : 0 < angle m i := by
  unfold angle
  positivity

theorem angle_lt_half_pi (m : ℕ) (i : Fin m) : angle m i < Real.pi / 2 := by
  unfold angle
  have h : (2 * (i.val + 1) : ℝ) < ((m + m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * (i.val + 1) < m + m + 1 by omega)
  apply (div_lt_iff₀ (by positivity)).2
  calc
    _ = (Real.pi / 2) * (2 * (i.val + 1)) := by ring
    _ < _ := mul_lt_mul_of_pos_left h (by positivity)

private theorem norm_primitive_factor (a n k : ℕ) :
    ‖1 - Complex.exp (2 * Real.pi * Complex.I * a / n) ^ k‖ =
      |2 * Real.sin (Real.pi * a * k / n)| := by
  rw [← Complex.exp_nat_mul, norm_sub_rev]
  have he :
      (k : ℂ) * (2 * Real.pi * Complex.I * a / n) =
        Complex.I * ((2 * Real.pi * a * k / n : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rw [show (2 * Real.pi * a * k / n : ℝ) / 2 = Real.pi * a * k / n by ring]

/-- The positive half-product of twice the sine is the positive square root
of the odd order, for both the first and second primitive frequencies. -/
theorem prod_two_mul_sin (m a : ℕ) (ha : 0 < a) (ha' : a ≤ 2)
    (hc : a.Coprime (m + m + 1)) :
    ∏ i : Fin m, (2 * Real.sin ((a : ℝ) * angle m i)) = Real.sqrt (m + m + 1 : ℕ) := by
  let n := m + m + 1
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * a / n)
  let u (k : ℕ) : ℝ := ‖1 - z ^ k‖
  have hroot : IsPrimitiveRoot z n := by
    convert Complex.isPrimitiveRoot_exp_of_coprime a n (by dsimp [n]; omega) hc using 1
    unfold z
    congr 1
    ring
  have hfull : (∏ i : Fin (m + m), u (i.val + 1)) = (n : ℝ) := by
    have h := hroot.prod_one_sub_pow_eq_order
    have hn := congrArg (fun w : ℂ => ‖w‖) h
    have hn_cast : (↑(m + m) + 1 : ℂ) = (n : ℂ) := by simp [n]
    rw [hn_cast] at hn
    rw [Fin.prod_univ_eq_prod_range (fun i => u (i + 1))]
    simpa only [u, norm_prod, Complex.norm_natCast] using hn
  have hpair (i : Fin m) :
      u (m + i.val + 1) = u (i.rev.val + 1) := by
    let j := m + i.val + 1
    let k := i.rev.val + 1
    have hjk : j + k = n := by
      dsimp [j, k, n]
      have := i.isLt
      omega
    have hmul : z ^ j * z ^ k = 1 := by rw [← pow_add, hjk, hroot.pow_eq_one]
    have hz : ‖z‖ = 1 := by
      unfold z
      rw [show (2 * (Real.pi : ℂ) * Complex.I * a / n) =
        Complex.I * ((2 * Real.pi * (a : ℝ) / n : ℝ) : ℂ) by push_cast; ring]
      exact Complex.norm_exp_I_mul_ofReal _
    change ‖1 - z ^ j‖ = ‖1 - z ^ k‖
    calc
      _ = ‖(1 - z ^ j) * z ^ k‖ := by rw [norm_mul, norm_pow, hz, one_pow, mul_one]
      _ = _ := by rw [sub_mul, one_mul, hmul, norm_sub_rev]
  rw [Fin.prod_univ_add] at hfull
  have hrev : (∏ i : Fin m, u (m + i.val + 1)) = ∏ i : Fin m, u (i.val + 1) :=
    Fintype.prod_equiv Fin.revPerm _ _ hpair
  change (∏ i : Fin m, u (i.val + 1)) * (∏ i : Fin m, u (m + i.val + 1)) = _ at hfull
  rw [hrev, ← sq] at hfull
  have hu (i : Fin m) : u (i.val + 1) = 2 * Real.sin ((a : ℝ) * angle m i) := by
    unfold u z
    rw [norm_primitive_factor]
    have he : Real.pi * (a : ℝ) * ((i.val + 1 : ℕ) : ℝ) / n =
        (a : ℝ) * angle m i := by unfold angle n; push_cast; ring
    rw [he, abs_of_nonneg]
    have hap : 0 < (a : ℝ) := by exact_mod_cast ha
    have ham : (a : ℝ) ≤ 2 := by exact_mod_cast ha'
    have hi := angle_pos m i
    have hb := angle_lt_half_pi m i
    have hb' : (a : ℝ) * angle m i < Real.pi := by
      calc
        _ ≤ 2 * angle m i := mul_le_mul_of_nonneg_right ham hi.le
        _ < _ := by linarith
    exact mul_nonneg (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hap hi) hb').le
  calc
    (∏ i : Fin m, 2 * Real.sin ((a : ℝ) * angle m i)) = ∏ i : Fin m, u (i.val + 1) :=
      Finset.prod_congr rfl fun i _ => (hu i).symm
    _ = Real.sqrt (n : ℝ) := by
      rw [← hfull, Real.sqrt_sq (Finset.prod_nonneg fun _ _ => norm_nonneg _)]

/-- The product of the sine entries in the first column. -/
theorem prod_sine (m : ℕ) :
    (∏ i : Fin m, Real.sin (2 * angle m i)) =
      Real.sqrt (m + m + 1 : ℕ) / (2 : ℝ) ^ m := by
  have ho : Odd (m + m + 1) := ⟨m, by omega⟩
  have h := prod_two_mul_sin m 2 (by decide) (by decide) ho.coprime_two_left
  simpa [Finset.prod_mul_distrib, mul_comm] using
    (eq_div_iff (by positivity : (2 : ℝ) ^ m ≠ 0)).2
      (by simpa [Finset.prod_mul_distrib, mul_comm] using h)

/-- The product of the tangent entries in the first column. -/
theorem prod_tangent (m : ℕ) :
    (∏ i : Fin m, Real.tan (angle m i)) = Real.sqrt (m + m + 1 : ℕ) := by
  let u := ∏ i : Fin m, (2 * Real.sin (angle m i))
  let v := ∏ i : Fin m, (2 * Real.cos (angle m i))
  have hu : u = Real.sqrt (m + m + 1 : ℕ) := by
    simpa [u] using prod_two_mul_sin m 1 (by decide) (by decide) (Nat.coprime_one_left _)
  have h : u * v = Real.sqrt (m + m + 1 : ℕ) := by
    unfold u v
    rw [← Finset.prod_mul_distrib]
    have ho : Odd (m + m + 1) := ⟨m, by omega⟩
    convert prod_two_mul_sin m 2 (by decide) (by decide) ho.coprime_two_left using 1
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_ofNat, Real.sin_two_mul]
    ring
  have hv : v = 1 := by
    apply mul_left_cancel₀ (show u ≠ 0 by rw [hu]; positivity)
    simpa only [mul_one, hu] using h
  calc
    _ = ∏ i : Fin m, (2 * Real.sin (angle m i)) / (2 * Real.cos (angle m i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ = u / v := Finset.prod_div_distrib _ _
    _ = _ := by rw [hv, div_one, hu]

end Omega.OddCyclic
