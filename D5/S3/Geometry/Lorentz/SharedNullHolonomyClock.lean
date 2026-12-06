/- GID: D5/S3/Geometry/Lorentz/SharedNullHolonomyClock
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/SharedNullHolonomyClock
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Opposite null spin shears have a sharp shared-clock return defect. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Matrix

namespace D5.S3.Geometry.Lorentz.SharedNullHolonomyClock

noncomputable section

private abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The two-spinor Hermitian clock with real diagonal entries and complex coupling. -/
def clock (u v : ℝ) (w : ℂ) : SpinMatrix := !![(u : ℂ), w; star w, (v : ℂ)]

/-- The inverse of an upper or lower unipotent spin shear, according to the flag. -/
def inverseShear (upper : Bool) (z : ℂ) : SpinMatrix :=
  if upper then !![1, -z; 0, 1] else !![1, 0; -z, 1]

/-- The real determinant in the adapted null dyad. -/
def clockDet (u v : ℝ) (w : ℂ) : ℝ := u * v - ‖w‖ ^ 2

/-- A characteristic pencil comparing a clock with its transport by the given inverse. -/
def clockPencil (inverse H : SpinMatrix) (t : ℂ) : ℂ :=
  det ((inverseᴴ * H * inverse) - t • H)

/-- The clock pencil for either null shear has an exact quadratic coefficient. -/
theorem null_shear_clock_pencil (upper : Bool) (z w : ℂ) (u v : ℝ) (t : ℂ) :
    clockPencil (inverseShear upper z) (clock u v w) t =
      (clockDet u v w : ℂ) * (t ^ 2 - 2 * t + 1) -
        ((‖z‖ ^ 2 * (if upper then u else v) ^ 2 : ℝ) : ℂ) * t := by
  have norm_identity (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z :=
    (Complex.mul_conj' z).symm
  cases upper <;>
    simp [clockPencil, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      clock, inverseShear, clockDet, norm_identity] <;>
    ring

/-- The larger trace excess, read from the two clock pencils at unit argument. -/
def sharedClockParameter (a b w : ℂ) (u v : ℝ) : ℝ :=
  let h := clock u v w
  let D := clockDet u v w
  max (-(clockPencil (inverseShear true a) h 1).re / D)
    (-(clockPencil (inverseShear false b) h 1).re / D)

private theorem sharedClockParameter_formula (a b w : ℂ) (u v : ℝ) :
    sharedClockParameter a b w u v =
      max ((‖a‖ * u) ^ 2 / clockDet u v w) ((‖b‖ * v) ^ 2 / clockDet u v w) := by
  dsimp only [sharedClockParameter]
  rw [null_shear_clock_pencil, null_shear_clock_pencil]
  have hbase : (1 : ℂ) ^ 2 - 2 + 1 = 0 := by norm_num
  simp only [mul_one, hbase, mul_zero, zero_sub, Complex.neg_re, neg_neg,
    Complex.ofReal_re, Bool.false_eq_true, ite_false, ite_true, mul_pow]

/-- The minimum over shared clocks is sharp and its equality condition fixes the clock ray. -/
theorem shared_clock_minimum (a b : ℂ) (u v : ℝ) (w : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : 0 < u) (hv : 0 < v) (hD : 0 < clockDet u v w) :
    ‖a‖ * ‖b‖ ≤ sharedClockParameter a b w u v ∧
      (sharedClockParameter a b w u v = ‖a‖ * ‖b‖ ↔ w = 0 ∧ ‖a‖ * u = ‖b‖ * v) := by
  let x := ‖a‖ * u
  let y := ‖b‖ * v
  let p := ‖a‖ * ‖b‖
  let D := clockDet u v w
  let m := sharedClockParameter a b w u v
  have hx : 0 < x := mul_pos (norm_pos_iff.mpr ha) hu
  have hy : 0 < y := mul_pos (norm_pos_iff.mpr hb) hv
  have hp : 0 < p := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  have hduv : D ≤ u * v := sub_le_self _ (sq_nonneg _)
  have hxy : x * y = p * (u * v) := by dsimp [x, y, p]; ring
  have hx2 : x ^ 2 ≤ m * D:= by
    apply (div_le_iff₀ hD).mp
    change x ^ 2 / D ≤ sharedClockParameter a b w u v
    rw [sharedClockParameter_formula]
    exact le_max_left _ _
  have hy2 : y ^ 2 ≤ m * D:= by
    apply (div_le_iff₀ hD).mp
    change y ^ 2 / D ≤ sharedClockParameter a b w u v
    rw [sharedClockParameter_formula]
    exact le_max_right _ _
  have huv : x * y ≤ m * D := by
    rcases le_total x y with h | h
    · exact (by simpa only [pow_two] using mul_le_mul_of_nonneg_right h hy.le : x*y ≤ y^2)
        |>.trans hy2
    · exact (by simpa only [pow_two] using mul_le_mul_of_nonneg_left h hx.le : x*y ≤ x^2)
        |>.trans hx2
  change p ≤ m ∧ (m = p ↔ w = 0 ∧ x = y)
  constructor
  · exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hduv hp.le).trans
      (hxy ▸ huv)) hD
  constructor
  · intro heq
    have hdet : D = u * v := le_antisymm hduv (le_of_mul_le_mul_left (by
      simpa only [hxy, heq] using huv) hp)
    have hzero : w = 0 := by
      have hsq : ‖w‖ ^ 2 = 0 := by
        dsimp [D, clockDet] at hdet
        linarith
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
    have hxle : x ^ 2 ≤ x * y := by simpa only [hxy, heq, hdet] using hx2
    have hyle : y ^ 2 ≤ x * y := by simpa only [hxy, heq, hdet] using hy2
    refine ⟨hzero, le_antisymm (le_of_mul_le_mul_left ?_ hx) (le_of_mul_le_mul_right ?_ hy)⟩
    · simpa only [pow_two] using hxle
    · simpa only [pow_two] using hyle
  · rintro ⟨rfl, heq⟩
    have hdet : D = u * v := by simp [D, clockDet]
    have hx2' : x ^ 2 / D = p :=
      (div_eq_iff (ne_of_gt hD)).mpr (by
        change x ^ 2 = p * D
        calc
          x ^ 2 = x * y := by rw [pow_two, heq]
          _ = p * D := by rw [hdet, hxy])
    have hy2' : y ^ 2 / D = p :=
      (div_eq_iff (ne_of_gt hD)).mpr (by
        change y ^ 2 = p * D
        calc
          y ^ 2 = x * y := by rw [pow_two, heq]
          _ = p * D := by rw [hdet, hxy])
    change sharedClockParameter a b 0 u v = p
    rw [sharedClockParameter_formula]
    change max (x ^ 2 / D) (y ^ 2 / D) = p
    rw [hx2', hy2', max_self]


end

end D5.S3.Geometry.Lorentz.SharedNullHolonomyClock
