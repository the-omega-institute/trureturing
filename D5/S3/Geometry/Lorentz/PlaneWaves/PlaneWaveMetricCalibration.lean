/- GID: D5/S3/Geometry/Lorentz/PlaneWaves/PlaneWaveMetricCalibration
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/PlaneWaves/PlaneWaveMetricCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Invariant forms under independent marked null rotations and exact two-clock calibration. -/

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Marked null-frame invariant forms and two-clock readout. -/

open Matrix
open scoped Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration

abbrev Form := Matrix (Fin 4) (Fin 4) ℝ

/-- The marked null frame is ordered as the parallel null, two screen axes, and the other null. -/
def nullRotation (a b : ℝ) : Form :=
  !![1, a, b, (a ^ 2 + b ^ 2) / 2;
     0, 1, 0, a;
     0, 0, 1, b;
     0, 0, 0, 1]

private def generator (a b : ℝ) : Form :=
  !![0, a, b, 0; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0]

/-- The metric coefficients left free by two transverse rotations. -/
def compatibleForm (g u : ℝ) : Form :=
  !![0, 0, 0, -g; 0, g, 0, 0; 0, 0, g, 0; -g, 0, 0, u]

private lemma rotation_inverse (a b : ℝ) :
    nullRotation a b * nullRotation (-a) (-b) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nullRotation, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  ring

private lemma generator_diff (a b : ℝ) :
    nullRotation a b - nullRotation (-a) (-b) = (2 : ℝ) • generator a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nullRotation, generator, Matrix.sub_apply, Matrix.smul_apply, two_mul]

private lemma gen_law (S : Form) (a b : ℝ)
    (h : (nullRotation a b)ᵀ * S * nullRotation a b = S) :
    (generator a b)ᵀ * S + S * generator a b = 0 := by
  let T := nullRotation a b
  let U := nullRotation (-a) (-b)
  have hTU : T * U = 1 := rotation_inverse a b
  have hT : Tᵀ * S = S * U := by
    have he : (Tᵀ * S * T) * U = S * U := congrArg (fun M : Form => M * U) h
    simpa only [mul_assoc, hTU, mul_one] using he
  have hU : Uᵀ * S = S * T := by
    calc
      Uᵀ * S = Uᵀ * (Tᵀ * S * T) := congrArg (fun M : Form => Uᵀ * M) h.symm
      _ = S * T := by rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, hTU,
        Matrix.transpose_one, one_mul]
  have he : (T - U)ᵀ * S + S * (T - U) = 0 := by
    rw [Matrix.transpose_sub, sub_mul, mul_sub, hT, hU]
    abel
  change (nullRotation a b - nullRotation (-a) (-b))ᵀ * S +
    S * (nullRotation a b - nullRotation (-a) (-b)) = 0 at he
  rw [generator_diff, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

private lemma gen_linear (a b : ℝ) :
    generator a b = a • generator 1 0 + b • generator 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [generator, Matrix.smul_apply, Matrix.add_apply]

private lemma gen_row (S : Form) (a b : ℝ) (i j : Fin 4) :
    ((generator a b)ᵀ * S + S * generator a b) i j =
      a * (((generator 1 0)ᵀ * S + S * generator 1 0) i j) +
      b * (((generator 0 1)ᵀ * S + S * generator 0 1) i j) := by
  rw [gen_linear a b, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    add_mul, mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma lin_sep {a b c d x y : ℝ} (hdet : a * d - b * c ≠ 0)
    (h1 : a * x + b * y = 0) (h2 : c * x + d * y = 0) : x = 0 ∧ y = 0 := by
  have hx : (a * d - b * c) * x = 0 := by linear_combination d * h1 - b * h2
  have hy : (a * d - b * c) * y = 0 := by linear_combination a * h2 - c * h1
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

private lemma recover_entries (S : Form) (hS : Sᵀ = S)
    (g1 : (generator 1 0)ᵀ * S + S * generator 1 0 = 0)
    (g2 : (generator 0 1)ᵀ * S + S * generator 0 1 = 0) :
    S = compatibleForm (-(S 0 3)) (S 3 3) := by
  have hs : ∀ i j, S j i = S i j := fun i j => congrArg (fun A : Form => A i j) hS
  have h00 := congrArg (fun A : Form => A 0 1) g1
  have h01 := congrArg (fun A : Form => A 0 3) g1
  have h02 := congrArg (fun A : Form => A 0 3) g2
  have h11 := congrArg (fun A : Form => A 1 3) g1
  have h12 := congrArg (fun A : Form => A 1 3) g2
  have h22 := congrArg (fun A : Form => A 2 3) g2
  have h13 := congrArg (fun A : Form => A 3 3) g1
  have h23 := congrArg (fun A : Form => A 3 3) g2
  norm_num [generator, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four] at h00 h01 h02 h11 h12 h22 h13 h23
  rw [hs 1 3] at h13
  rw [hs 2 3] at h23
  have h10 := (hs 0 1).trans h01
  have h20 := (hs 0 2).trans h02
  have h21 := (hs 1 2).trans h12
  have h30 := hs 0 3
  have h13' : S 1 3 = 0 := by linarith
  have h23' : S 2 3 = 0 := by linarith
  have h31 := (hs 1 3).trans h13'
  have h32 := (hs 2 3).trans h23'
  have h11' : S 1 1 = -(S 0 3) := by linarith
  have h22' : S 2 2 = -(S 0 3) := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [compatibleForm, h00, h01, h02, h10, h20, h12, h21,
      h30, h13', h23', h31, h32, h11', h22']

/-- The component accessible along the complementary null direction. -/
def nullMetricOffset (S : Form) : ℝ := S 3 3

theorem invariant_iff (S : Form) (a b c d : ℝ) (hS : Sᵀ = S)
    (hdet : a * d - b * c ≠ 0) :
    ((nullRotation a b)ᵀ * S * nullRotation a b = S ∧
      (nullRotation c d)ᵀ * S * nullRotation c d = S) ↔
    S = compatibleForm (-(S 0 3)) (nullMetricOffset S) := by
  constructor
  · rintro ⟨h1, h2⟩
    have g1 := gen_law S a b h1
    have g2 := gen_law S c d h2
    have h (i j : Fin 4) :=
      lin_sep (x := ((generator 1 0)ᵀ * S + S * generator 1 0) i j)
        (y := ((generator 0 1)ᵀ * S + S * generator 0 1) i j) hdet
        (by rw [← gen_row S a b i j, g1, Matrix.zero_apply])
        (by rw [← gen_row S c d i j, g2, Matrix.zero_apply])
    unfold nullMetricOffset
    apply recover_entries S hS
    · ext i j
      exact (h i j).1
    · ext i j
      exact (h i j).2
  · intro h
    have preserves (g u p q : ℝ) :
        (nullRotation p q)ᵀ * compatibleForm g u * nullRotation p q =
          compatibleForm g u := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [nullRotation, compatibleForm, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_four] <;> ring
    exact ⟨by nth_rw 1 2 [h]; apply preserves, by nth_rw 1 2 [h]; apply preserves⟩

/-- Squared time relative to the reference null metric. -/
def referenceSensitivity (x : Fin 4 → ℝ) : ℝ :=
  2 * x 0 * x 3 - x 1 ^ 2 - x 2 ^ 2

/-- The squared reading on the additional null-covector form. -/
def nullSensitivity (x : Fin 4 → ℝ) : ℝ := x 3 ^ 2

/-- The negative quadratic-form reading on a marked tangent. -/
def timeSq (S : Form) (x : Fin 4 → ℝ) : ℝ := -(x ⬝ᵥ (S *ᵥ x))

private theorem timeSq_compatible (g u : ℝ) (x : Fin 4 → ℝ) :
    timeSq (compatibleForm g u) x =
      g * referenceSensitivity x - u * nullSensitivity x := by
  unfold timeSq referenceSensitivity nullSensitivity
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, compatibleForm]
  norm_num
  ring

/-- The determinant formed by the reference and null sensitivity columns. -/
def clockDet (x y : Fin 4 → ℝ) : ℝ :=
  referenceSensitivity x * nullSensitivity y - nullSensitivity x * referenceSensitivity y

/-- Two marked clock readings identify exactly the two parameters when their sensitivities
are linearly independent. The first tangent is timelike for the reference metric. -/
theorem clock_pair_iff (x y : Fin 4 → ℝ) (hx : 0 < referenceSensitivity x) :
    Function.Injective (fun p : ℝ × ℝ =>
      (timeSq (compatibleForm p.1 p.2) x, timeSq (compatibleForm p.1 p.2) y)) ↔
    clockDet x y ≠ 0 := by
  unfold clockDet
  let a := referenceSensitivity x
  let b := nullSensitivity x
  let c := referenceSensitivity y
  let d := nullSensitivity y
  constructor
  · intro h hdet
    have hpair :
        (timeSq (compatibleForm b a) x, timeSq (compatibleForm b a) y) =
          (timeSq (compatibleForm 0 0) x, timeSq (compatibleForm 0 0) y) := by
      rw [Prod.mk.injEq]
      simp only [timeSq_compatible]
      constructor
      · change b * a - a * b = 0 * a - 0 * b
        ring
      · change b * c - a * d = 0 * c - 0 * d
        change a * d - b * c = 0 at hdet
        linarith
    have hz : (b, a) = ((0, 0) : ℝ × ℝ) := h hpair
    have ha : a = 0 := congrArg Prod.snd hz
    exact hx.ne' ha
  · intro h
    rintro ⟨g, u⟩ ⟨g', u'⟩ hp
    have hdet' : a * (-d) - (-b) * c ≠ 0 := by
      intro hzero
      apply h
      change a * d - b * c = 0
      linarith
    have eqs := Prod.mk.inj hp
    simp only [timeSq_compatible] at eqs
    change (g * a - u * b = g' * a - u' * b) ∧ (g * c - u * d = g' * c - u' * d) at eqs
    have hx' : a * (g - g') + (-b) * (u - u') = 0 := by linarith [eqs.1]
    have hy' : c * (g - g') + (-d) * (u - u') = 0 := by linarith [eqs.2]
    obtain ⟨hg, hu⟩ := lin_sep hdet' hx' hy'
    exact Prod.ext (sub_eq_zero.mp hg) (sub_eq_zero.mp hu)

end D5.S3.Geometry.Lorentz.PlaneWaves.PlaneWaveMetricCalibration
