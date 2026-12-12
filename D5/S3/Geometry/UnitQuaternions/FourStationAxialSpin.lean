/- GID: D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/FourStationAxialSpin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Quaternion, mathlib/module/Mathlib.LinearAlgebra.CrossProduct, mathlib/module/Mathlib.Analysis.Real.Sqrt]
   utility: none
   digest: Gives the signed endpoint-axis projection and exact squared normalization for the four-station Hamilton return. -/
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The endpoint-axis readout of the signed four-station return. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix Quaternion
open Matrix

namespace D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin

noncomputable section

private abbrev Q := ℍ[ℝ]

private def imaginary (q : Q) : Fin 3 → ℝ := ![q.imI, q.imJ, q.imK]

/-- Signed overlap of two quaternion coordinates. -/
def overlap (a b : Q) : ℝ := (b * star a).re

/-- Left Hamilton factor of the return through the four stations. -/
def rawReturn (a b c : Q) : Q :=
  (1 + star c) * ((1 + c * star b) * ((1 + b * star a) * (1 + a)))

/-- The oriented four-volume in the tangent frame at the initial unit. -/
def orientedVolume (a b c : Q) : ℝ :=
  imaginary c ⬝ᵥ (imaginary a ⨯₃ imaginary b)

/-- Imaginary projection on the unnormalized endpoint direction. -/
def axialDot (q c : Q) : ℝ := imaginary q ⬝ᵥ imaginary c

private def rawFan (a b : Q) : Q :=
  (1 + star b) * ((1 + b * star a) * (1 + a))

private def fanNumerator (a b : Q) : Q :=
  let area := imaginary a ⨯₃ imaginary b
  ⟨1 + a.re + b.re + overlap a b, area 0, area 1, area 2⟩

private theorem star_mul_unit (a : Q) (ha : Quaternion.normSq a = 1) :
    star a * a = 1 := by
  simpa [ha] using Quaternion.star_mul_self a

private theorem mul_star_unit (a : Q) (ha : Quaternion.normSq a = 1) :
    a * star a = 1 := by
  simpa [ha] using Quaternion.self_mul_star a

private theorem rawFan_eq (a b : Q) (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) :
    rawFan a b = (2 : ℝ) • fanNumerator a b := by
  have hb' : (1 + star b) * b = 1 + b := by
    rw [add_mul, one_mul, star_mul_unit b hb, add_comm]
  have ha' : star a * (1 + a) = 1 + star a := by
    rw [mul_add, mul_one, star_mul_unit a ha, add_comm]
  unfold rawFan
  calc
    _ = (1 + star b) * (1 + a) + ((1 + star b) * b) * (star a * (1 + a)) := by
      noncomm_ring
    _ = _ := by
      rw [hb', ha']
      apply Quaternion.ext <;>
        simp [fanNumerator, overlap, imaginary, cross_apply] <;> ring

private theorem splice (a b c : Q) (hb : Quaternion.normSq b = 1) :
    rawFan b c * rawFan a b = (2 * (1 + b.re)) • rawReturn a b c := by
  have hmiddle : (1 + b) * (1 + star b) = (2 * (1 + b.re)) • (1 : Q) := by
    calc
      _ = 1 + b + star b + b * star b := by noncomm_ring
      _ = _ := by
        rw [mul_star_unit b hb]
        apply Quaternion.ext <;> simp <;> ring
  unfold rawFan rawReturn
  calc
    _ = (1 + star c) * ((1 + c * star b) *
        (((1 + b) * (1 + star b)) * ((1 + b * star a) * (1 + a)))) := by
      simp only [mul_assoc]
    _ = _ := by
      rw [hmiddle]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul]

private theorem axialDot_smul (s : ℝ) (q c : Q) :
    axialDot (s • q) c = s * axialDot q c := by
  simp [axialDot, imaginary, vec3_dotProduct] <;> ring

private theorem axial_fan_product (a b c : Q) :
    axialDot (fanNumerator b c * fanNumerator a b) c =
      (1 + b.re) * (1 + c.re) * orientedVolume a b c := by
  simp [axialDot, fanNumerator, overlap, orientedVolume, imaginary,
    vec3_dotProduct, cross_apply] <;> ring

/-- Signed axial projection before the positive normalization of the edges. -/
theorem raw_axialDot (a b c : Q) (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) (hc : Quaternion.normSq c = 1) :
    axialDot (rawReturn a b c) c = 2 * (1 + c.re) * orientedVolume a b c := by
  by_cases h : 2 * (1 + b.re) = 0
  · have hRe : b.re = -1 := by linarith
    have hSum : b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2 = 0 := by
      rw [Quaternion.normSq_def', hRe] at hb
      linarith
    have hI : b.imI = 0 := sq_eq_zero_iff.mp <|
      le_antisymm (by linarith [sq_nonneg b.imJ, sq_nonneg b.imK]) (sq_nonneg b.imI)
    have hJ : b.imJ = 0 := sq_eq_zero_iff.mp <|
      le_antisymm (by linarith [sq_nonneg b.imI, sq_nonneg b.imK]) (sq_nonneg b.imJ)
    have hK : b.imK = 0 := sq_eq_zero_iff.mp <|
      le_antisymm (by linarith [sq_nonneg b.imI, sq_nonneg b.imJ]) (sq_nonneg b.imK)
    have hB : b = -1 := by
      apply Quaternion.ext <;> simp [hRe, hI, hJ, hK]
    have hC : (1 + star c) * (1 - c) = star c - c := by
      calc
        _ = 1 + star c - c - star c * c := by noncomm_ring
        _ = _ := by rw [star_mul_unit c hc]; noncomm_ring
    have hA : (1 - star a) * (1 + a) = a - star a := by
      calc
        _ = 1 + a - star a - star a * a := by noncomm_ring
        _ = _ := by rw [star_mul_unit a ha]; noncomm_ring
    have hR : rawReturn a (-1) c = (star c - c) * (a - star a) := by
      calc
        _ = ((1 + star c) * (1 - c)) * ((1 - star a) * (1 + a)) := by
          simp only [rawReturn, star_neg, star_one]
          noncomm_ring
        _ = _ := by rw [hC, hA]
    rw [hB, hR]
    simp [axialDot, orientedVolume, imaginary, vec3_dotProduct, cross_apply] <;> ring
  · apply mul_left_cancel₀ h
    calc
      _ = axialDot (rawFan b c * rawFan a b) c := by
        rw [splice a b c hb, axialDot_smul]
      _ = _ := by
        rw [rawFan_eq b c hb hc, rawFan_eq a b ha hb]
        simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          axialDot_smul, axial_fan_product]
        ring

private theorem normSq_one_add (q : Q) :
    Quaternion.normSq (1 + q) = 1 + 2 * q.re + Quaternion.normSq q := by
  simp [Quaternion.normSq_def'] <;> ring

/-- Squared normalization of the product of the four signed short edge factors. -/
theorem rawReturn_normSq (a b c : Q) (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) (hc : Quaternion.normSq c = 1) :
    Quaternion.normSq (rawReturn a b c) =
      16 * (1 + c.re) * (1 + a.re) * (1 + overlap a b) * (1 + overlap b c) := by
  simp only [rawReturn, map_mul, normSq_one_add, Quaternion.normSq_star, Quaternion.re_star,
    ha, hb, hc, overlap]
  ring

/-- The endpoint-axis component of the positively normalized signed return. -/
def axialComponent (a b c : Q) : ℝ :=
  axialDot ((Real.sqrt (Quaternion.normSq (rawReturn a b c)))⁻¹ • rawReturn a b c) c /
    Real.sqrt (1 - c.re ^ 2)

/-- The normalized squared axial readout gives the oriented four-volume squared
after multiplying by the exact four-station overlap factor. -/
theorem axialComponent_sq_mul (a b c : Q) (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) (hc : Quaternion.normSq c = 1)
    (ha₀ : 0 < 1 + a.re) (hc₀ : 0 < 1 + c.re) (hc₁ : c.re < 1)
    (hab : 0 < 1 + overlap a b) (hbc : 0 < 1 + overlap b c) :
    axialComponent a b c ^ 2 *
        (4 * (1 - c.re) * (1 + a.re) * (1 + overlap a b) * (1 + overlap b c)) =
      orientedVolume a b c ^ 2 := by
  have hAxis : 0 < 1 - c.re ^ 2 := by
    calc
      0 < (1 - c.re) * (1 + c.re) := mul_pos (sub_pos.mpr hc₁) hc₀
      _ = 1 - c.re ^ 2 := by ring
  have hNorm : 0 < Quaternion.normSq (rawReturn a b c) := by
    rw [rawReturn_normSq a b c ha hb hc]
    positivity
  unfold axialComponent
  rw [div_pow, axialDot_smul, mul_pow, inv_pow, Real.sq_sqrt hNorm.le,
    Real.sq_sqrt hAxis.le, raw_axialDot a b c ha hb hc,
    rawReturn_normSq a b c ha hb hc]
  field_simp [ha₀.ne', hc₀.ne', hab.ne', hbc.ne', hAxis.ne'] <;> ring

end

end D5.S3.Geometry.UnitQuaternions.FourStationAxialSpin
