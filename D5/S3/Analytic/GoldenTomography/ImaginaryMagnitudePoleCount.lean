/- GID: D5/S3/Analytic/GoldenTomography/ImaginaryMagnitudePoleCount
   generality: I
   mirror-B: D5/B/S3/Analytic/GoldenTomography/ImaginaryMagnitudePoleCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analytic/GoldenTomography/ImaginaryMagnitudePoleCount.claim; result=D5.S3.Analytic.GoldenTomography.ImaginaryMagnitudePoleCount.imaginary_magnitude_pole_count_obstruction; claim=D5.S3.Analytic.GoldenTomography.ImaginaryMagnitudePoleCount.claim
   digest: Imaginary-axis scalar magnitudes and a fixed positive residue mass can conceal a second active pole. -/

import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.GoldenTomography.ImaginaryMagnitudePoleCount

noncomputable section

/-- A scalar Schur response with one real pole and zero visible term. -/
def onePole (a r : ℝ) (z : ℂ) : ℂ :=
  (r : ℂ) / (z - (a : ℂ))

/-- The sum of two single-pole responses. -/
def twoPole (p q u v : ℝ) (z : ℂ) : ℂ :=
  onePole p u z + onePole q v z

/-- The proposed inference from the common residue mass and the entire
imaginary-axis squared-magnitude sweep. The second response would have at
most one active pole, either by coalescence or by a zero second residue.
The pole and mass bounds allow strict-contraction realizations. -/
def claim : Prop :=
  ∀ a p q r u v : ℝ,
    a ≠ 0 → p ≠ 0 → q ≠ 0 →
    |a| ≤ 1 / 2 → |p| ≤ 1 / 2 → |q| ≤ 1 / 2 →
    0 < r → 0 < u → 0 ≤ v → r = 1 / 16 → u + v = r →
    (∀ ω : ℝ, Complex.normSq (onePole a r ⟨0, ω⟩) =
      Complex.normSq (twoPole p q u v ⟨0, ω⟩)) →
    p = q ∨ v = 0

private theorem sub_real_ne_zero {z : ℂ} (hz : z.re = 0) {a : ℝ} (ha : a ≠ 0) :
    z - (a : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [Complex.sub_re, hz, ha] at hre

private theorem reflected_normSq (z : ℂ) (hz : z.re = 0) (a : ℝ) :
    Complex.normSq (z - (a : ℂ)) = Complex.normSq (z + (a : ℂ)) := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, hz]

private theorem magnitude_match (z : ℂ) (hz : z.re = 0) :
    Complex.normSq (onePole (1 / 2) (1 / 16) z) =
      Complex.normSq (twoPole (1 / 2) (-1 / 4) (1 / 48) (1 / 24) z) := by
  have hp : z - (1 / 2 : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      sub_real_ne_zero hz (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  have hq : z + (1 / 4 : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat, neg_div, sub_neg_eq_add] using
      sub_real_ne_zero hz (show (-1 / 4 : ℝ) ≠ 0 by norm_num)
  have factor : twoPole (1 / 2) (-1 / 4) (1 / 48) (1 / 24) z =
      onePole (1 / 2) (1 / 16) z * ((z - 1 / 4) / (z + 1 / 4)) := by
    simp only [twoPole, onePole, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg, neg_div, sub_neg_eq_add]
    field_simp [hp, hq] <;> ring
  have hreflect : Complex.normSq (z - 1 / 4) = Complex.normSq (z + 1 / 4) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      reflected_normSq z hz (1 / 4)
  have hnorm : Complex.normSq (z + 1 / 4) ≠ 0 :=
    fun h => hq (Complex.normSq_eq_zero.mp h)
  rw [factor, Complex.normSq_mul, Complex.normSq_div, hreflect, div_self hnorm, mul_one]

/-- A one-pole and a two-pole positive-residue system share the known total
residue and the squared magnitude at every point on the imaginary axis. -/
theorem imaginary_magnitude_pole_count_obstruction : ¬ claim := by
  intro identify
  have observations (ω : ℝ) :
      Complex.normSq (onePole (1 / 2) (1 / 16) ⟨0, ω⟩) =
        Complex.normSq (twoPole (1 / 2) (-1 / 4) (1 / 48) (1 / 24) ⟨0, ω⟩) :=
    magnitude_match ⟨0, ω⟩ rfl
  have collapsed :=
    identify (1 / 2) (1 / 2) (-1 / 4) (1 / 16) (1 / 48) (1 / 24)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num) observations
  norm_num at collapsed

end

end D5.S3.Analytic.GoldenTomography.ImaginaryMagnitudePoleCount
