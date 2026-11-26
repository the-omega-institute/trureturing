/- GID: D5/S3/Quantum/Semigroups/WuCubicGibbsLeadingQuadratic
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuCubicGibbsLeadingQuadratic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact leading quadratic lower bound on the normalized upper Gibbs cone. -/

import D5.S3.Quantum.Semigroups.WuCubicGibbsScaledCoefficients
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Batteries.Tactic.OpenPrivate
import OmegaBuild.Commands

/-! The leading quadratic estimate used by the normalized near-Gibbs upper-cone replay
for Wu v1 (3.54). The cleared principal minors are positive by polynomial identities
in the displacement of the thermal parameter from one. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped Matrix

namespace D5.S3.Quantum.Semigroups.WuCubicGibbsLeadingQuadratic

open WuCubicOccupationTaylor
open WuCubicAngularCertificate (cutEnergy)
open WuCubicGibbsScaledCoefficients (gradientCoefficient g0scaled g2scaled)
open private gamma c cutA from D5.S3.Quantum.Semigroups.WuRepeatedMiddleCubic

/-- The combined leading angular weight (p_0) on the Gibbs spectrum. -/
def gibbsAngularWeight (r : ℝ) : ℝ := 9 * (r - 1) ^ 2 * (r + 1) ^ 2 / (16 * r ^ 5)

theorem gibbs_angular_weight_eq {r : ℝ} (hr : 0 < r) :
    let g := gibbsLevels r
    let A := cutEnergy r (g 0) (g 1) (g 2)
    (A 0 + A 2) / 2 = gibbsAngularWeight r := by
  have hT : 1 + r ^ 3 ≠ 0 := by positivity
  norm_num [gibbsLevels, cutEnergy, cutA, c, gamma, gibbsAngularWeight,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [hr.ne', hT]
  ring

private def thermalFactor (r : ℝ) : ℝ := (1 + r ^ 3) ^ 2 * (r ^ 2 + r + 1) ^ 2

private def commonDenominator (r : ℝ) : ℝ := 12 * r * thermalFactor r

private theorem common_denominator_pos {r : ℝ} (hr : 0 < r) :
    0 < commonDenominator r := by
  unfold commonDenominator thermalFactor
  positivity

private def numeratorMatrix (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let T := (1 + r ^ 3) ^ 2
  let K := (r ^ 2 + r + 1) ^ 2
  let a := (27 * r ^ 2 * (3 * r ^ 3 + 2) - 2 * r * T) * K - 243 * r ^ 4
  let b := (-27 * r * (1 + 2 * r ^ 3) + 3 * r * T) * K - 243 * r ^ 6
  let c := (-27 * r * (1 + 2 * r ^ 3) - 3 * r * T) * K + 243 * r ^ 3
  let d := (27 * (T + r ^ 3) - 2 * r * T) * K - 243 * r ^ 8
  let e := 27 * r ^ 3 * K + 243 * r ^ 5
  let f := (27 * (T + r ^ 3) - 2 * r * T) * K - 243 * r ^ 2
  !![a, b, c; b, d, e; c, e, f]

/-- The occupation matrix after the angular penalty, (I/6), and
(h_0(h_2-h_1)/2) have been subtracted from its quadratic form. -/
def leadingMatrix (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (commonDenominator r)⁻¹ • numeratorMatrix r

theorem leadingMatrix_isSymm (r : ℝ) : (leadingMatrix r).IsSymm := by
  change (leadingMatrix r)ᵀ = leadingMatrix r
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

-- After division by the indicated common factors, the minors have the following
-- expressions in t = r - 1. The high-degree tails are grouped using 1 - t.
private def firstMinorPolynomial (t : ℝ) : ℝ :=
  900 + 4743 * t + 11544 * t ^ 2 + 16341 * t ^ 3 + 14410 * t ^ 4 +
    8028 * t ^ 5 + 2655 * t ^ 6 + t ^ 7 * (293 + (1 - t) * (77 + 26 * t + 2 * t ^ 2))

private def secondMinorPolynomial (t : ℝ) : ℝ :=
  1764 + 9126 * t + 35331 * t ^ 2 + 86925 * t ^ 3 + 128002 * t ^ 4 +
    110041 * t ^ 5 +
    t ^ 6 * (47689 + (1 - t) * (524 + 5103 * t + 1324 * t ^ 2 + 124 * t ^ 3 + 5 * t ^ 4))

private def thirdMinorPolynomial (t : ℝ) : ℝ :=
  19962 + 128556 * t + 523959 * t ^ 2 + 1436481 * t ^ 3 + 2260363 * t ^ 4 +
    1881806 * t ^ 5 + 122 * t ^ 11 + 28 * t ^ 12 +
    t ^ 6 * (371445 + (1 - t) * (274885 + 172019 * t + 34105 * t ^ 2 + 2096 * t ^ 3))

set_option maxHeartbeats 1200000 in
-- Expanding the cleared determinant and its factorization produces degree-33 polynomials.
/-- The three leading principal minors of the upper-cone matrix are strictly positive.
The same polynomial identities include both endpoints of the thermal interval. -/
theorem leadingMatrix_minors_pos {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 6 / 5) :
    let M := leadingMatrix r
    0 < M 0 0 ∧ 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 ∧ 0 < M.det := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have ht : 0 ≤ r - 1 := sub_nonneg.mpr hr
  have hu : 0 ≤ 1 - (r - 1) := by linarith only [hr']
  have hF : 0 < thermalFactor r := by unfold thermalFactor; positivity
  have hD : 0 < (commonDenominator r)⁻¹ := inv_pos.mpr (common_denominator_pos hr0)
  have h₁ : numeratorMatrix r 0 0 = r * firstMinorPolynomial (r - 1) := by
    change (27 * r ^ 2 * (3 * r ^ 3 + 2) - 2 * r * (1 + r ^ 3) ^ 2) *
      (r ^ 2 + r + 1) ^ 2 - 243 * r ^ 4 = _
    unfold firstMinorPolynomial
    ring
  have h₂ : numeratorMatrix r 0 0 * numeratorMatrix r 1 1 - numeratorMatrix r 0 1 ^ 2 =
      r * thermalFactor r * secondMinorPolynomial (r - 1) := by
    simp only [numeratorMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      thermalFactor, secondMinorPolynomial]
    ring
  have h₃ : (numeratorMatrix r).det = r * thermalFactor r ^ 2 * thirdMinorPolynomial (r - 1) := by
    simp only [Matrix.det_fin_three, numeratorMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      thermalFactor, thirdMinorPolynomial]
    ring
  have hP₁ : 0 < firstMinorPolynomial (r - 1) := by unfold firstMinorPolynomial; positivity
  have hP₂ : 0 < secondMinorPolynomial (r - 1) := by unfold secondMinorPolynomial; positivity
  have hP₃ : 0 < thirdMinorPolynomial (r - 1) := by unfold thirdMinorPolynomial; positivity
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [leadingMatrix, Matrix.smul_apply, smul_eq_mul, h₁]
    positivity
  · simp only [leadingMatrix, Matrix.smul_apply, smul_eq_mul]
    calc
      0 < (commonDenominator r)⁻¹ ^ 2 *
          (numeratorMatrix r 0 0 * numeratorMatrix r 1 1 - numeratorMatrix r 0 1 ^ 2) := by
        rw [h₂]
        positivity
      _ = _ := by ring
  · rw [leadingMatrix, Matrix.det_smul, Fintype.card_fin, h₃]
    positivity

private theorem scalar_ldl_nonneg {a b c d e f : ℝ} (ha : 0 < a)
    (h₂ : 0 < a * d - b ^ 2)
    (h₃ : 0 < a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2)
    (x y z : ℝ) :
    0 ≤ a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z := by
  have h :
      a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z =
        (a * x + b * y + c * z) ^ 2 / a +
        ((a * d - b ^ 2) * y + (a * e - b * c) * z) ^ 2 / (a * (a * d - b ^ 2)) +
        (a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) /
          (a * d - b ^ 2) * z ^ 2 := by
    field_simp [ha.ne', h₂.ne']
    ring
  rw [h]
  exact add_nonneg
    (add_nonneg (div_nonneg (sq_nonneg _) ha.le) (div_nonneg (sq_nonneg _) (mul_pos ha h₂).le))
    (mul_nonneg (div_pos h₃ h₂).le (sq_nonneg _))

theorem leadingMatrix_quadratic_nonneg {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 6 / 5)
    (v : Fin 3 → ℝ) : 0 ≤ dotProduct v ((leadingMatrix r) *ᵥ v) := by
  let M := leadingMatrix r
  obtain ⟨ha, h₂, h₃⟩ := leadingMatrix_minors_pos hr hr'
  change 0 < M 0 0 at ha
  change 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 at h₂
  change 0 < M.det at h₃
  have hs : M.IsSymm := leadingMatrix_isSymm r
  have hdet : M.det =
      M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2 -
        M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2 := by
    rw [Matrix.det_fin_three, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2]
    ring
  rw [hdet] at h₃
  change 0 ≤ dotProduct v (M *ᵥ v)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    hs.apply 0 1, hs.apply 0 2, hs.apply 1 2]
  convert scalar_ldl_nonneg ha h₂ h₃ (v 0) (v 1) (v 2) using 1
  ring

private theorem gibbs_mass_eq {r : ℝ} (hr : 0 < r) :
    cubicMass (gibbsLevels r) = ((1 + r ^ 3) / r ^ 3) ^ 2 := by
  norm_num [cubicMass, gibbsLevels, Fin.sum_univ_four]
  field_simp [hr.ne']
  ring

set_option maxHeartbeats 1200000 in
-- Clearing the mass and energy denominators requires expanding several powers of r.
private theorem occupation_at_zero {r : ℝ} (hr : 0 < r) (h : Fin 4 → ℝ) (hh : h 3 = 0) :
    occupationTaylorCoefficient r 0 h =
      (9 * r ^ 2 * (3 * r ^ 3 + 2) * h 0 ^ 2 -
        18 * r * (1 + 2 * r ^ 3) * (h 0 * h 1 + h 0 * h 2) +
        9 * ((1 + r ^ 3) ^ 2 + r ^ 3) * (h 1 ^ 2 + h 2 ^ 2) +
        18 * r ^ 3 * h 1 * h 2) / (4 * r * (1 + r ^ 3) ^ 2) := by
  have hT : 1 + r ^ 3 ≠ 0 := by positivity
  unfold occupationTaylorCoefficient
  dsimp only
  rw [gibbs_mass_eq hr]
  norm_num [occupationEnergyFactor, occupationEdgeSum, massDisplacement, gibbsLevels,
    Fin.sum_univ_four, gamma, hh]
  field_simp [hr.ne', hT]
  ring

set_option maxHeartbeats 1200000 in
-- The thermal factors and the squared gradient are expanded together.
private theorem angular_penalty_at_zero {r : ℝ} (hr : 1 < r) (x y z : ℝ) :
    (gradientCoefficient r * (x / r + r * y - z / r ^ 2)) ^ 2 / (4 * gibbsAngularWeight r) =
      81 * r * (r * x + r ^ 3 * y - z) ^ 2 / (4 * thermalFactor r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hsub : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
  have hadd : r + 1 ≠ 0 := by positivity
  have hD : r ^ 2 - r + 1 ≠ 0 := (show 0 < r ^ 2 - r + 1 by
    nlinarith only [sq_nonneg (r - 1 / 2)]).ne'
  have hE : r ^ 2 + r + 1 ≠ 0 := by positivity
  have hT : 1 + r ^ 3 = (r + 1) * (r ^ 2 - r + 1) := by ring
  rw [thermalFactor, hT, gradientCoefficient, gibbsAngularWeight]
  field_simp [hr0.ne', hsub, hadd, hD, hE]
  ring

set_option maxHeartbeats 1200000 in
-- The cleared identity expands the entries of the full matrix quadratic form.
/-- The matrix identity for the actual occupation Taylor coefficient at (d=0). -/
theorem leading_quadratic_eq {r : ℝ} (hr : 1 < r) (h : Fin 4 → ℝ) (hh : h 3 = 0) :
    let v : Fin 3 → ℝ := ![h 0, h 1, h 2]
    occupationTaylorCoefficient r 0 h -
        (gradientCoefficient r * (h 0 / r + r * h 1 - h 2 / r ^ 2)) ^ 2 /
          (4 * gibbsAngularWeight r) =
      dotProduct v (leadingMatrix r *ᵥ v) +
        (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) / 6 + h 0 * (h 2 - h 1) / 2 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hT : 1 + r ^ 3 ≠ 0 := by positivity
  have hE : r ^ 2 + r + 1 ≠ 0 := by positivity
  dsimp only
  rw [occupation_at_zero hr0 h hh, angular_penalty_at_zero hr]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, leadingMatrix, Matrix.smul_apply,
    smul_eq_mul, numeratorMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, commonDenominator,
    thermalFactor]
  field_simp [hr0.ne', hT, hE]
  ring

/-- The exact leading quadratic lower bound for the normalized near-Gibbs upper cone. -/
theorem leading_quadratic_lower_bound {r : ℝ} (hr : 1 < r) (hr' : r ≤ 6 / 5)
    (h : Fin 4 → ℝ) (hh : h 3 = 0) (h₀ : 0 ≤ h 0) (h₁₂ : h 1 ≤ h 2) :
    (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) / 6 ≤
      occupationTaylorCoefficient r 0 h -
        (gradientCoefficient r * (h 0 / r + r * h 1 - h 2 / r ^ 2)) ^ 2 /
          (4 * gibbsAngularWeight r) := by
  rw [leading_quadratic_eq hr h hh]
  have hM := leadingMatrix_quadratic_nonneg hr.le hr' ![h 0, h 1, h 2]
  have hcross := div_nonneg (mul_nonneg h₀ (sub_nonneg.mpr h₁₂)) (by norm_num : (0 : ℝ) ≤ 2)
  exact (le_add_of_nonneg_left hM).trans (le_add_of_nonneg_right hcross)

/-- The same bound with the two baseline angular gradients as used in the cut expansion. -/
theorem leading_quadratic_lower_bound_scaled {r : ℝ} (hr : 1 < r) (hr' : r ≤ 6 / 5)
    (h : Fin 4 → ℝ) (hh : h 3 = 0) (h₀ : 0 ≤ h 0) (h₁₂ : h 1 ≤ h 2) :
    (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) / 6 ≤
      occupationTaylorCoefficient r 0 h - (g0scaled r 0 h + g2scaled r 0 h) ^ 2 /
        (4 * gibbsAngularWeight r) := by
  have hg : g0scaled r 0 h + g2scaled r 0 h =
      gradientCoefficient r * (h 0 / r + r * h 1 - h 2 / r ^ 2) := by
    simp only [g0scaled, g2scaled, zero_mul, add_zero]
    ring
  rw [hg]
  exact leading_quadratic_lower_bound hr hr' h hh h₀ h₁₂

#print axioms leadingMatrix_minors_pos
#print axioms leading_quadratic_lower_bound
#print axioms leading_quadratic_lower_bound_scaled

end D5.S3.Quantum.Semigroups.WuCubicGibbsLeadingQuadratic
