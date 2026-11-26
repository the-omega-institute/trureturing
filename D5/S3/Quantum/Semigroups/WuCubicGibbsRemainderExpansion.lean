/- GID: D5/S3/Quantum/Semigroups/WuCubicGibbsRemainderExpansion
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuCubicGibbsRemainderExpansion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact cancellation in the near-Gibbs common-tilt numerator. -/

import D5.S3.Quantum.Semigroups.WuCubicGibbsLeadingQuadratic
import Batteries.Tactic.OpenPrivate
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators

namespace D5.S3.Quantum.Semigroups.WuCubicGibbsRemainderExpansion

open WuCubicAngularCertificate
open WuCubicOccupationTaylor
open WuCubicGibbsScaledCoefficients
open WuCubicGibbsLeadingQuadratic (gibbsAngularWeight gibbs_angular_weight_eq)
open private gamma c bias cutA cutB from D5.S3.Quantum.Semigroups.WuRepeatedMiddleCubic
open private adjacentFactor from D5.S3.Quantum.Semigroups.WuCubicGibbsScaledCoefficients

private def massSlope (r : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  3 * (∑ i, gibbsLevels r i ^ 2 * h i)

private def massRemainder (r d : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  3 * (∑ i, gibbsLevels r i * h i ^ 2) + d * cubicMass h

private theorem mass_displacement_eq (r d : ℝ) (h : Fin 4 → ℝ) :
    massDisplacement (gibbsLevels r) h d = massSlope r h + d * massRemainder r d h := by
  simp only [massDisplacement, massSlope, massRemainder, cubicMass, Fin.sum_univ_four]
  ring

/-- The occupation remainder `O₁` after factoring out one power of displacement. -/
def occupationRemainder (r d : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  let T := cubicMass (gibbsLevels r)
  let M₀ := massSlope r h
  let Md := massRemainder r d h
  gamma r * occupationEdgeSum (fun i j => (r * h i - h j) ^ 2 * (r * h i + h j)) +
    (2 * M₀ * Md + d * Md ^ 2) / (4 * T) -
    (M₀ + d * Md) ^ 3 / (12 * T ^ 2) -
    (9 / 4) * cubicMass h - (3 / 4) * d * (∑ i, h i ^ 4)

/-- The coefficient `O₂` in the change of `O₁` from its value at zero. -/
def occupationSecondRemainder (r d : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  let T := cubicMass (gibbsLevels r)
  let M₀ := massSlope r h
  let Md := massRemainder r d h
  (2 * M₀ * cubicMass h + Md ^ 2) / (4 * T) -
    (3 * M₀ ^ 2 * Md + 3 * d * M₀ * Md ^ 2 + d ^ 2 * Md ^ 3) / (12 * T ^ 2) -
    (3 / 4) * (∑ i, h i ^ 4)

theorem occupation_taylor_expansion (r d : ℝ) (h : Fin 4 → ℝ) :
    occupationTaylorCoefficient r d h =
      occupationTaylorCoefficient r 0 h + d * occupationRemainder r d h := by
  simp only [occupationTaylorCoefficient, occupationEnergyFactor, occupationEdgeSum,
    occupationRemainder, mass_displacement_eq, cubicMass, zero_mul, add_zero, sub_zero,
    div_eq_mul_inv]
  ring

theorem occupation_remainder_expansion (r d : ℝ) (h : Fin 4 → ℝ) :
    occupationRemainder r d h =
      occupationRemainder r 0 h + d * occupationSecondRemainder r d h := by
  have hMd : massRemainder r 0 h = massRemainder r d h - d * cubicMass h := by
    simp only [massRemainder, zero_mul, add_zero, add_sub_cancel_right]
  simp only [occupationRemainder, occupationSecondRemainder, hMd, zero_mul, add_zero,
    sub_zero, div_eq_mul_inv]
  ring

/-- The common-tilt gradient `b₀` at the Gibbs levels. -/
def tiltSlope (r : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  g0scaled r 0 h + g2scaled r 0 h

/-- The sum of the endpoint remainders, with value `G₁` at zero displacement. -/
def tiltRemainder (r d : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  let g := gibbsLevels r
  endpointRemainder r d (g 0) (g 1) (h 0) (h 1) (g 1) (h 1) (h 2) +
    endpointRemainder r d (g 2) (g 3) (h 2) 0 (g 1) (h 1) (h 2)

/-- The sum `G₂` of the cubic endpoint coefficients. -/
def tiltCubic (r : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  endpointCubic r (h 0) (h 1) (h 1) (h 2) + endpointCubic r (h 2) 0 (h 1) (h 2)

theorem tilt_remainder_expansion (r d : ℝ) (h : Fin 4 → ℝ) :
    tiltRemainder r d h = tiltRemainder r 0 h + d * tiltCubic r h := by
  simp only [tiltRemainder, tiltCubic, endpoint_remainder_eq r d]
  ring

theorem tilt_sum_expansion (r d : ℝ) (h : Fin 4 → ℝ) :
    g0scaled r d h + g2scaled r d h =
      tiltSlope r h + d * tiltRemainder r 0 h + d ^ 2 * tiltCubic r h := by
  calc
    g0scaled r d h + g2scaled r d h = tiltSlope r h + d * tiltRemainder r d h := by
      simp only [tiltSlope, tiltRemainder, g0scaled, g2scaled, zero_mul, add_zero]
      ring
    _ = _ := by
      rw [tilt_remainder_expansion r d h]
      ring

/-- The common-tilt weight from the angular bound. Set `removedBias` to zero
for the refined bound and one for the matched bound. -/
def commonTiltWeight (r m n q removedBias : ℝ) : ℝ :=
  let E := cutEnergy r m n q
  let B := cutBias r m n q
  let L₀ := matchedMixture E B
  let P₀ := (E 0 + lowerCoeff r m n q - L₀) / 2
  let P₂ := (E 2 + upperCoeff r n q - L₀) / 2
  P₀ + P₂ + (1 - removedBias) * (B 1 / 2)

private def energySlope (r v w a b : ℝ) : ℝ :=
  c r * (2 * (w - v) * (b - a) * (v + w) + (w - v) ^ 2 * (a + b))

/-- The linear coefficient `p₁` of the common-tilt weight. -/
def commonTiltWeightSlope (r removedBias : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  let g := gibbsLevels r
  let s := g 1
  let u := h 1
  let t := h 2
  (energySlope r (g 0) s (h 0) u + energySlope r s 1 t 0) / 2 +
    (t - u) * (lowerCoeffScaled r (g 0) s s + upperCoeffScaled r s s) / 2 -
    removedBias * (bias r * (3 * s ^ 2 * (t - u)) / 2)

/-- The common-tilt weight remainder `p₂` after factoring out `d ^ 2`. -/
def commonTiltWeightRemainder (r d removedBias : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  let g := gibbsLevels r
  let s := g 1
  let u := h 1
  let t := h 2
  (energyRemainder r d (g 0) s (h 0) u + energyRemainder r d s 1 t 0 +
    adjacentRemainder r d (g 0) s (h 0) u s u t + adjacentRemainder r d s 1 t 0 s u t) / 2 +
    energyRemainder r d s s u t - removedBias * halfBiasRemainder r d s s u t

set_option maxHeartbeats 1200000 in
theorem common_tilt_weight_expansion {r : ℝ} (hr : 0 < r)
    (d removedBias : ℝ) (h : Fin 4 → ℝ) :
    let x := fun i => gibbsLevels r i + d * h i
    commonTiltWeight r (x 0) (x 1) (x 2) removedBias =
      gibbsAngularWeight r + d * commonTiltWeightSlope r removedBias h +
        d ^ 2 * commonTiltWeightRemainder r d removedBias h := by
  have hg₂ : gibbsLevels r 2 = gibbsLevels r 1 := rfl
  have hbase :
      (cutA r (gibbsLevels r 0) (gibbsLevels r 1) + cutA r (gibbsLevels r 1) 1) / 2 =
        gibbsAngularWeight r := by
    simpa only [cutEnergy, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hg₂] using gibbs_angular_weight_eq hr
  simp only [commonTiltWeight, matchedMixture, commonTiltWeightSlope,
    commonTiltWeightRemainder, lower_coeff_eq, upper_coeff_eq, cutEnergy, cutBias,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hg₂, ← hbase]
  simp only [energySlope, energyRemainder, adjacentRemainder, halfBiasRemainder,
    lowerCoeffScaled, upperCoeffScaled, adjacentFactor, cutA, cutB]
  ring

/-- The leading quadratic `Q₀` of the normalized common-tilt bound. -/
def leadingQuadratic (r : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  occupationTaylorCoefficient r 0 h - tiltSlope r h ^ 2 / (4 * gibbsAngularWeight r)

/-- The homogeneous cubic `C₃` of the common-tilt numerator. -/
def numeratorCubic (r removedBias : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  4 * gibbsAngularWeight r * occupationRemainder r 0 h +
    4 * commonTiltWeightSlope r removedBias h * occupationTaylorCoefficient r 0 h -
    2 * tiltSlope r h * tiltRemainder r 0 h

/-- The common-tilt numerator remainder `C₄` after the quadratic and cubic terms. -/
def numeratorQuarticRemainder (r d removedBias : ℝ) (h : Fin 4 → ℝ) : ℝ :=
  4 * (gibbsAngularWeight r * occupationSecondRemainder r d h +
    commonTiltWeightSlope r removedBias h * occupationRemainder r d h +
    commonTiltWeightRemainder r d removedBias h *
      (occupationTaylorCoefficient r 0 h + d * occupationRemainder r d h)) -
    tiltRemainder r d h ^ 2 - 2 * tiltSlope r h * tiltCubic r h

/-- Exact factorization of the numerator in both normalized angular tests. -/
theorem common_tilt_numerator_eq {r : ℝ} (hr : 1 < r)
    (d removedBias : ℝ) (h : Fin 4 → ℝ) :
    let x := fun i => gibbsLevels r i + d * h i
    4 * commonTiltWeight r (x 0) (x 1) (x 2) removedBias * occupationTaylorCoefficient r d h -
        (g0scaled r d h + g2scaled r d h) ^ 2 =
      4 * gibbsAngularWeight r * leadingQuadratic r h + d * numeratorCubic r removedBias h +
        d ^ 2 * numeratorQuarticRemainder r d removedBias h := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hsub : 0 < r - 1 := sub_pos.mpr hr
  have hp₀ : 4 * gibbsAngularWeight r ≠ 0 := by
    unfold gibbsAngularWeight
    positivity
  have hcancel : 4 * gibbsAngularWeight r * (tiltSlope r h ^ 2 / (4 * gibbsAngularWeight r)) =
      tiltSlope r h ^ 2 := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hp₀]
  have hleading :
      4 * gibbsAngularWeight r * leadingQuadratic r h =
        4 * gibbsAngularWeight r * occupationTaylorCoefficient r 0 h - tiltSlope r h ^ 2 := by
    rw [leadingQuadratic, mul_sub, hcancel]
  dsimp only [numeratorCubic, numeratorQuarticRemainder]
  rw [common_tilt_weight_expansion hr₀ d removedBias h, occupation_taylor_expansion r d h,
    tilt_sum_expansion r d h, hleading, tilt_remainder_expansion r d h,
    occupation_remainder_expansion r d h]
  ring

end D5.S3.Quantum.Semigroups.WuCubicGibbsRemainderExpansion
