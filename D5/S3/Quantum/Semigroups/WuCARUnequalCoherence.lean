/- GID: D5/S3/Quantum/Semigroups/WuCARUnequalCoherence
   generality: G
   mirror-B: D5/B/S3/Quantum/Semigroups/WuCARUnequalCoherence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [https://arxiv.org/html/2610.33686v1#S3.E54]
   utility: none
   digest: Strict separation from one-mode coherence in the unequal-temperature Wu cubic deficit. -/

import D5.S3.Quantum.Semigroups.TwistedTwoModeOUComparison
import D5.S3.Quantum.Semigroups.WuOneModeCubic
import Batteries.Tactic.OpenPrivate

/-! Strict separation for the physical rank-one cubic deficit at two distinct
temperatures. The bound for one coherent mode follows from the literal CAR
jumps on the complex occupation space. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Matrix Kronecker
open scoped BigOperators Matrix InnerProductSpace

open D5.S3.Quantum.Semigroups.TwistedTwoModeOUComparison (modeJump)
open D5.S3.Quantum.Semigroups.WuRepeatedMiddleCubic (alpha)
open private mode_car localJump signZ from D5.S3.Quantum.Semigroups.TwistedTwoModeOUComparison
open private car_projection column_inner from D5.S3.Quantum.Foundation.TwoKrausRankOneAttenuation
open private gibbsLow gibbsHigh from D5.S3.Quantum.Semigroups.WuRepeatedMiddleCubic
open private alpha_log from D5.S3.Quantum.Semigroups.WuOneModeCubic

namespace D5.S3.Quantum.Semigroups.WuCARUnequalCoherence

abbrev Occupation := Fin 2 × Fin 2
abbrev State := EuclideanSpace ℂ Occupation
abbrev Mat := Matrix Occupation Occupation ℂ

private def expectation (ψ : State) (A : Mat) : ℂ :=
  let u := WithLp.ofLp ψ
  star u ⬝ᵥ (A *ᵥ u)

/-- The expected hole projector of the literal Jordan–Wigner mode. -/
def holeOccupation (i : Fin 2) (ψ : State) : ℝ :=
  (expectation ψ (modeJump i * (modeJump i)ᴴ)).re

/-- The complex lowering expectation. The adjoint convention conjugates it. -/
def jumpExpectation (i : Fin 2) (ψ : State) : ℂ :=
  expectation ψ (modeJump i)

private theorem norm_action_sq (ψ : State) (A : Mat) :
    ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp ψ)‖ ^ 2 = (expectation ψ (Aᴴ * A)).re := by
  rw [expectation, ← column_inner, dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp,
    inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem holeOccupation_nonneg (i : Fin 2) (ψ : State) : 0 ≤ holeOccupation i ψ := by
  simpa only [norm_action_sq, conjTranspose_conjTranspose, holeOccupation] using
    (sq_nonneg ‖WithLp.toLp 2 ((modeJump i)ᴴ *ᵥ WithLp.ofLp ψ)‖)

/-- CAR gives the complementary occupation. Cauchy–Schwarz on the adjoint
jump and complementary projector bounds the coherence for any complex state. -/
theorem coherence_bound (i : Fin 2) (ψ : State) (hψ : ‖ψ‖ = 1) :
    Complex.normSq (jumpExpectation i ψ) ≤
      holeOccupation i ψ * (1 - holeOccupation i ψ) := by
  let J := modeJump i
  let P := Jᴴ * J
  let u := WithLp.ofLp ψ
  have hunit : expectation ψ 1 = 1 := by
    rw [expectation, one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  obtain ⟨hn, hcar⟩ := mode_car i
  obtain ⟨_, _, _, hJF, hcomp⟩ := car_projection J hn hcar
  have hJP : J * P = J := by
    rw [show P = 1 - J * Jᴴ from hcomp, mul_sub, mul_one, hJF, sub_zero]
  have hPP : Pᴴ * P = P := by
    have hself : Pᴴ = P := by simp [P]
    rw [hself, show P = Jᴴ * J from rfl, mul_assoc]
    exact congrArg (fun A : Mat => Jᴴ * A) hJP
  have hhole : ‖WithLp.toLp 2 (Jᴴ *ᵥ u)‖ ^ 2 = holeOccupation i ψ := by
    rw [norm_action_sq, conjTranspose_conjTranspose]
    rfl
  have hparticle : ‖WithLp.toLp 2 (P *ᵥ u)‖ ^ 2 = 1 - holeOccupation i ψ := by
    rw [norm_action_sq, hPP, show P = 1 - J * Jᴴ from hcomp]
    have hu : (star u ⬝ᵥ u).re = 1 := by
      simpa only [expectation, one_mulVec, Complex.one_re] using congrArg Complex.re hunit
    simp only [expectation, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]
    rw [hu]
    rfl
  have hinner : star (Jᴴ *ᵥ u) ⬝ᵥ (P *ᵥ u) = jumpExpectation i ψ := by
    rw [column_inner, conjTranspose_conjTranspose, hJP]
    rfl
  have hcs := norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 (Jᴴ *ᵥ u) : State) (WithLp.toLp 2 (P *ᵥ u) : State)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, hinner] at hcs
  rw [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (‖WithLp.toLp 2 (Jᴴ *ᵥ u)‖ * ‖WithLp.toLp 2 (P *ᵥ u)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = _ := by rw [mul_pow, hhole, hparticle]

private def base : ℝ := 17 / 10
private def power (i : Fin 2) : ℕ := ![2, 3] i

/-- The local cubic Gibbs ratio, with the right mode at the cap. -/
def ratio (i : Fin 2) : ℝ := base ^ power i

def temperature (i : Fin 2) : ℝ := 3 * Real.log (ratio i)

theorem temperatures :
    temperature 0 = 6 * Real.log (17 / 10) ∧ temperature 1 = 9 * Real.log (17 / 10) := by
  constructor <;> simp [temperature, ratio, base, power, Real.log_pow] <;> ring

theorem temperature_within_cap (i : Fin 2) :
    0 ≤ temperature i ∧ temperature i ≤ temperature 1 := by
  have h := Real.log_nonneg (show (1 : ℝ) ≤ 17 / 10 by norm_num)
  obtain ⟨h0, h1⟩ := temperatures
  fin_cases i
  · change 0 ≤ temperature 0 ∧ temperature 0 ≤ temperature 1
    rw [h0, h1]
    constructor <;> linarith
  · change 0 ≤ temperature 1 ∧ temperature 1 ≤ temperature 1
    rw [h1]
    constructor <;> linarith

theorem temperature_ratio (i : Fin 2) : Real.exp (temperature i / 3) = ratio i := by
  have hpos : 0 < ratio i := by
    fin_cases i <;> norm_num [ratio, power, base]
  rw [temperature, show 3 * Real.log (ratio i) / 3 = Real.log (ratio i) by ring]
  exact Real.exp_log hpos

def covariance (i : Fin 2) : ℝ :=
  ratio i / (ratio i ^ 2 - ratio i + 1)

def holeCost (i : Fin 2) : ℝ :=
  (ratio i ^ 3 - 1) / (ratio i ^ 3 + 1) -
    ((power i : ℝ) / 3) * ((ratio 1 ^ 2 - 1) / (ratio 1 ^ 2 + ratio 1 + 1))

theorem coefficient_signs (i : Fin 2) : 0 < holeCost i ∧ holeCost i < covariance i := by
  fin_cases i <;> norm_num [covariance, holeCost, ratio, power, base]

/-- Gain per unit of the cubic energy prefactor, measured from the filled state. -/
def gain (ψ : State) : ℝ :=
  (covariance 0 * Complex.normSq (jumpExpectation 0 ψ) - holeCost 0 * holeOccupation 0 ψ) +
    (covariance 1 * Complex.normSq (jumpExpectation 1 ψ) - holeCost 1 * holeOccupation 1 ψ)

def oneModeBound (i : Fin 2) : ℝ :=
  (covariance i - holeCost i) ^ 2 / (4 * covariance i)

theorem single_mode_gain_le (i : Fin 2) (ψ : State) (hψ : ‖ψ‖ = 1) :
    covariance i * Complex.normSq (jumpExpectation i ψ) - holeCost i * holeOccupation i ψ ≤
      oneModeBound i := by
  let c := covariance i
  let d := holeCost i
  let q := holeOccupation i ψ
  have hc : 0 < c := (coefficient_signs i).1.trans (coefficient_signs i).2
  calc
    _ ≤ c * (q * (1 - q)) - d * q :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left (coherence_bound i ψ hψ) hc.le) _
    _ ≤ oneModeBound i := by
      change _ ≤ (c - d) ^ 2 / (4 * c)
      apply (le_div_iff₀ (by positivity : 0 < 4 * c)).2
      nlinarith [sq_nonneg (2 * c * q - (c - d))]

theorem one_coherence_zero_gain_le (ψ : State) (hψ : ‖ψ‖ = 1)
    (hz : jumpExpectation 0 ψ = 0 ∨ jumpExpectation 1 ψ = 0) :
    gain ψ ≤ max (oneModeBound 0) (oneModeBound 1) := by
  have hcost (i : Fin 2) : 0 ≤ holeCost i * holeOccupation i ψ :=
    mul_nonneg (coefficient_signs i).1.le (holeOccupation_nonneg i ψ)
  unfold gain
  rcases hz with hz | hz
  · rw [hz, Complex.normSq_zero, mul_zero]
    apply le_trans _ (le_max_right (oneModeBound 0) (oneModeBound 1))
    linarith [single_mode_gain_le 1 ψ hψ, hcost 0]
  · rw [hz, Complex.normSq_zero, mul_zero]
    apply le_trans _ (le_max_left (oneModeBound 0) (oneModeBound 1))
    linarith [single_mode_gain_le 0 ψ hψ, hcost 1]

/-- The vector `(-1,15,-19,100)/sqrt(10587)` in occupation order `00,01,10,11`. -/
def witness : State :=
  WithLp.toLp 2 fun ij =>
    (((![![-1, 15], ![-19, 100]] : Fin 2 → Fin 2 → ℝ) ij.1 ij.2 /
      Real.sqrt 10587 : ℝ) : ℂ)

private theorem witness_scale_sq : ((Real.sqrt 10587)⁻¹)^2 = (10587 : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]

theorem witness_unit : ‖witness‖ = 1 := by
  have h : ‖witness‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, witness, PiLp.toLp_apply,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal, div_eq_mul_inv]
    ring_nf
    rw [abs_of_nonneg (Real.sqrt_nonneg _), witness_scale_sq]
    norm_num
  nlinarith [norm_nonneg witness]

set_option maxHeartbeats 800000 in
-- Both hole projectors are evaluated by expanding products of four-dimensional matrices.
/-- The right coherence has the sign of the word `diag(-1,1) ⊗ E₀₁`. -/
theorem witness_moments :
    holeOccupation 1 witness = 362 / 10587 ∧
    holeOccupation 0 witness = 226 / 10587 ∧
    jumpExpectation 1 witness = ((-(1885 / 10587) : ℝ) : ℂ) ∧
    jumpExpectation 0 witness = ((1519 / 10587 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩ <;>
    norm_num [holeOccupation, jumpExpectation, expectation, witness, modeJump, localJump, signZ,
      Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def,
      Complex.mul_re, Complex.mul_im, div_eq_mul_inv] <;>
    ring_nf <;> rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10587)] <;> norm_num

theorem witness_gain :
    gain witness = covariance 1 * (1885 / 10587)^2 + covariance 0 * (1519 / 10587)^2 -
      holeCost 1 * (362 / 10587) - holeCost 0 * (226 / 10587) := by
  obtain ⟨hq1, hq0, hz1, hz0⟩ := witness_moments
  rw [gain, hq0, hq1, hz0, hz1]
  simp only [Complex.normSq_ofReal]
  ring

private theorem rational_separation :
    max (oneModeBound 0) (oneModeBound 1) < gain witness - 1 / 50000 := by
  rw [witness_gain, max_lt_iff]
  norm_num [oneModeBound, covariance, holeCost, ratio, power, base]

/-- The literal normalized two-mode vector beats every complex pure state
whose lowering expectation vanishes in at least one mode. -/
theorem strict_physical_separation (ψ : State) (hψ : ‖ψ‖ = 1)
    (hz : jumpExpectation 0 ψ = 0 ∨ jumpExpectation 1 ψ = 0) :
    1 / 50000 < gain witness - gain ψ := by
  have h := (one_coherence_zero_gain_le ψ hψ hz).trans_lt rational_separation
  linarith

/-- The coefficients of the normalized cubic source identity at these Gibbs ratios. -/
theorem source_coefficients (i : Fin 2) :
    covariance i = gibbsLow (ratio i) * ratio i + gibbsHigh (ratio i) / ratio i ∧
    holeCost i = gibbsHigh (ratio i) - gibbsLow (ratio i) -
      alpha (ratio 1) * temperature i / (9 / 4) := by
  have hα := alpha_log (show 1 < ratio 1 by norm_num [ratio, power, base])
  have hlog : (power i : ℝ) * Real.log (ratio 1) = 3 * Real.log (ratio i) := by
    simp [ratio, power, Real.log_pow]
    ring
  have hcost : alpha (ratio 1) * temperature i / (9 / 4) =
      ((power i : ℝ) / 3) * ((ratio 1 ^ 2 - 1) / (ratio 1 ^ 2 + ratio 1 + 1)) := by
    rw [temperature, ← hlog]
    calc
      _ = (power i : ℝ) * (alpha (ratio 1) * Real.log (ratio 1)) / (9 / 4) := by ring
      _ = _ := by
        have hden : ratio 1 ^ 2 + ratio 1 + 1 ≠ 0 := by
          norm_num [ratio, power, base]
        rw [hα]
        field_simp [hden]
        ring
  constructor
  · fin_cases i <;> norm_num [covariance, gibbsLow, gibbsHigh, ratio, power, base]
  · rw [hcost]
    fin_cases i <;> norm_num [holeCost, gibbsLow, gibbsHigh, ratio, power, base]

/-- Wu's normalized rank-one cubic source expression `Δ₃(X)/T` uses
`K = 9/4` and the cap coefficient `α`. The mode contributions to the
energy divided by `K` and to the relative entropy are the two parentheses.
On a normalized rank-one projector the jump pairing is the squared modulus
of the jump expectation, and the Gibbs logarithm contributes
`-log b + β q` for hole probability `q`. -/
def sourceRankOneDeficit (ψ : State) : ℝ :=
  ∑ i : Fin 2,
    let a := gibbsLow (ratio i)
    let b := gibbsHigh (ratio i)
    (9 / 4) * (a * (1 - holeOccupation i ψ) + b * holeOccupation i ψ -
      (a * ratio i + b / ratio i) * Complex.normSq (jumpExpectation i ψ)) -
    alpha (ratio 1) * (-Real.log b + temperature i * holeOccupation i ψ)

def filledConstant : ℝ :=
  ∑ i : Fin 2, ((9 / 4) * gibbsLow (ratio i) +
    alpha (ratio 1) * Real.log (gibbsHigh (ratio i)))

theorem source_deficit_eq_filled_sub_gain (ψ : State) :
    sourceRankOneDeficit ψ = filledConstant - (9 / 4) * gain ψ := by
  unfold sourceRankOneDeficit filledConstant gain
  simp only [Fin.sum_univ_two]
  rw [(source_coefficients 0).1, (source_coefficients 1).1,
    (source_coefficients 0).2, (source_coefficients 1).2]
  ring

theorem strict_source_deficit_separation (ψ : State) (hψ : ‖ψ‖ = 1)
    (hz : jumpExpectation 0 ψ = 0 ∨ jumpExpectation 1 ψ = 0) :
    (9 / 4) / 50000 < sourceRankOneDeficit ψ - sourceRankOneDeficit witness := by
  rw [source_deficit_eq_filled_sub_gain, source_deficit_eq_filled_sub_gain]
  linarith [strict_physical_separation ψ hψ hz]

#print axioms witness_unit
#print axioms witness_moments
#print axioms strict_physical_separation
#print axioms strict_source_deficit_separation

end D5.S3.Quantum.Semigroups.WuCARUnequalCoherence
