/- GID: D5/S3/Quantum/Dynamics/PauliShiftCalibration
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PauliShiftCalibration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp slope recovery under a common angle offset in a first harmonic. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp calibration of a Pauli parameter shift

The model is a real first harmonic with a common deterministic offset at every
command angle. The slope is taken at the intended angle zero.
-/

namespace D5.S3.Quantum.Dynamics.PauliShiftCalibration

open Real Set

/-- The unshifted first harmonic. -/
noncomputable def harmonic (c a b : ℝ) (x : ℝ) : ℝ :=
  c + a * cos x + b * sin x

/-- The observed curve when all command angles share the offset `δ`. -/
noncomputable def observed (c a b δ : ℝ) (x : ℝ) : ℝ :=
  harmonic c a b (x + δ)

/-- The cosine coefficient in the observed coordinates. -/
noncomputable def shiftedCos (a b δ : ℝ) : ℝ := a * cos δ + b * sin δ

/-- The sine coefficient in the observed coordinates. -/
noncomputable def shiftedSin (a b δ : ℝ) : ℝ := -a * sin δ + b * cos δ

/-- The slope readout from the two quarter turns. -/
noncomputable def quarterTurn (g : ℝ → ℝ) : ℝ := (g (π / 2) - g (-(π / 2))) / 2

/-- The intended slope is the sine coefficient. -/
theorem deriv_harmonic_zero (c a b : ℝ) : deriv (harmonic c a b) 0 = b := by
  have h := (((hasDerivAt_cos (0 : ℝ)).const_mul a).const_add c).add
    ((hasDerivAt_sin (0 : ℝ)).const_mul b)
  have h' : HasDerivAt (harmonic c a b) b 0 := by
    change HasDerivAt (fun x : ℝ => c + a * cos x + b * sin x) b 0
    simpa only [Pi.add_def, sin_zero, cos_zero, neg_zero, mul_zero, mul_one, zero_add] using h
  exact h'.deriv

/-- A common offset rotates the coefficients of the same first-harmonic model. -/
private theorem observed_eq_harmonic (c a b δ : ℝ) :
    observed c a b δ = harmonic c (shiftedCos a b δ) (shiftedSin a b δ) := by
  funext x
  simp only [observed, harmonic, shiftedCos, shiftedSin, cos_add, sin_add]
  ring

/-- The observed coefficients have the same squared radius as the original coefficients. -/
private theorem shifted_radius (a b δ : ℝ) :
    shiftedCos a b δ ^ 2 + shiftedSin a b δ ^ 2 = a ^ 2 + b ^ 2 := by
  unfold shiftedCos shiftedSin
  calc
    _ = (a ^ 2 + b ^ 2) * (sin δ ^ 2 + cos δ ^ 2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq, mul_one]

private theorem quarterTurn_harmonic (c A Y : ℝ) :
    quarterTurn (harmonic c A Y) = Y := by
  simp [quarterTurn, harmonic]

/-- The observed quarter-turn readout is the rotated sine coefficient. -/
theorem quarterTurn_observed (c a b δ : ℝ) :
    quarterTurn (observed c a b δ) = shiftedSin a b δ := by
  rw [observed_eq_harmonic, quarterTurn_harmonic]

private theorem observed_unshift (c A Y δ : ℝ) :
    observed c (shiftedCos A Y (-δ)) (shiftedSin A Y (-δ)) δ = harmonic c A Y := by
  funext x
  change harmonic c (shiftedCos A Y (-δ)) (shiftedSin A Y (-δ)) (x + δ) = _
  rw [← observed_eq_harmonic, observed, add_neg_cancel_right]

private theorem slope_in_observed_coords (a b δ : ℝ) :
    b = shiftedCos a b δ * sin δ + shiftedSin a b δ * cos δ := by
  unfold shiftedCos shiftedSin
  calc
    b = b * (sin δ ^ 2 + cos δ ^ 2) := by rw [sin_sq_add_cos_sq, mul_one]
    _ = _ := by ring

private theorem unshifted_slope (A Y δ : ℝ) :
    shiftedSin A Y (-δ) = A * sin δ + Y * cos δ := by
  simp only [shiftedSin, sin_neg, cos_neg]
  ring

/-- All absolute errors of an estimator over the radius and offset constraints. -/
def absoluteErrors (R ε : ℝ) (F : (ℝ → ℝ) → ℝ) : Set ℝ :=
  {e | ∃ c a b δ : ℝ, a ^ 2 + b ^ 2 ≤ R ^ 2 ∧ |δ| ≤ ε ∧
    e = |F (observed c a b δ) - deriv (harmonic c a b) 0|}

private theorem scaled_error_eq (c a b δ k : ℝ) :
    |k * quarterTurn (observed c a b δ) - b| =
      |shiftedCos a b δ * sin δ + shiftedSin a b δ * (cos δ - k)| := by
  rw [quarterTurn_observed, abs_sub_comm]
  congr 1
  rw [mul_sub]
  linarith only [slope_in_observed_coords a b δ]

private theorem scaled_error_unshift (A Y δ k : ℝ) :
    |k * quarterTurn (observed 0 (shiftedCos A Y (-δ)) (shiftedSin A Y (-δ)) δ) -
      shiftedSin A Y (-δ)| = |A * sin δ + Y * (cos δ - k)| := by
  rw [observed_unshift, quarterTurn_harmonic, abs_sub_comm, unshifted_slope]
  congr 1
  ring

private theorem dot_sq_le (A Y u v : ℝ) :
    (A * u + Y * v) ^ 2 ≤ (A ^ 2 + Y ^ 2) * (u ^ 2 + v ^ 2) := by
  simpa [Fin.sum_univ_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (![A, Y]) (![u, v])

private theorem abs_dot_le {R A Y : ℝ} (hR : 0 ≤ R) (h : A ^ 2 + Y ^ 2 ≤ R ^ 2)
    (u v : ℝ) : |A * u + Y * v| ≤ R * √(u ^ 2 + v ^ 2) := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hR (sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, sq_sqrt (by positivity)]
  exact (dot_sq_le A Y u v).trans (mul_le_mul_of_nonneg_right h (by positivity))

private theorem exists_abs_dot_eq {R : ℝ} (hR : 0 ≤ R) (u v : ℝ) :
    ∃ A Y : ℝ, A ^ 2 + Y ^ 2 ≤ R ^ 2 ∧ |A * u + Y * v| = R * √(u ^ 2 + v ^ 2) := by
  let N := √(u ^ 2 + v ^ 2)
  have hN : N ^ 2 = u ^ 2 + v ^ 2 := sq_sqrt (by positivity)
  change ∃ A Y : ℝ, A ^ 2 + Y ^ 2 ≤ R ^ 2 ∧ |A * u + Y * v| = R * N
  by_cases hz : N = 0
  · exact ⟨0, 0, by simpa using sq_nonneg R, by simp [hz]⟩
  refine ⟨R / N * u, R / N * v, le_of_eq ?_, ?_⟩
  · calc
      _ = (R / N) ^ 2 * (u ^ 2 + v ^ 2) := by ring
      _ = R ^ 2 := by rw [← hN, ← mul_pow, div_mul_cancel₀ _ hz]
  · calc
      _ = |R / N * (u ^ 2 + v ^ 2)| := by congr 1; ring
      _ = R * N := by
        rw [← hN, sq, ← mul_assoc, div_mul_cancel₀ _ hz,
          abs_of_nonneg (mul_nonneg hR (sqrt_nonneg _))]

private theorem scaled_error_attained_at {R ε δ : ℝ} (hR : 0 ≤ R) (hδ : |δ| ≤ ε)
    (k : ℝ) : R * √(sin δ ^ 2 + (cos δ - k) ^ 2) ∈
      absoluteErrors R ε (fun g => k * quarterTurn g) := by
  obtain ⟨A, Y, hAY, he⟩ := exists_abs_dot_eq hR (sin δ) (cos δ - k)
  refine ⟨0, shiftedCos A Y (-δ), shiftedSin A Y (-δ), δ, ?_, hδ, ?_⟩
  · rwa [shifted_radius]
  · rw [deriv_harmonic_zero, scaled_error_unshift, he]

private theorem error_length_sq (δ k : ℝ) :
    sin δ ^ 2 + (cos δ - k) ^ 2 = 1 + k ^ 2 - 2 * k * cos δ := by
  nlinarith only [sin_sq_add_cos_sq δ]

private theorem cos_min_pi_le {ε δ : ℝ} (hδ : |δ| ≤ ε) : cos (min ε π) ≤ cos δ := by
  by_cases h : ε ≤ π
  · rw [min_eq_left h, ← cos_abs δ]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ) h hδ
  · rw [min_eq_right (le_of_not_ge h), cos_pi]
    exact neg_one_le_cos δ

/-- The sharp uniform absolute error for the estimate `k * quarterTurn g`. -/
noncomputable def multiplierError (R ε k : ℝ) : ℝ :=
  if k ≤ 0 then R * (1 - k) else R * √(1 + k ^ 2 - 2 * k * cos (min ε π))

private theorem multiplierError_of_nonpos (R ε : ℝ) {k : ℝ} (hk : k ≤ 0) :
    multiplierError R ε k = R * (1 - k) := ite_eq_left hk

private theorem multiplierError_of_nonneg (R ε : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    multiplierError R ε k = R * √(1 + k ^ 2 - 2 * k * cos (min ε π)) := by
  rcases eq_or_lt_of_le hk with rfl | hk'
  · simp [multiplierError]
  · exact ite_eq_right (not_le_of_gt hk')

/-- Every multiplier has an attained worst case over all admissible curves and offsets. -/
theorem isGreatest_multiplierError {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (k : ℝ) :
    IsGreatest (absoluteErrors R ε (fun g => k * quarterTurn g)) (multiplierError R ε k) := by
  let θ := if k ≤ 0 then 0 else min ε π
  have hθ : |θ| ≤ ε := by
    unfold θ
    split
    · simpa using hε
    · rw [abs_of_nonneg (le_min hε pi_pos.le)]
      exact min_le_left _ _
  have hvalue : multiplierError R ε k = R * √(sin θ ^ 2 + (cos θ - k) ^ 2) := by
    by_cases hk : k ≤ 0
    · rw [multiplierError_of_nonpos R ε hk]
      simp [θ, hk, sqrt_sq (sub_nonneg.mpr (hk.trans zero_le_one))]
    · rw [multiplierError_of_nonneg R ε (le_of_not_ge hk)]
      simp only [θ, ite_eq_right hk, error_length_sq]
  rw [hvalue]
  refine ⟨scaled_error_attained_at hR hθ k, ?_⟩
  rintro e ⟨c, a, b, δ, hab, hδ, rfl⟩
  have hrot : shiftedCos a b δ ^ 2 + shiftedSin a b δ ^ 2 ≤ R ^ 2 := by
    rwa [shifted_radius]
  rw [deriv_harmonic_zero, scaled_error_eq]
  refine (abs_dot_le hR hrot _ _).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hR)
  rw [error_length_sq, error_length_sq]
  by_cases hk : k ≤ 0
  · have h := mul_nonneg (neg_nonneg.mpr hk) (sub_nonneg.mpr (cos_le_one δ))
    simp only [θ, ite_eq_left hk, cos_zero, mul_one]
    nlinarith only [h]
  · have h := mul_nonneg (le_of_not_ge hk) (sub_nonneg.mpr (cos_min_pi_le hδ))
    simp only [θ, ite_eq_right hk]
    nlinarith only [h]

/-- The optimal error saturates once the offset budget reaches a quarter turn. -/
noncomputable def minimaxError (R ε : ℝ) : ℝ := R * sin (min ε (π / 2))

/-- Scale the quarter-turn readout by the cosine of the capped offset budget. -/
noncomputable def calibratedEstimator (ε : ℝ) (g : ℝ → ℝ) : ℝ :=
  cos (min ε (π / 2)) * quarterTurn g

/-- The same full observed curve has two admissible slopes of opposite sign. -/
theorem indistinguishable_slopes {R ε : ℝ} (hε : 0 ≤ ε) :
    ∀ b ∈ ({minimaxError R ε, -minimaxError R ε} : Set ℝ),
      ∃ a δ : ℝ, a ^ 2 + b ^ 2 ≤ R ^ 2 ∧ |δ| ≤ ε ∧
        observed 0 a b δ = harmonic 0 R 0 := by
  let d := min ε (π / 2)
  have hd : |d| ≤ ε := by
    rw [abs_of_nonneg (le_min hε (by positivity))]
    exact min_le_left _ _
  have witness (δ : ℝ) (hδ : |δ| ≤ ε) :
      ∃ a t : ℝ, a ^ 2 + (R * sin δ) ^ 2 ≤ R ^ 2 ∧ |t| ≤ ε ∧
        observed 0 a (R * sin δ) t = harmonic 0 R 0 := by
    have hb : shiftedSin R 0 (-δ) = R * sin δ := by simp [unshifted_slope]
    rw [← hb]
    refine ⟨shiftedCos R 0 (-δ), δ, ?_, hδ, observed_unshift 0 R 0 δ⟩
    simp [shifted_radius]
  intro b hb
  rcases (show b = minimaxError R ε ∨ b = -minimaxError R ε by simpa using hb) with rfl | rfl
  · exact witness d hd
  · simpa [minimaxError, d] using witness (-d) (by rwa [abs_neg])

/-- A uniform bound for any estimator of the entire observed curve is at least the minimax error. -/
private theorem minimaxError_le {R ε B : ℝ} (hε : 0 ≤ ε) (F : (ℝ → ℝ) → ℝ)
    (hB : B ∈ upperBounds (absoluteErrors R ε F)) : minimaxError R ε ≤ B := by
  have h (b : ℝ) (hb : b ∈ ({minimaxError R ε, -minimaxError R ε} : Set ℝ)) :
      |F (harmonic 0 R 0) - b| ≤ B := by
    obtain ⟨a, δ, hab, hδ, hg⟩ := indistinguishable_slopes hε b hb
    exact hB ⟨0, a, b, δ, hab, hδ, by rw [hg, deriv_harmonic_zero]⟩
  have hp := (abs_sub_le_iff.mp (h (minimaxError R ε) (by simp))).2
  have hn := (abs_sub_le_iff.mp (h (-minimaxError R ε) (by simp))).1
  linarith only [hp, hn]

private theorem calibrated_error_eq (R ε : ℝ) (hε : 0 ≤ ε) :
    multiplierError R ε (cos (min ε (π / 2))) = minimaxError R ε := by
  by_cases h : ε ≤ π / 2
  · have hεπ : ε ≤ π := h.trans (by linarith [pi_pos])
    have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos] : -(π / 2) ≤ ε) h
    have hsin := sin_nonneg_of_nonneg_of_le_pi hε hεπ
    rw [minimaxError, min_eq_left h, multiplierError_of_nonneg R ε hcos, min_eq_left hεπ]
    congr 1
    rw [← sqrt_sq hsin]
    congr 1
    nlinarith only [sin_sq_add_cos_sq ε]
  · simp [minimaxError, min_eq_right (le_of_not_ge h), multiplierError]

/-- The calibrated estimator attains the sharp uniform error. -/
theorem isGreatest_calibratedError {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    IsGreatest (absoluteErrors R ε (calibratedEstimator ε)) (minimaxError R ε) := by
  change IsGreatest (absoluteErrors R ε (fun g => cos (min ε (π / 2)) * quarterTurn g)) _
  simpa only [calibrated_error_eq R ε hε] using
    isGreatest_multiplierError hR hε (cos (min ε (π / 2)))

/-- The minimax error is the least achievable uniform bound over all full-curve estimators. -/
theorem isLeast_uniformError {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    IsLeast {B | ∃ F : (ℝ → ℝ) → ℝ, B ∈ upperBounds (absoluteErrors R ε F)}
      (minimaxError R ε) := by
  refine ⟨⟨calibratedEstimator ε, (isGreatest_calibratedError hR hε).2⟩, ?_⟩
  rintro B ⟨F, hB⟩
  exact minimaxError_le hε F hB

/-- With positive radius, the calibrated multiplier is the unique best multiplier. -/
theorem multiplierError_eq_minimaxError_iff {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) (k : ℝ) :
    multiplierError R ε k = minimaxError R ε ↔ k = cos (min ε (π / 2)) := by
  refine ⟨?_, fun hk => hk.symm ▸ calibrated_error_eq R ε hε⟩
  intro hk
  let d := min ε (π / 2)
  have hd0 : 0 ≤ d := le_min hε (by positivity)
  have hdπ : d ≤ π := (min_le_right _ _).trans (by linarith [pi_pos])
  have hd : |d| ≤ ε := (abs_of_nonneg hd0).trans_le (min_le_left _ _)
  have h := (isGreatest_multiplierError hR.le hε k).2 (scaled_error_attained_at hR.le hd k)
  change R * √(sin d ^ 2 + (cos d - k) ^ 2) ≤ multiplierError R ε k at h
  rw [hk, minimaxError, mul_le_mul_iff_right₀ hR] at h
  have hsq := (sq_le_sq₀ (sqrt_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hd0 hdπ)).2 h
  rw [sq_sqrt (by positivity)] at hsq
  nlinarith only [hsq, sq_nonneg (cos d - k)]

/-- The true slopes consistent with the observed quarter-turn readout `Y`. -/
def compatibleSlopes (R ε Y : ℝ) : Set ℝ :=
  {b | ∃ c a δ : ℝ, a ^ 2 + b ^ 2 ≤ R ^ 2 ∧ |δ| ≤ ε ∧
    quarterTurn (observed c a b δ) = Y}

private theorem mem_compatibleSlopes_iff {R ε Y b : ℝ} :
    b ∈ compatibleSlopes R ε Y ↔
      ∃ A δ : ℝ, A ^ 2 + Y ^ 2 ≤ R ^ 2 ∧ |δ| ≤ ε ∧ b = A * sin δ + Y * cos δ := by
  constructor
  · rintro ⟨c, a, δ, hab, hδ, hY⟩
    rw [quarterTurn_observed] at hY
    rw [← hY]
    exact ⟨shiftedCos a b δ, δ, by rwa [shifted_radius], hδ, slope_in_observed_coords a b δ⟩
  · rintro ⟨A, δ, hAY, hδ, hb⟩
    rw [← unshifted_slope] at hb
    rw [hb]
    refine ⟨0, shiftedCos A Y (-δ), δ, by rwa [shifted_radius], hδ, ?_⟩
    rw [observed_unshift, quarterTurn_harmonic]

/-- The upper endpoint of the compatible slopes, with budget capped at a half turn. -/
noncomputable def slopeUpper (R ε Y : ℝ) : ℝ :=
  if R * cos (min ε π) ≤ Y then R
  else Y * cos (min ε π) + √(R ^ 2 - Y ^ 2) * sin (min ε π)

private theorem cosCoeff_mem_Icc {R Y : ℝ} (hY : |Y| ≤ R) (A : ℝ) :
    A ^ 2 + Y ^ 2 ≤ R ^ 2 ↔ A ∈ Icc (-√(R ^ 2 - Y ^ 2)) (√(R ^ 2 - Y ^ 2)) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hY
  have hYsq : Y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR])
  have hdiff : 0 ≤ R ^ 2 - Y ^ 2 := sub_nonneg.mpr hYsq
  rw [mem_Icc, ← abs_le, ← abs_of_nonneg (sqrt_nonneg (R ^ 2 - Y ^ 2)), ← sq_le_sq,
    sq_sqrt hdiff]
  exact le_sub_iff_add_le.symm

/-- For a feasible readout the upper endpoint is a compatible slope and bounds all others. -/
private theorem isGreatest_compatibleSlopes {R ε Y : ℝ} (hε : 0 ≤ ε) (hY : |Y| ≤ R) :
    IsGreatest (compatibleSlopes R ε Y) (slopeUpper R ε Y) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hY
  have hbound : R ∈ upperBounds (compatibleSlopes R ε Y) := by
    rintro b ⟨c, a, δ, hab, hδ, hread⟩
    exact le_of_abs_le (abs_le_of_sq_le_sq (by linarith only [hab, sq_nonneg a]) hR)
  rcases eq_or_lt_of_le hR with hzero | hRpos
  · have hy0 : Y = 0 := abs_eq_zero.mp (le_antisymm (hY.trans_eq hzero.symm) (abs_nonneg _))
    rw [← hzero, hy0] at hbound ⊢
    simp only [slopeUpper, zero_mul, le_refl, ite_true]
    refine ⟨mem_compatibleSlopes_iff.mpr ?_, hbound⟩
    exact ⟨0, 0, by simp, by simpa using hε, by simp⟩
  let H := √(R ^ 2 - Y ^ 2)
  let d := min ε π
  let φ := arccos (Y / R)
  have hd0 : 0 ≤ d := le_min hε pi_pos.le
  have hdπ : d ≤ π := min_le_right _ _
  have hdε : d ≤ ε := min_le_left _ _
  have hφ0 : 0 ≤ φ := arccos_nonneg _
  have hφπ : φ ≤ π := arccos_le_pi _
  have hcos : R * cos φ = Y := by
    have hy := abs_le.mp hY
    have hcos' : cos φ = Y / R :=
      cos_arccos (by apply (le_div_iff₀ hRpos).2; simpa using hy.1)
        ((div_le_one hRpos).2 hy.2)
    rw [hcos', mul_comm, div_mul_cancel₀ _ hRpos.ne']
  have hs : R * sin φ = H := by
    have hsin := sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ
    have hYsq : Y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR])
    apply (sq_eq_sq₀ (mul_nonneg hR hsin) (sqrt_nonneg _)).mp
    change (R * sin φ) ^ 2 = √(R ^ 2 - Y ^ 2) ^ 2
    rw [sq_sqrt (sub_nonneg.mpr hYsq), ← hcos, mul_pow, mul_pow]
    have htrig : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith only [sin_sq_add_cos_sq φ]
    rw [htrig]
    ring
  have hphase (t : ℝ) : H * sin t + Y * cos t = R * cos (φ - t) := by
    rw [cos_sub, mul_add, ← mul_assoc, ← mul_assoc, hcos, hs, add_comm]
  have hcut : R * cos d ≤ Y ↔ φ ≤ d := by
    rw [← hcos, mul_le_mul_iff_right₀ hRpos]
    exact strictAntiOn_cos.le_iff_ge ⟨hd0, hdπ⟩ ⟨hφ0, hφπ⟩
  have hwitness (t : ℝ) (ht : t ∈ Icc 0 d) :
      H * sin t + Y * cos t ∈ compatibleSlopes R ε Y := by
    apply mem_compatibleSlopes_iff.mpr
    refine ⟨H, t, (cosCoeff_mem_Icc hY H).mpr ⟨?_, le_rfl⟩, ?_, rfl⟩
    · exact neg_le_self (sqrt_nonneg _)
    · rw [abs_of_nonneg ht.1]
      exact ht.2.trans hdε
  change IsGreatest _ (if R * cos d ≤ Y then R else Y * cos d + H * sin d)
  by_cases h : R * cos d ≤ Y
  · rw [ite_eq_left h]
    refine ⟨?_, hbound⟩
    simpa only [hphase, sub_self, cos_zero, mul_one] using hwitness φ ⟨hφ0, hcut.mp h⟩
  · rw [ite_eq_right h, add_comm]
    refine ⟨hwitness d ⟨hd0, le_rfl⟩, ?_⟩
    have hdφ : d < φ := lt_of_not_ge (fun hle => h (hcut.mpr hle))
    have hεπ : ε ≤ π := by
      by_contra h'
      have hd_eq : d = π := min_eq_right (le_of_not_ge h')
      exact (not_lt_of_ge hφπ) (hd_eq ▸ hdφ)
    intro b hb
    obtain ⟨A, δ, hAY, hδ, rfl⟩ := mem_compatibleSlopes_iff.mp hb
    have hδd : |δ| ≤ d := le_min hδ (hδ.trans hεπ)
    have hδπ : |δ| ≤ π := hδd.trans hdπ
    have hA : |A| ≤ H := abs_le.mpr ((cosCoeff_mem_Icc hY A).mp hAY)
    calc
      A * sin δ + Y * cos δ ≤ H * sin |δ| + Y * cos |δ| := by
        rw [cos_abs]
        apply add_le_add_left
        calc
          A * sin δ ≤ |A * sin δ| := le_abs_self _
          _ = |A| * sin |δ| := by rw [abs_mul, abs_sin_eq_sin_abs_of_abs_le_pi hδπ]
          _ ≤ H * sin |δ| :=
            mul_le_mul_of_nonneg_right hA (sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) hδπ)
      _ ≤ H * sin d + Y * cos d := by
        rw [hphase, hphase]
        exact mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
          (sub_nonneg.mpr hdφ.le) (by linarith [abs_nonneg δ]) (sub_le_sub_left hδd φ)) hR

private theorem neg_mem_compatibleSlopes {R ε Y b : ℝ} (hb : b ∈ compatibleSlopes R ε Y) :
    -b ∈ compatibleSlopes R ε (-Y) := by
  obtain ⟨A, δ, hAY, hδ, he⟩ := mem_compatibleSlopes_iff.mp hb
  apply mem_compatibleSlopes_iff.mpr
  exact ⟨-A, δ, by simpa using hAY, hδ, by rw [he]; ring⟩

/-- The lower endpoint is the negative of the upper endpoint for the negated readout. -/
private theorem isLeast_compatibleSlopes {R ε Y : ℝ} (hε : 0 ≤ ε) (hY : |Y| ≤ R) :
    IsLeast (compatibleSlopes R ε Y) (-slopeUpper R ε (-Y)) := by
  have hu := isGreatest_compatibleSlopes hε (show |-Y| ≤ R by rwa [abs_neg])
  refine ⟨?_, ?_⟩
  · simpa only [neg_neg] using neg_mem_compatibleSlopes hu.1
  · intro b hb
    simpa only [neg_neg] using neg_le_neg (hu.2 (neg_mem_compatibleSlopes hb))

/-- Every slope between the two attained endpoints is compatible with the readout. -/
theorem compatibleSlopes_eq_Icc {R ε Y : ℝ} (hε : 0 ≤ ε) (hY : |Y| ≤ R) :
    compatibleSlopes R ε Y = Icc (-slopeUpper R ε (-Y)) (slopeUpper R ε Y) := by
  let H := √(R ^ 2 - Y ^ 2)
  let slope : ℝ × ℝ → ℝ := fun p => p.1 * sin p.2 + Y * cos p.2
  have hImage : compatibleSlopes R ε Y = slope '' (Icc (-H) H ×ˢ Icc (-ε) ε) := by
    ext b
    rw [mem_compatibleSlopes_iff]
    constructor
    · rintro ⟨A, δ, hAY, hδ, rfl⟩
      exact ⟨(A, δ), ⟨(cosCoeff_mem_Icc hY A).mp hAY, abs_le.mp hδ⟩, rfl⟩
    · rintro ⟨⟨A, δ⟩, ⟨hA, hδ⟩, rfl⟩
      exact ⟨A, δ, (cosCoeff_mem_Icc hY A).mpr hA, abs_le.mpr hδ, rfl⟩
  have hContinuous : Continuous slope :=
    (continuous_fst.mul (continuous_sin.comp continuous_snd)).add
      (continuous_const.mul (continuous_cos.comp continuous_snd))
  have hConnected : (compatibleSlopes R ε Y).OrdConnected := by
    rw [hImage]
    have hRectangle : IsPreconnected (Icc (-H) H ×ˢ Icc (-ε) ε) :=
      isPreconnected_Icc.prod isPreconnected_Icc
    exact (hRectangle.image slope hContinuous.continuousOn).ordConnected
  have hl := isLeast_compatibleSlopes hε hY
  have hu := isGreatest_compatibleSlopes hε hY
  exact Subset.antisymm (fun _ hb => ⟨hl.2 hb, hu.2 hb⟩) (hConnected.out hl.1 hu.1)

/-- The set of compatible slopes is nonempty exactly for a feasible readout. -/
theorem compatibleSlopes_nonempty_iff {R ε Y : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    (compatibleSlopes R ε Y).Nonempty ↔ |Y| ≤ R := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨A, δ, hAY, hδ, h⟩ := mem_compatibleSlopes_iff.mp hb
    have hs : Y ^ 2 ≤ R ^ 2 := by linarith only [hAY, sq_nonneg A]
    simpa only [abs_of_nonneg hR] using sq_le_sq.mp hs
  · intro hY
    exact ⟨slopeUpper R ε Y, (isGreatest_compatibleSlopes hε hY).1⟩

end D5.S3.Quantum.Dynamics.PauliShiftCalibration
