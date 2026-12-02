/- GID: D5/S3/Geometry/ProbabilityTransport/ThreeClockDecoder
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ThreeClockDecoder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quantitative fixed-margin reconstruction from explicit three-clock means. -/

module

public import Mathlib.Analysis.Matrix.Normed
import all D5.S3.Geometry.ProbabilityTransport.ThreeClockDecoder.Certificate
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Stability certificates for fixed-margin three-clock reconstruction. -/

set_option autoImplicit false

public section

namespace D5.S3.Geometry.ProbabilityTransport.ThreeClockDecoder

open scoped Matrix Matrix.Norms.Operator
open Certificate

private theorem sinh_cubic_enclosure (x : ℝ) (hx : 0 ≤ x) (hxmax : x ≤ 1 / 50) :
    0 ≤ Real.sinh x - (x + x ^ 3 / 6) ∧
      Real.sinh x - (x + x ^ 3 / 6) ≤ 1 / 10 ^ 10 := by
  let term (n : ℕ) : ℝ := x ^ (2 * n + 1) / ↑(2 * n + 1).factorial
  have summableTerm : Summable term := (Real.hasSum_sinh x).summable
  have tailSummable : Summable (fun n => term (n + 2)) :=
    (summable_nat_add_iff 2).2 summableTerm
  have split : Real.sinh x = x + x ^ 3 / 6 + ∑' n, term (n + 2) := by
    have h := summableTerm.sum_add_tsum_nat_add 2
    rw [← (Real.hasSum_sinh x).tsum_eq]
    change ∑' n, term n = _
    rw [← h]
    norm_num [Finset.sum_range_succ, term]
  have step : ∀ n : ℕ, term (n + 2) ≤ ((1 / 50 : ℝ) ^ 5 / 120) * (1 / 2) ^ n := by
    intro n
    have exponentEq : 2 * (n + 2) + 1 = 5 + 2 * n := by omega
    have hpow : x ^ (5 + 2 * n) ≤ (1 / 50 : ℝ) ^ 5 * (1 / 2) ^ n := by
      rw [pow_add, pow_mul]
      have hsquare : x ^ 2 ≤ (1 / 2 : ℝ) := by nlinarith
      exact mul_le_mul (pow_le_pow_left₀ hx hxmax _) (pow_le_pow_left₀ (sq_nonneg _) hsquare _)
        (pow_nonneg (sq_nonneg _) _) (by norm_num)
    have hfactorial : (120 : ℝ) ≤ ↑(5 + 2 * n).factorial := by
      exact_mod_cast (show 120 ≤ (5 + 2 * n).factorial from
        Nat.factorial_le (show 5 ≤ 5 + 2 * n by omega))
    unfold term
    rw [exponentEq]
    calc
      _ ≤ x ^ (5 + 2 * n) / 120 :=
        div_le_div_of_nonneg_left (pow_nonneg hx _) (by norm_num) hfactorial
      _ ≤ ((1 / 50 : ℝ) ^ 5 * (1 / 2) ^ n) / 120 := div_le_div_of_nonneg_right hpow (by norm_num)
      _ = ((1 / 50 : ℝ) ^ 5 / 120) * (1 / 2) ^ n := by ring
  have majorized : ∑' n, term (n + 2) ≤ (1 / 50 : ℝ) ^ 5 / 120 * 2 := by
    have hs := tailSummable.tsum_le_tsum step <| summable_geometric_two.mul_left _
    rwa [tsum_mul_left, tsum_geometric_two] at hs
  rw [split]
  constructor
  · have h : 0 ≤ ∑' n, term (n + 2) := tsum_nonneg fun _ => by unfold term; positivity
    linarith
  · norm_num at majorized ⊢
    linarith

private def logMidpoint : ℚ := 13862943611 / 20000000000

private def invSqrtMidpoint : ℚ := 7071067812 / 10000000000

private def cubic {R : Type} [Field R] (x : R) : R := x + x ^ 3 / 6

private theorem coefficient_enclosure (r : ℝ) (hr : 0 ≤ r) (hrmax : r ≤ 1 / 50) :
    |(Real.log 2 / Real.sqrt 2) * Real.sinh (Real.log 2 * r) -
      (logMidpoint : ℝ) * invSqrtMidpoint * cubic ((logMidpoint : ℝ) * r)| ≤
      3 / 20000000000 := by
  let L : ℝ := Real.log 2
  let L₀ : ℝ := logMidpoint
  let v : ℝ := (Real.sqrt 2)⁻¹
  let v₀ : ℝ := invSqrtMidpoint
  have hL : |L - L₀| ≤ 1 / 4000000000 := by
    apply abs_le.mpr
    dsimp [L, L₀, logMidpoint]
    push_cast
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hLpos : 0 ≤ L := by dsimp [L]; linarith [Real.log_two_gt_d9]
  have hLle : L ≤ 1 := by dsimp [L]; linarith [Real.log_two_lt_d9]
  have hL₀ : 0 ≤ L₀ ∧ L₀ ≤ 1 := by norm_num [L₀, logMidpoint]
  have hvpos : 0 < v := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hvsq : v ^ 2 = 1 / 2 := by
    dsimp [v]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hvlo : (7071067811 : ℝ) / 10000000000 ≤ v := by
    by_contra! h
    have hmul := mul_pos (sub_pos.mpr h) (show 0 < 7071067811 / 10000000000 + v by positivity)
    nlinarith only [hvsq, hmul]
  have hvhi : v ≤ (7071067813 : ℝ) / 10000000000 := by
    by_contra! h
    have hmul := mul_pos (sub_pos.mpr h) (show 0 < v + 7071067813 / 10000000000 by positivity)
    nlinarith only [hvsq, hmul]
  have hvle : v ≤ 1 := hvhi.trans (by norm_num)
  have hv : |v - v₀| ≤ 1 / 10000000000 := by
    apply abs_le.mpr
    dsimp [v₀, invSqrtMidpoint]
    push_cast
    constructor <;> linarith
  let x := L * r
  let x₀ := L₀ * r
  have hx : 0 ≤ x := mul_nonneg hLpos hr
  have hx₀ : 0 ≤ x₀ := mul_nonneg hL₀.1 hr
  have hxmax : x ≤ 1 / 50 := (mul_le_of_le_one_left hr hLle).trans hrmax
  have hx₀max : x₀ ≤ 1 / 50 := (mul_le_of_le_one_left hr hL₀.2).trans hrmax
  have hdelta : |x - x₀| ≤ 1 / 200000000000 := by
    dsimp [x, x₀]
    rw [← sub_mul, abs_mul, abs_of_nonneg hr]
    calc
      _ ≤ (1 / 4000000000) * (1 / 50) :=
        mul_le_mul hL hrmax hr (by norm_num)
      _ = _ := by norm_num
  have hpoly : |cubic x - cubic x₀| ≤ 1 / 100000000000 := by
    have hfactor_nonneg : 0 ≤ 1 + (x ^ 2 + x * x₀ + x₀ ^ 2) / 6 := by positivity
    have hfactor : 1 + (x ^ 2 + x * x₀ + x₀ ^ 2) / 6 ≤ 2 := by
      have hsquare := pow_le_pow_left₀ hx hxmax 2
      have hsquare₀ := pow_le_pow_left₀ hx₀ hx₀max 2
      have hcross := mul_le_mul hxmax hx₀max hx₀ (by norm_num)
      linarith
    rw [show cubic x - cubic x₀ = (x - x₀) * (1 + (x ^ 2 + x * x₀ + x₀ ^ 2) / 6) by
      unfold cubic; ring, abs_mul, abs_of_nonneg hfactor_nonneg]
    calc
      _ ≤ (1 / 200000000000) * 2 := mul_le_mul hdelta hfactor hfactor_nonneg (by norm_num)
      _ = _ := by norm_num
  have hsize : |cubic x₀| ≤ 1 / 25 := by
    unfold cubic
    rw [abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ hx₀ hx₀max 3
    norm_num at h
    linarith
  have hsinh : |Real.sinh x - cubic x| ≤ 1 / 10 ^ 10 := by
    obtain ⟨hn, hu⟩ := sinh_cubic_enclosure x hx hxmax
    simpa only [cubic, abs_of_nonneg hn] using hu
  have hshift : |Real.sinh x - cubic x₀| ≤ 11 / 100000000000 := by
    calc
      _ ≤ |Real.sinh x - cubic x| + |cubic x - cubic x₀| := abs_sub_le _ _ _
      _ ≤ _ := by norm_num at hsinh; linarith
  have hgain : |L * v - L₀ * v₀| ≤ 1 / 2500000000 := by
    rw [show L * v - L₀ * v₀ = (L - L₀) * v + L₀ * (v - v₀) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hvpos.le, abs_of_nonneg hL₀.1]
    have h₁ := mul_le_mul hL hvle hvpos.le (by norm_num : (0 : ℝ) ≤ 1 / 4000000000)
    have h₂ := mul_le_mul hL₀.2 hv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at h₁ h₂
    linarith
  change |L / Real.sqrt 2 * Real.sinh x - L₀ * v₀ * cubic x₀| ≤ _
  rw [div_eq_mul_inv]
  change |L * v * Real.sinh x - L₀ * v₀ * cubic x₀| ≤ _
  rw [show L * v * Real.sinh x - L₀ * v₀ * cubic x₀ =
    (L * v) * (Real.sinh x - cubic x₀) + (L * v - L₀ * v₀) * cubic x₀ by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg hLpos, abs_of_pos hvpos]
  have hLv : L * v ≤ 1 := (mul_le_of_le_one_left hvpos.le hLle).trans hvle
  have h₁ := mul_le_mul hLv hshift (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have h₂ := mul_le_mul hgain hsize (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2500000000)
  norm_num at h₁ h₂
  linarith

/-! The three rate coordinates use the base-four digits of the cell index. -/

private def digit (axis : Fin 3) (cell : Fin 64) : Fin 4 :=
  ⟨cell.val / 4 ^ (2 - axis.val) % 4, Nat.mod_lt _ (by decide)⟩

private def cellRateNumerator (cell : Fin 64) : ℤ :=
  let values : Fin 4 → ℤ := ![-6, -1, 1, 6]
  14592 + 2 * values (digit 0 cell) + 4 * values (digit 1 cell) + 13 * values (digit 2 cell)

/-- The weighted rate for duration fractions `2/19`, `4/19`, and `13/19`. -/
def cellRate (cell : Fin 64) : ℚ := (cellRateNumerator cell : ℚ) / 19456

private def descendingRateCells : Fin 64 → Fin 64 :=
  ![63, 47, 31, 59, 15, 55, 43, 27, 39, 23, 11, 51, 7, 35, 19, 62,
    3, 46, 30, 58, 14, 61, 54, 42, 26, 45, 38, 29, 22, 10, 57, 50,
    13, 6, 53, 41, 34, 25, 18, 37, 21, 9, 2, 49, 5, 33, 17, 60,
    1, 44, 28, 56, 12, 52, 40, 24, 36, 20, 8, 48, 4, 32, 16, 0]

private def selectedIndices : Fin 54 → Fin 64 :=
  ![1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20,
    21, 22, 23, 24, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 41,
    42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58,
    59, 60, 61, 62]

/-- The clock state whose rate determines a selected jump time. -/
def selectedCell (reading : Fin 54) : Fin 64 :=
  descendingRateCells (selectedIndices reading)

/-- The explicit 54 delays from the ordered rate jumps in the model. -/
noncomputable def selectedTime (reading : Fin 54) : ℝ :=
  Real.log 2 / (cellRate (selectedCell reading) : ℝ)

/-- First-prime response coefficients, after subtracting the calibrated background. -/
noncomputable def readings : Matrix (Fin 54) (Fin 64) ℝ :=
  fun row cell => Real.log 2 / Real.sqrt 2 *
    Real.sinh (max 0 (selectedTime row * (cellRate cell : ℝ) - Real.log 2))

private def freeCell (i : Fin 54) : Fin 64 :=
  (![5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25,
     26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
     43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
     60, 61, 62, 63] : Fin 54 → Fin 64) i

private def constraintCoefficients : Matrix (Fin 10) (Fin 64) ℤ := fun row cell =>
  if row = 0 then 1 else
    let axis : Fin 3 := ⟨((row.val - 1) / 3) % 3, Nat.mod_lt _ (by decide)⟩
    if (digit axis cell).val = (row.val - 1) % 3 + 1 then 1 else 0

/-- Total mass followed by the three nonbase levels of each coordinate marginal. -/
def margins : Matrix (Fin 10) (Fin 64) ℝ := fun row cell =>
  constraintCoefficients row cell

private def expansionCoefficient (cell : Fin 64) (i : Fin 54) : ℤ :=
  let free := freeCell i
  if cell = free then 1
  else if cell = 0 then
    (if digit 0 free = 0 then 0 else 1) + (if digit 1 free = 0 then 0 else 1) +
      (if digit 2 free = 0 then 0 else 1) - 1
  else if (digit 0 free ≠ 0 ∧ cell.val = 16 * (digit 0 free).val) ∨
    (digit 1 free ≠ 0 ∧ cell.val = 4 * (digit 1 free).val) ∨
    (digit 2 free ≠ 0 ∧ cell.val = (digit 2 free).val) then -1
  else 0

private def expanded : Matrix (Fin 64) (Fin 54) ℝ := fun cell i => expansionCoefficient cell i

set_option maxRecDepth 10000 in
private theorem expansion_free_entry : ∀ i j : Fin 54,
    expansionCoefficient (freeCell i) j = if i = j then 1 else 0 := by
  decide

private theorem expanded_at_free (x : Fin 54 → ℝ) (i : Fin 54) :
    (expanded *ᵥ x) (freeCell i) = x i := by
  simp [Matrix.mulVec, dotProduct, expanded, expansion_free_entry, Finset.sum_ite_eq]

private theorem le_norm_expanded (x : Fin 54 → ℝ) : ‖x‖ ≤ ‖expanded *ᵥ x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  rw [← expanded_at_free x i]
  exact norm_le_pi_norm (expanded *ᵥ x) (freeCell i)

private def readingScale : ℤ := 10 ^ 15

private def decoderScale : ℤ := 10 ^ 6

private def commonScale : ℤ := decoderScale * readingScale

private def residualInteger (cell input : Fin 64) : ℤ :=
  (∑ j : Fin 54, decoderInteger cell j * readingInteger j input) +
  readingScale * (∑ j : Fin 10, marginDecoderInteger cell j * constraintCoefficients j input) -
  (if cell = input then commonScale else 0)

set_option maxRecDepth 10000 in
private theorem decoder_row_bound : ∀ cell : Fin 64,
    (∑ j : Fin 54, |decoderInteger cell j|) ≤ 575000 * decoderScale := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- Each row check multiplies the integer witness by the finite augmented observation matrix.
private theorem residual_row_bound : ∀ cell : Fin 64,
    (∑ input : Fin 64, |residualInteger cell input|) ≤ 10 ^ 18 := by
  decide

private def ratio (row : Fin 54) (cell : Fin 64) : ℚ :=
  max 0 (cellRate cell / cellRate (selectedCell row) - 1)

private def rationalCoefficient (row : Fin 54) (cell : Fin 64) : ℚ :=
  logMidpoint * invSqrtMidpoint * cubic (logMidpoint * ratio row cell)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- The check covers all ordered reading-cell pairs.
private theorem ratio_upper : ∀ (row : Fin 54) (cell : Fin 64), ratio row cell ≤ 1 / 50 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- Check the rational enclosure for all 3456 coefficient entries.
private theorem rational_rounding : ∀ (row : Fin 54) (cell : Fin 64),
    0 ≤ rationalCoefficient row cell - (readingInteger row cell : ℚ) / readingScale ∧
    rationalCoefficient row cell - (readingInteger row cell : ℚ) / readingScale ≤
      1 / readingScale := by
  decide +kernel

private noncomputable def rounded : Matrix (Fin 54) (Fin 64) ℝ := fun row cell =>
  (readingInteger row cell : ℝ) / readingScale

private noncomputable def decoder : Matrix (Fin 64) (Fin 54) ℝ := fun cell row =>
  (decoderInteger cell row : ℝ) / decoderScale

private noncomputable def exactMarginDecoder : Matrix (Fin 64) (Fin 10) ℝ := fun cell row =>
  (marginDecoderInteger cell row : ℝ) / decoderScale

private theorem reading_formula (row : Fin 54) (cell : Fin 64) :
    readings row cell = (Real.log 2 / Real.sqrt 2) *
      Real.sinh (Real.log 2 * (ratio row cell : ℝ)) := by
  have ha : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold readings selectedTime ratio
  push_cast
  rw [mul_max_of_nonneg _ _ ha, mul_zero]
  rw [show Real.log 2 / (cellRate (selectedCell row) : ℝ) * (cellRate cell : ℝ) - Real.log 2 =
    Real.log 2 * ((cellRate cell : ℝ) / (cellRate (selectedCell row) : ℝ) - 1) by ring]

private theorem reading_error (row : Fin 54) (cell : Fin 64) :
    |readings row cell - rounded row cell| ≤ 1 / 6000000000 := by
  have hRatioLo : 0 ≤ (ratio row cell : ℝ) := by
    exact_mod_cast (show 0 ≤ ratio row cell from le_max_left _ _)
  have hRatioHi : (ratio row cell : ℝ) ≤ 1 / 50 := by
    have h : (ratio row cell : ℝ) ≤ ((1 / 50 : ℚ) : ℝ) := by exact_mod_cast ratio_upper row cell
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have firstBound := coefficient_enclosure (ratio row cell : ℝ) hRatioLo hRatioHi
  have hfirst : |readings row cell - (rationalCoefficient row cell : ℝ)| ≤
      3 / 20000000000 := by
    rw [reading_formula, rationalCoefficient, cubic]
    push_cast
    exact firstBound
  obtain ⟨nonneg, bound⟩ := rational_rounding row cell
  have hsecondNonneg : 0 ≤ (rationalCoefficient row cell : ℝ) - rounded row cell := by
    unfold rounded
    exact_mod_cast nonneg
  have hsecond : |(rationalCoefficient row cell : ℝ) - rounded row cell| ≤
      1 / (readingScale : ℝ) := by
    rw [abs_of_nonneg hsecondNonneg]
    unfold rounded
    exact_mod_cast bound
  calc
    _ ≤ |readings row cell - (rationalCoefficient row cell : ℝ)| +
        |(rationalCoefficient row cell : ℝ) - rounded row cell| := abs_sub_le _ _ _
    _ ≤ 3 / 20000000000 + 1 / (readingScale : ℝ) := add_le_add hfirst hsecond
    _ ≤ _ := by norm_num [readingScale]

/-- A common bound on absolute row sums bounds the matrix infinity operator norm. -/
theorem norm_of_rows {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ)
    {bound : ℝ} (hb : 0 ≤ bound) (h : ∀ i, ∑ j, |M i j| ≤ bound) : ‖M‖ ≤ bound := by
  let b : NNReal := ⟨bound, hb⟩
  change ‖M‖ ≤ (b : ℝ)
  rw [Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i hi
  apply NNReal.coe_le_coe.mp
  rw [show (b : ℝ) = bound from rfl]
  simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs] using h i

private theorem norm_reading_error : ‖readings - rounded‖ ≤ 1 / 90000000 := by
  refine norm_of_rows (readings - rounded) (by norm_num) fun row => ?_
  calc
    (∑ j : Fin 64, |(readings - rounded) row j|) ≤
        ∑ _ : Fin 64, (1 / 6000000000 : ℝ) :=
      Finset.sum_le_sum fun col _ => reading_error row col
    _ ≤ _ := by norm_num

private theorem norm_decoder : ‖decoder‖ ≤ 575000 := by
  refine norm_of_rows decoder (by norm_num) fun cell => ?_
  have hs : 0 < (decoderScale : ℝ) := by norm_num [decoderScale]
  simp only [decoder, abs_div, abs_of_pos hs, ← Finset.sum_div]
  apply (div_le_iff₀ hs).2
  exact_mod_cast decoder_row_bound cell

private theorem residual_formula (cell input : Fin 64) :
    (decoder * rounded + exactMarginDecoder * margins - (1 : Matrix (Fin 64) (Fin 64) ℝ))
        cell input =
      (residualInteger cell input : ℝ) / commonScale := by
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, Matrix.mul_apply,
    decoder, exactMarginDecoder, rounded, margins, residualInteger]
  push_cast
  have hreading : (readingScale : ℝ) ≠ 0 := by norm_num [readingScale]
  have hdecoder : (decoderScale : ℝ) ≠ 0 := by norm_num [decoderScale]
  simp only [commonScale, Int.cast_mul, add_div, sub_div]
  have hsum (g : Fin 54 → ℤ) (b : Fin 54 → ℤ) :
      ∑ j : Fin 54, (g j : ℝ) / decoderScale * ((b j : ℝ) / readingScale) =
        (∑ j : Fin 54, (g j : ℝ) * (b j : ℝ)) /
          ((decoderScale : ℝ) * readingScale) := by
    simp only [← Finset.sum_div, div_mul_div_comm]
  rw [hsum]
  split_ifs with h
  all_goals
    have hm (c : Fin 10 → ℤ) (m : Fin 10 → ℤ) :
        ∑ j : Fin 10, (c j : ℝ) / decoderScale * (m j : ℝ) =
          (∑ j : Fin 10, (c j : ℝ) * (m j : ℝ)) / decoderScale := by
      simp only [← Finset.sum_div, div_mul_eq_mul_div]
    rw [hm]
    field_simp
  all_goals simp only [mul_zero]

private theorem norm_approximate_residual :
    ‖decoder * rounded + exactMarginDecoder * margins - 1‖ ≤ 1 / 1000 := by
  refine norm_of_rows _ (by norm_num) fun cell => ?_
  have hs : 0 < (commonScale : ℝ) := by norm_num [commonScale, decoderScale, readingScale]
  simp only [residual_formula, abs_div, abs_of_pos hs, ← Finset.sum_div]
  apply (div_le_iff₀ hs).2
  have h : (∑ j : Fin 64, |(residualInteger cell j : ℝ)|) ≤ 10 ^ 18 := by
    exact_mod_cast residual_row_bound cell
  calc
    _ ≤ 10 ^ 18 := h
    _ = _ := by norm_num [commonScale, decoderScale, readingScale]

private theorem norm_true_residual :
    ‖decoder * readings + exactMarginDecoder * margins - 1‖ ≤ 1 / 100 := by
  have h : decoder * readings + exactMarginDecoder * margins - 1 =
      decoder * (readings - rounded) + (decoder * rounded + exactMarginDecoder * margins - 1) := by
    rw [Matrix.mul_sub]
    abel
  rw [h]
  calc
    _ ≤ ‖decoder * (readings - rounded)‖ +
        ‖decoder * rounded + exactMarginDecoder * margins - 1‖ := norm_add_le _ _
    _ ≤ 575000 * (1 / 90000000) + 1 / 1000 :=
      add_le_add ((Matrix.linfty_opNorm_mul _ _).trans <|
        mul_le_mul norm_decoder norm_reading_error (norm_nonneg _) (by norm_num))
        norm_approximate_residual
    _ ≤ _ := by norm_num

private theorem stable_difference (d : Fin 64 → ℝ) (hm : margins *ᵥ d = 0) :
    ‖d‖ ≤ 600000 * ‖readings *ᵥ d‖ := by
  let errorMatrix := decoder * readings + exactMarginDecoder * margins - 1
  have herror : ‖errorMatrix‖ ≤ 1 / 100 := norm_true_residual
  have hsplit : d = decoder *ᵥ (readings *ᵥ d) - errorMatrix *ᵥ d := by
    simp only [errorMatrix, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      hm, Matrix.mulVec_zero, Matrix.one_mulVec, add_zero]
    abel
  have hr : ‖errorMatrix *ᵥ d‖ ≤ (1 / 100) * ‖d‖ :=
    (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right herror (norm_nonneg _))
  have hd : ‖decoder *ᵥ (readings *ᵥ d)‖ ≤ 575000 * ‖readings *ᵥ d‖ :=
    (Matrix.linfty_opNorm_mulVec _ _).trans <|
      mul_le_mul_of_nonneg_right norm_decoder (norm_nonneg _)
  have h := (congrArg norm hsplit).le.trans
    ((norm_sub_le _ _).trans (add_le_add hd hr))
  linarith only [h, norm_nonneg (readings *ᵥ d)]

/-- The explicit schedule distinguishes two tables with the same margins at a uniform rate. -/
theorem stable_pair (p q : Fin 64 → ℝ) (hm : margins *ᵥ p = margins *ᵥ q) :
    ‖p - q‖ ≤ 600000 * ‖readings *ᵥ p - readings *ᵥ q‖ := by
  have h : margins *ᵥ (p - q) = 0 := by rw [Matrix.mulVec_sub, hm, sub_self]
  simpa only [Matrix.mulVec_sub] using stable_difference (p - q) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
-- The kernel checks the ten marginal rows against each of the 54 expansion columns.
private theorem expansion_zero_margins_integer :
    ∀ (row : Fin 10) (j : Fin 54),
      (∑ cell : Fin 64, constraintCoefficients row cell * expansionCoefficient cell j) = 0 := by
  decide

private theorem expansion_zero_margins : margins * expanded = 0 := by
  ext i j
  simp only [Matrix.mul_apply, margins, expanded, Matrix.zero_apply]
  exact_mod_cast expansion_zero_margins_integer i j

/-- Every vector of observed means has a unique fit in the affine space with the stated margins.
The fit's cellwise error is bounded by 600000 times the input's largest error. -/
theorem stable_reconstruction (p : Fin 64 → ℝ) (y : Fin 54 → ℝ) (epsilon : ℝ)
    (hy : ‖y - readings *ᵥ p‖ ≤ epsilon) :
    ∃ q : Fin 64 → ℝ, margins *ᵥ q = margins *ᵥ p ∧ readings *ᵥ q = y ∧
      ‖q - p‖ ≤ 600000 * epsilon ∧
      ∀ r : Fin 64 → ℝ, margins *ᵥ r = margins *ᵥ p → readings *ᵥ r = y → r = q := by
  let fit := (readings * expanded).mulVecLin
  have hm (x : Fin 54 → ℝ) : margins *ᵥ (expanded *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec, expansion_zero_margins, Matrix.zero_mulVec]
  have hker (x : Fin 54 → ℝ) (hx : fit x = 0) : x = 0 := by
    change (readings * expanded) *ᵥ x = 0 at hx
    rw [← Matrix.mulVec_mulVec] at hx
    have h := stable_difference (expanded *ᵥ x) (hm x)
    rw [hx, norm_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm ((le_norm_expanded _).trans h) (norm_nonneg _))
  have hinj : Function.Injective fit := LinearMap.ker_eq_bot.mp <|
    Matrix.ker_mulVecLin_eq_bot_iff.mpr hker
  obtain ⟨adjustment, hadjustment⟩ :=
    LinearMap.injective_iff_surjective.mp hinj (y - readings *ᵥ p)
  change (readings * expanded) *ᵥ adjustment = _ at hadjustment
  rw [← Matrix.mulVec_mulVec] at hadjustment
  let q := p + expanded *ᵥ adjustment
  have hqm : margins *ᵥ q = margins *ᵥ p := by
    simp only [q, Matrix.mulVec_add, hm, add_zero]
  have hqy : readings *ᵥ q = y := by
    simp only [q, Matrix.mulVec_add, hadjustment, add_sub_cancel]
  refine ⟨q, hqm, hqy, ?_, ?_⟩
  · have h := stable_pair q p hqm
    rw [hqy] at h
    exact h.trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  · intro r hrm hry
    have h := stable_pair r q (hrm.trans hqm.symm)
    rw [hry, hqy, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp <| norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

end D5.S3.Geometry.ProbabilityTransport.ThreeClockDecoder
