/- GID: D5/S3/Geometry/ProbabilityTransport/ThreeClockDecoder
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ThreeClockDecoder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quantitative fixed-margin reconstruction from explicit three-clock means. -/

module

public import D5.S3.Geometry.ProbabilityTransport.ThreeClockObservation
public import Mathlib.Analysis.Matrix.Normed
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

private theorem expansion_norm_le_of_residual {free readings cells : Type}
    [Fintype free] [Fintype readings] [Fintype cells]
    (A : Matrix readings free ℝ) (G : Matrix cells readings ℝ) (E : Matrix cells free ℝ)
    (eta : ℝ) (heta : eta < 1) (hres : ‖G * A - E‖ ≤ eta)
    (he : ∀ x : free → ℝ, ‖x‖ ≤ ‖E *ᵥ x‖)
    (x : free → ℝ) :
    ‖E *ᵥ x‖ ≤ ‖G‖ * ‖A *ᵥ x‖ / (1 - eta) := by
  have heta_nonneg : 0 ≤ eta := (norm_nonneg _).trans hres
  have hdecomp : E *ᵥ x = G *ᵥ (A *ᵥ x) - (G * A - E) *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    abel
  have hG := Matrix.linfty_opNorm_mulVec G (A *ᵥ x)
  have hres' : ‖(G * A - E) *ᵥ x‖ ≤ eta * ‖E *ᵥ x‖ :=
    (Matrix.linfty_opNorm_mulVec (G * A - E) x).trans <|
      (mul_le_mul_of_nonneg_right hres (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (he x) heta_nonneg)
  have hsum : ‖E *ᵥ x‖ ≤ ‖G‖ * ‖A *ᵥ x‖ + eta * ‖E *ᵥ x‖ := by
    calc
      ‖E *ᵥ x‖ = ‖G *ᵥ (A *ᵥ x) - (G * A - E) *ᵥ x‖ := congrArg norm hdecomp
      _ ≤ ‖G *ᵥ (A *ᵥ x)‖ + ‖(G * A - E) *ᵥ x‖ := norm_sub_le _ _
      _ ≤ ‖G‖ * ‖A *ᵥ x‖ + eta * ‖E *ᵥ x‖ := add_le_add hG hres'
  apply (le_div_iff₀ (sub_pos.mpr heta)).2
  linarith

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

private def selectedCell (reading : Fin 54) : Fin 64 :=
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

private def constraintRow (axis : Fin 3) (level : Fin 3) : Fin 10 :=
  ⟨1 + 3 * axis.val + level.val, by omega⟩

private def constraintCoefficients : Matrix (Fin 10) (Fin 64) ℤ := fun row cell =>
  if row = 0 then 1 else
    let axis : Fin 3 := ⟨((row.val - 1) / 3) % 3, Nat.mod_lt _ (by decide)⟩
    if (digit axis cell).val = (row.val - 1) % 3 + 1 then 1 else 0

/-- Total mass followed by the three nonbase levels of each coordinate marginal. -/
def margins : Matrix (Fin 10) (Fin 64) ℝ := fun row cell =>
  constraintCoefficients row cell

private def selectFree : Matrix (Fin 54) (Fin 64) ℤ := fun i cell =>
  if freeCell i = cell then 1 else 0

private def dependentCells : Matrix (Fin 64) (Fin 10) ℤ := fun cell row =>
  if cell = 0 then
    if row = 0 then 1 else -1
  else if row = 0 then 0 else
    let axis := ((row.val - 1) / 3) % 3
    let level := (row.val - 1) % 3 + 1
    if cell.val = level * 4 ^ (2 - axis) then 1 else 0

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

private def freeSelection : Matrix (Fin 54) (Fin 64) ℝ := fun i cell => selectFree i cell

private def fillDependent : Matrix (Fin 64) (Fin 10) ℝ := fun cell row => dependentCells cell row

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
-- The kernel checks the 64 by 64 integer decomposition entry by entry.
private theorem coordinate_identity_integer : ∀ cell input : Fin 64,
    (∑ i : Fin 54, expansionCoefficient cell i * selectFree i input) +
      (∑ row : Fin 10, dependentCells cell row * constraintCoefficients row input) =
      if cell = input then 1 else 0 := by
  decide

private theorem coordinate_identity : expanded * freeSelection + fillDependent * margins = 1 := by
  ext cell input
  have h := coordinate_identity_integer cell input
  simp only [Matrix.add_apply, Matrix.mul_apply, expanded, freeSelection, fillDependent,
    margins, Matrix.one_apply]
  exact_mod_cast h

private theorem expand_free (x : Fin 64 → ℝ) (hx : margins *ᵥ x = 0) :
    expanded *ᵥ (freeSelection *ᵥ x) = x := by
  have h := congrArg (fun M : Matrix (Fin 64) (Fin 64) ℝ => M *ᵥ x) coordinate_identity
  simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, add_zero,
    Matrix.one_mulVec] using h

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

end D5.S3.Geometry.ProbabilityTransport.ThreeClockDecoder
