/- GID: D5/S3/StatisticalMechanics/HiddenExcursionDissipation
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/HiddenExcursionDissipation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A hidden cycle gives an exact dissipation range at fixed observation and activity. -/

import D5.S3.StatisticalMechanics.CrossCorrelationActivityBoundRefutation
import D5.S3.StatisticalMechanics.MarkovMpembaTripletRefutation
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hidden dissipation at fixed projected dynamics and stationary activity

Fiusa et al., arXiv:2611.37763v1, Eqs. (2), (6), and (7), study excursion
count and duration data and give a lower estimator of the stationary entropy
production rate. Here a bidirected coarse triangle has states 0, 1, and 2,
and coarse state 1 is split into the microscopic triangle 1, 2, and 3.
Microscopic states 0 and 4 are the singleton fibers. Matrix entries use
the destination first, as in the paper and the imported flux definition.

The exact dynamical statements concern generators, their powers, and
matrix exponentials applied to arbitrary initial columns. In the usual
finite-state Markov jump process interpretation, this is strong lumpability.
Each next projected state, conditional on any microscopic state, has a
transition law depending only on the current projected state. The Markov
property then gives identical projected finite-dimensional laws for matching
initial projections. The càdlàg projected path law follows from those laws.

For the excursion interpretation take visible set {0} and count +1 on
0 → 1, −1 on 1 → 0, and zero on other coarse edges. The excursions
0 → 1 → 2 → 0 and 0 → 2 → 1 → 0 have positive probability and yield
+1 and −1, respectively. Their jumps have positive coarse rates, as
recorded by `coarse_cycle_rate_products`. This count and the duration of
every excursion are functions of the projected path. The count gives
zero weight to internal jumps of the microscopic triangle. The path-space
and excursion interpretations use the standard finite-state process semantics.
-/

set_option autoImplicit false

namespace D5.S3.StatisticalMechanics.HiddenExcursionDissipation

open scoped BigOperators Matrix Matrix.Norms.Operator
open D5.S3.StatisticalMechanics.CrossCorrelationActivityBoundRefutation
  (IsStationaryNetwork flux activity entropyRate)
open D5.S3.StatisticalMechanics.MarkovMpembaTripletRefutation (generator)
open D5.S3.TotalVariation.CycleSingleCutMinimax (push)

noncomputable section

/-- Clockwise and counterclockwise rates on the coarse triangle. -/
def coarseRates (c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, d, c;
     c, 0, d;
     d, c, 0]

/-- Cross-fiber rates are split uniformly over the destination fiber.
The clockwise microscopic cycle is 1 → 2 → 3 → 1. -/
def liftedRates (c d a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0,     d, d, d, c;
     c / 3, 0, b, a, d / 3;
     c / 3, a, 0, b, d / 3;
     c / 3, b, a, 0, d / 3;
     d,     c, c, c, 0]

def coarseMass (_ : Fin 3) : ℝ := 1 / 3

def liftedMass : Fin 5 → ℝ := ![1 / 3, 1 / 9, 1 / 9, 1 / 9, 1 / 3]

def observe : Fin 5 → Fin 3 := ![0, 1, 1, 1, 2]

/-- The incidence matrix pushes microscopic probability columns forward. -/
def projection : Matrix (Fin 3) (Fin 5) ℝ :=
  fun i j => if observe j = i then 1 else 0

private theorem projection_mulVec (p : Fin 5 → ℝ) :
    projection *ᵥ p = push observe p := by
  funext i
  rw [Matrix.mulVec, dotProduct, push]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : observe j = i <;> simp [projection, h]

private theorem stationary_pushforward : projection *ᵥ liftedMass = coarseMass := by
  funext i
  rw [projection_mulVec]
  fin_cases i <;>
    norm_num [push, observe, liftedMass, coarseMass, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

private theorem coarse_offDiagonal_pos {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (i j : Fin 3) (hij : i ≠ j) : 0 < coarseRates c d i j := by
  fin_cases i <;> fin_cases j <;> try { exact (hij rfl).elim } <;>
    norm_num [coarseRates, hc, hd, Matrix.cons_val_two]

private theorem lifted_offDiagonal_pos {c d a b : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (i j : Fin 5) (hij : i ≠ j) : 0 < liftedRates c d a b i j := by
  fin_cases i <;> fin_cases j <;> try { exact (hij rfl).elim } <;>
    norm_num [liftedRates, hc, hd, ha, hb, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]

private theorem coarse_cycle_rate_products {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    0 < coarseRates c d 1 0 * coarseRates c d 2 1 * coarseRates c d 0 2 ∧
    0 < coarseRates c d 2 0 * coarseRates c d 1 2 * coarseRates c d 0 1 := by
  change 0 < c * c * c ∧ 0 < d * d * d
  exact ⟨by positivity, by positivity⟩

private theorem coarse_diag (c d : ℝ) (i : Fin 3) : coarseRates c d i i = 0 := by
  fin_cases i <;> rfl

private theorem lifted_diag (c d a b : ℝ) (i : Fin 5) : liftedRates c d a b i i = 0 := by
  fin_cases i <;> rfl

private theorem rate_conditions {N : ℕ} (w : Matrix (Fin N) (Fin N) ℝ)
    (hdiag : ∀ i, w i i = 0) (hpos : ∀ i j, i ≠ j → 0 < w i j) :
    (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j ≠ 0 ↔ w j i ≠ 0) := by
  constructor
  · intro i j
    by_cases h : i = j
    · subst j
      simp [hdiag]
    · exact (hpos i j h).le
  · intro i j
    by_cases h : i = j
    · subst j
      rfl
    · exact iff_of_true (hpos i j h).ne' (hpos j i (Ne.symm h)).ne'

private theorem lifted_stationary {c d a b : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    IsStationaryNetwork (liftedRates c d a b) liftedMass := by
  obtain ⟨hnonneg, hreverse⟩ := rate_conditions (liftedRates c d a b)
    (lifted_diag c d a b) (lifted_offDiagonal_pos hc hd ha hb)
  refine ⟨hnonneg, hreverse, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;>
      norm_num [liftedMass, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  · norm_num [liftedMass, Fin.sum_univ_succ, Fin.sum_univ_zero]
  · intro i
    fin_cases i <;>
      norm_num [liftedRates, liftedMass, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

private theorem generator_eq {N : ℕ} (w : Matrix (Fin N) (Fin N) ℝ)
    (hdiag : ∀ i, w i i = 0) :
    generator w = w - Matrix.diagonal (fun j => ∑ i, w i j) := by
  have hsum (j : Fin N) : (∑ i, if i = j then 0 else w i j) = ∑ i, w i j := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i = j
    · subst i
      simp [hdiag]
    · simp [h]
  ext i j
  by_cases h : i = j
  · subst i
    simp [generator, hsum, hdiag]
  · simp [generator, h]

/-- The projection intertwines the generators with no restriction on the
initial microscopic law. The equality itself is algebraic in the four rates. -/
private theorem generator_intertwining (c d a b : ℝ) :
    projection * generator (liftedRates c d a b) =
      generator (coarseRates c d) * projection := by
  rw [generator_eq _ (lifted_diag c d a b), generator_eq _ (coarse_diag c d)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply, projection, observe,
      coarseRates, liftedRates, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

private theorem matrix_pow_intertwining {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : Matrix m n ℝ) (G : Matrix n n ℝ) (K : Matrix m m ℝ)
    (h : P * G = K * P) (k : ℕ) :
    P * G ^ k = K ^ k * P := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    calc
      P * G ^ (k + 1) = (P * G ^ k) * G := by rw [pow_succ, Matrix.mul_assoc]
      _ = K ^ k * (P * G) := by rw [ih, Matrix.mul_assoc]
      _ = K ^ (k + 1) * P := by rw [h, pow_succ, Matrix.mul_assoc]

private theorem exp_intertwining {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (P : Matrix m n ℝ) (G : Matrix n n ℝ) (K : Matrix m m ℝ)
    (h : P * G = K * P) :
    P * NormedSpace.exp G = NormedSpace.exp K * P := by
  have hLeft : Continuous (fun A : Matrix n n ℝ => P * A) :=
    continuous_const.matrix_mul continuous_id
  have hRight : Continuous (fun A : Matrix m m ℝ => A * P) :=
    continuous_id.matrix_mul continuous_const
  have hG := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) G).map
    (mulLeftLinearMap n ℝ P).toAddMonoidHom hLeft
  have hK := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) K).map
    (mulRightLinearMap m ℝ P).toAddMonoidHom hRight
  change HasSum (fun k : ℕ => P * ((k.factorial : ℝ)⁻¹ • G ^ k))
    (P * NormedSpace.exp G) at hG
  change HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • K ^ k) * P)
    (NormedSpace.exp K * P) at hK
  have hterm :
      (fun k : ℕ => P * ((k.factorial : ℝ)⁻¹ • G ^ k)) =
        (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • K ^ k) * P) := by
    funext k
    rw [Matrix.mul_smul, Matrix.smul_mul, matrix_pow_intertwining P G K h k]
  rw [hterm] at hG
  exact hG.unique hK

/-- For nonnegative time these are the transition matrices of the two
finite-state chains with positive rates. The matrix identity holds for all real time. -/
private theorem semigroup_intertwining (c d a b t : ℝ) :
    projection * NormedSpace.exp (t • generator (liftedRates c d a b)) =
      NormedSpace.exp (t • generator (coarseRates c d)) * projection := by
  apply exp_intertwining
  rw [Matrix.mul_smul, Matrix.smul_mul, generator_intertwining]

private theorem flux_of_zero_diag {N : ℕ} (w : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (hdiag : ∀ i, w i i = 0) (i j : Fin N) :
    flux w p i j = w i j * p j := by
  by_cases h : i = j
  · subst j
    simp [flux, hdiag]
  · simp [flux, h]

private def coarseFlux (c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,     d / 3, c / 3;
     c / 3, 0,     d / 3;
     d / 3, c / 3, 0]

private def liftedFlux (c d a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0,     d / 9, d / 9, d / 9, c / 3;
     c / 9, 0,     b / 9, a / 9, d / 9;
     c / 9, a / 9, 0,     b / 9, d / 9;
     c / 9, b / 9, a / 9, 0,     d / 9;
     d / 3, c / 9, c / 9, c / 9, 0]

private theorem coarse_flux_eq (c d : ℝ) (i j : Fin 3) :
    flux (coarseRates c d) coarseMass i j = coarseFlux c d i j := by
  rw [flux_of_zero_diag _ _ (coarse_diag c d)]
  fin_cases i <;> fin_cases j <;>
    norm_num [coarseRates, coarseMass, coarseFlux, Matrix.cons_val_two] <;> ring

private theorem lifted_flux_eq (c d a b : ℝ) (i j : Fin 5) :
    flux (liftedRates c d a b) liftedMass i j = liftedFlux c d a b i j := by
  rw [flux_of_zero_diag _ _ (lifted_diag c d a b)]
  fin_cases i <;> fin_cases j <;>
    norm_num [liftedRates, liftedMass, liftedFlux, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four] <;> ring

private theorem coarse_activity (c d : ℝ) : activity (coarseRates c d) coarseMass = c + d := by
  unfold activity
  simp_rw [coarse_flux_eq]
  norm_num [coarseFlux, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> ring

private theorem lifted_activity (c d a b : ℝ) :
    activity (liftedRates c d a b) liftedMass =
      activity (coarseRates c d) coarseMass + (a + b) / 3 := by
  rw [coarse_activity]
  unfold activity
  simp_rw [lifted_flux_eq]
  norm_num [liftedFlux, Fin.sum_univ_succ, Fin.sum_univ_zero] <;> ring

private def entropyTerm (x y : ℝ) : ℝ := if 0 < x then x * Real.log (x / y) else 0

private theorem entropyTerm_zero (y : ℝ) : entropyTerm 0 y = 0 := by simp [entropyTerm]

private theorem entropyTerm_scaled {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (s : ℝ) (hs : 0 < s) :
    entropyTerm (x / s) (y / s) = x / s * Real.log (x / y) := by
  have hratio : (x / s) / (y / s) = x / y := by
    field_simp [ne_of_gt hs, ne_of_gt hy] <;> ring
  simp [entropyTerm, div_pos hx hs, hratio]

private theorem reverse_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (y / x) = -Real.log (x / y) := by
  rw [Real.log_div (ne_of_gt hy) (ne_of_gt hx), Real.log_div (ne_of_gt hx) (ne_of_gt hy)]
  ring

private theorem coarse_entropy {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    entropyRate (coarseRates c d) coarseMass = (c - d) * Real.log (c / d) := by
  change (∑ i : Fin 3, ∑ j : Fin 3,
    entropyTerm (flux (coarseRates c d) coarseMass i j)
      (flux (coarseRates c d) coarseMass j i)) = _
  simp_rw [coarse_flux_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, coarseFlux, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, entropyTerm_zero,
    entropyTerm_scaled hc hd 3 (by norm_num), entropyTerm_scaled hd hc 3 (by norm_num),
    reverse_log hc hd]
  ring

private theorem lifted_entropy {c d a b : ℝ}
    (hc : 0 < c) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    entropyRate (liftedRates c d a b) liftedMass =
      entropyRate (coarseRates c d) coarseMass + (a - b) / 3 * Real.log (a / b) := by
  rw [coarse_entropy hc hd]
  change (∑ i : Fin 5, ∑ j : Fin 5,
    entropyTerm (flux (liftedRates c d a b) liftedMass i j)
      (flux (liftedRates c d a b) liftedMass j i)) = _
  simp_rw [lifted_flux_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, liftedFlux, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, entropyTerm_zero,
    entropyTerm_scaled hc hd 3 (by norm_num), entropyTerm_scaled hd hc 3 (by norm_num),
    entropyTerm_scaled hc hd 9 (by norm_num), entropyTerm_scaled hd hc 9 (by norm_num),
    entropyTerm_scaled ha hb 9 (by norm_num), entropyTerm_scaled hb ha 9 (by norm_num),
    reverse_log hc hd, reverse_log ha hb]
  ring

/-- A logarithmic rate-ratio parameter at fixed hidden exit rate κ. -/
def reverseRate (κ θ : ℝ) : ℝ := κ / (1 + Real.exp θ)

def forwardRate (κ θ : ℝ) : ℝ := κ - reverseRate κ θ

private theorem hidden_exit_budget (κ θ : ℝ) :
    forwardRate κ θ + reverseRate κ θ = κ := by
  unfold forwardRate
  ring

def familyRates (c d κ θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  liftedRates c d (forwardRate κ θ) (reverseRate κ θ)

private theorem reverse_pos {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) : 0 < reverseRate κ θ := by
  exact div_pos hκ (by positivity)

private theorem forward_eq (κ θ : ℝ) :
    forwardRate κ θ = κ * Real.exp θ / (1 + Real.exp θ) := by
  have hden : 0 < 1 + Real.exp θ := by positivity
  unfold forwardRate reverseRate
  field_simp [ne_of_gt hden] <;> ring

private theorem forward_pos {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) : 0 < forwardRate κ θ := by
  rw [forward_eq]
  positivity

private theorem rate_ratio {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) :
    forwardRate κ θ / reverseRate κ θ = Real.exp θ := by
  apply (div_eq_iff (ne_of_gt (reverse_pos hκ θ))).2
  rw [forward_eq]
  unfold reverseRate
  ring

/-- The log of the product of the three clockwise to counterclockwise
rate ratios equals three times the freely varying parameter. -/
private theorem hidden_cycle_affinity {c d κ : ℝ} (hκ : 0 < κ) (θ : ℝ) :
    Real.log ((familyRates c d κ θ 2 1 / familyRates c d κ θ 1 2) *
      (familyRates c d κ θ 3 2 / familyRates c d κ θ 2 3) *
      (familyRates c d κ θ 1 3 / familyRates c d κ θ 3 1)) = 3 * θ := by
  let r : ℝ := forwardRate κ θ / reverseRate κ θ
  change Real.log (r * r * r) = _
  rw [show r * r * r = r ^ 3 by ring, show r = Real.exp θ from rate_ratio hκ θ,
    Real.log_pow, Real.log_exp] <;> norm_num

def hiddenExcess (κ θ : ℝ) : ℝ := (κ - 2 * reverseRate κ θ) / 3 * θ

private theorem family_entropy {c d κ : ℝ} (hc : 0 < c) (hd : 0 < d) (hκ : 0 < κ) (θ : ℝ) :
    entropyRate (familyRates c d κ θ) liftedMass =
      entropyRate (coarseRates c d) coarseMass + hiddenExcess κ θ := by
  unfold familyRates
  rw [lifted_entropy hc hd (forward_pos hκ θ) (reverse_pos hκ θ), rate_ratio hκ θ,
    Real.log_exp]
  unfold hiddenExcess forwardRate
  ring

private theorem continuous_hiddenExcess (κ : ℝ) : Continuous (hiddenExcess κ) := by
  have hrev : Continuous (reverseRate κ) := by
    unfold reverseRate
    exact continuous_const.div (continuous_const.add Real.continuous_exp)
      (fun θ => ne_of_gt (show 0 < 1 + Real.exp θ by positivity))
  unfold hiddenExcess
  exact ((continuous_const.sub (continuous_const.mul hrev)).div_const 3).mul continuous_id

private theorem hiddenExcess_nonneg {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 ≤ θ) :
    0 ≤ hiddenExcess κ θ := by
  have hExp : 1 ≤ Real.exp θ := by linarith [Real.add_one_le_exp θ]
  have hrev : reverseRate κ θ ≤ κ / 2 := by
    unfold reverseRate
    apply (div_le_iff₀ (show 0 < 1 + Real.exp θ by positivity)).2
    nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hExp)]
  unfold hiddenExcess
  exact mul_nonneg (div_nonneg (by linarith) (by norm_num)) hθ

private theorem hiddenExcess_lower {κ θ : ℝ} (hκ : 0 < κ) (hθ : 2 ≤ θ) :
    κ / 6 * θ ≤ hiddenExcess κ θ := by
  have hExp : 3 ≤ Real.exp θ := by linarith [Real.add_one_le_exp θ]
  have hrev : reverseRate κ θ ≤ κ / 4 := by
    unfold reverseRate
    apply (div_le_iff₀ (show 0 < 1 + Real.exp θ by positivity)).2
    nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hExp)]
  unfold hiddenExcess
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

private theorem hiddenExcess_attains {κ y : ℝ} (hκ : 0 < κ) (hy : 0 ≤ y) :
    ∃ θ : ℝ, 0 ≤ θ ∧ hiddenExcess κ θ = y := by
  let T : ℝ := 2 + 6 * y / κ
  have hT : 2 ≤ T := by
    change 2 ≤ 2 + 6 * y / κ
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hy) hκ.le]
  have h0 : hiddenExcess κ 0 = 0 := by simp [hiddenExcess]
  have hbudget : κ / 6 * T = κ / 3 + y := by
    dsimp [T]
    field_simp [ne_of_gt hκ] <;> ring
  have hyT : y ≤ hiddenExcess κ T := by
    calc
      y ≤ κ / 3 + y := by linarith
      _ = κ / 6 * T := hbudget.symm
      _ ≤ hiddenExcess κ T := hiddenExcess_lower hκ hT
  have hyInterval : y ∈ Set.Icc (hiddenExcess κ 0) (hiddenExcess κ T) :=
    ⟨by rw [h0]; exact hy, hyT⟩
  obtain ⟨θ, hθ, heq⟩ := intermediate_value_Icc (by linarith : 0 ≤ T)
    (continuous_hiddenExcess κ).continuousOn hyInterval
  exact ⟨θ, hθ.1, heq⟩

/-- The entropy-production rates of this family fill exactly the half-line
starting at the coarse entropy-production rate. -/
private theorem entropy_range {c d κ : ℝ} (hc : 0 < c) (hd : 0 < d) (hκ : 0 < κ) :
    (fun θ => entropyRate (familyRates c d κ θ) liftedMass) '' Set.Ici (0 : ℝ) =
      Set.Ici (entropyRate (coarseRates c d) coarseMass) := by
  ext σ
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    change entropyRate (coarseRates c d) coarseMass ≤ entropyRate (familyRates c d κ θ) liftedMass
    rw [family_entropy hc hd hκ]
    exact le_add_of_nonneg_right (hiddenExcess_nonneg hκ hθ)
  · intro hσ
    have hgap : 0 ≤ σ - entropyRate (coarseRates c d) coarseMass := sub_nonneg.mpr hσ
    obtain ⟨θ, hθ, heq⟩ := hiddenExcess_attains hκ hgap
    refine ⟨θ, hθ, ?_⟩
    change entropyRate (familyRates c d κ θ) liftedMass = σ
    rw [family_entropy hc hd hκ, heq]
    ring

/-- The same family has positive rates in both directions, a fixed
stationary microscopic activity, a common projected semigroup, and the exact
half-line of finite entropy-production rates. -/
theorem fixed_observer_and_activity {c d κ : ℝ} (hc : 0 < c) (hd : 0 < d) (hκ : 0 < κ) :
    projection *ᵥ liftedMass = coarseMass ∧
    (∀ θ : ℝ, 0 ≤ θ →
      IsStationaryNetwork (familyRates c d κ θ) liftedMass ∧
      activity (familyRates c d κ θ) liftedMass = c + d + κ / 3 ∧
      Real.log ((familyRates c d κ θ 2 1 / familyRates c d κ θ 1 2) *
        (familyRates c d κ θ 3 2 / familyRates c d κ θ 2 3) *
        (familyRates c d κ θ 1 3 / familyRates c d κ θ 3 1)) = 3 * θ ∧
      (∀ t : ℝ, projection * NormedSpace.exp (t • generator (familyRates c d κ θ)) =
        NormedSpace.exp (t • generator (coarseRates c d)) * projection)) ∧
    (fun θ => entropyRate (familyRates c d κ θ) liftedMass) '' Set.Ici (0 : ℝ) =
      Set.Ici (entropyRate (coarseRates c d) coarseMass) := by
  refine ⟨stationary_pushforward, ?_, entropy_range hc hd hκ⟩
  intro θ _
  refine ⟨lifted_stationary hc hd (forward_pos hκ θ) (reverse_pos hκ θ), ?_,
    hidden_cycle_affinity hκ θ, ?_⟩
  · unfold familyRates
    rw [lifted_activity, coarse_activity, hidden_exit_budget]
  · intro t
    exact semigroup_intertwining c d (forwardRate κ θ) (reverseRate κ θ) t

end

end D5.S3.StatisticalMechanics.HiddenExcursionDissipation
