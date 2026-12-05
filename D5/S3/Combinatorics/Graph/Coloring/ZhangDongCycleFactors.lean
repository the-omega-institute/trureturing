/- GID: D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalized cycle midpoint estimates and a uniform obstruction for long even cycles. -/

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas

namespace D5.S3.Combinatorics.Graph.Coloring.ZhangDongCycleFactors

open Polynomial

noncomputable section

/-- The edge-attachment factor of a cycle of length `a + 1` in the variable `y = x - 1`.
The recurrence performs polynomial cancellation of `y + 1`. -/
def cycleFactor : ℕ → ℝ[X]
  | 0 => 0
  | a + 1 => X ^ a - cycleFactor a

private theorem factor_mul (a : ℕ) (y : ℝ) :
    (y + 1) * (cycleFactor a).eval y = y ^ a - (-1 : ℝ) ^ a := by
  induction a with
  | zero => simp [cycleFactor]
  | succ a ih =>
    simp only [cycleFactor, eval_sub, eval_pow, eval_X, pow_succ]
    linear_combination -ih

/-- Away from the canceled root, the normalized factor is the explicit quotient. -/
theorem cycleFactor_eval (a : ℕ) {y : ℝ} (hy : y ≠ -1) :
    (cycleFactor a).eval y = (y ^ a - (-1 : ℝ) ^ a) / (y + 1) :=
  (eq_div_iff (by intro h; apply hy; linarith)).2 (by rw [mul_comm]; exact factor_mul a y)

private theorem factor_even (a : ℕ) (ha : Even a) {y : ℝ} (hy : y ≠ -1) :
    (cycleFactor a).eval y = (y ^ a - 1) / (y + 1) := by
  rw [cycleFactor_eval a hy, ha.neg_one_pow]

private theorem factor_odd (a : ℕ) (ha : Odd a) {y : ℝ} (hy : y ≠ -1) :
    (cycleFactor a).eval y = (y ^ a + 1) / (y + 1) := by
  rw [cycleFactor_eval a hy, ha.neg_one_pow, sub_neg_eq_add]

private theorem square_factor (y : ℝ) :
    (cycleFactor 3).eval y = y ^ 2 - y + 1 := by
  simp [cycleFactor]
  ring

private theorem mul_midpoint {a b c d e f : ℝ} (hleft : a * c ≤ b ^ 2) (hright : d * f ≤ e ^ 2) (hdf : 0 ≤ d * f) :
    (a * d) * (c * f) ≤ (b * e) ^ 2 := by
  calc
    (a * d) * (c * f) = (a * c) * (d * f) := by ring
    _ ≤ b ^ 2 * e ^ 2 := mul_le_mul hleft hright hdf (sq_nonneg _)
    _ = (b * e) ^ 2 := by ring

private theorem mul_midpoint_strict {a b c d e f : ℝ} (hdf : 0 ≤ d * f)
    (hleft : a * c ≤ b ^ 2) (hright : d * f < e ^ 2) (hb : 0 < b ^ 2) :
    (a * d) * (c * f) < (b * e) ^ 2 := by
  calc
    (a * d) * (c * f) = (a * c) * (d * f) := by ring
    _ ≤ b ^ 2 * (d * f) := mul_le_mul_of_nonneg_right hleft hdf
    _ < b ^ 2 * e ^ 2 := mul_lt_mul_of_pos_left hright hb
    _ = (b * e) ^ 2 := by ring

private theorem linear_fraction_midpoint {y : ℝ} (hy : 2 ≤ y) :
    ((y - 1) / y) * ((y + 1) / (y + 2)) < (y / (y + 1)) ^ 2 := by
  have h0 : 0 < y := by linarith
  have h1 : 0 < y + 1 := by linarith
  have h2 : 0 < y + 2 := by linarith
  rw [div_mul_div_comm, div_pow, div_lt_div_iff₀ (mul_pos h0 h2) (pow_pos h1 _)]
  nlinarith

private theorem factor_split (a : ℕ) (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    (cycleFactor a).eval y =
      (y ^ (a - 1) * (1 - (-1 : ℝ) ^ a * (y ^ a)⁻¹)) * (y / (y + 1)) := by
  rw [cycleFactor_eval a (by linarith)]
  have hpow : y ^ a = y ^ (a - 1) * y := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  have hy1 : y + 1 ≠ 0 := by linarith
  field_simp [hy.ne', hy1]
  rw [hpow]
  ring

private theorem power_midpoint (n : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    (y - 1) ^ n * (y + 1) ^ n ≤ (y ^ n) ^ 2 := by
  rw [← mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith) _

private theorem minus_correction_midpoint (a : ℕ) {y : ℝ} (hy : 2 ≤ y) :
    (1 - ((y - 1) ^ a)⁻¹) * (1 - ((y + 1) ^ a)⁻¹) ≤ (1 - (y ^ a)⁻¹) ^ 2 := by
  have hleft : 0 < y - 1 := by linarith
  have hp : 0 < (y - 1) ^ a * (y + 1) ^ a := by positivity
  have hq : 0 < (y ^ a) ^ 2 := by positivity
  have hi := (inv_le_inv₀ hq hp).2 (power_midpoint a hy)
  rw [mul_inv, ← inv_pow] at hi
  have hsum : 2 * (y ^ a)⁻¹ ≤ ((y - 1) ^ a)⁻¹ + ((y + 1) ^ a)⁻¹ := by
    have hs := sq_nonneg (((y - 1) ^ a)⁻¹ - ((y + 1) ^ a)⁻¹)
    have ht : 0 ≤ ((y - 1) ^ a)⁻¹ + ((y + 1) ^ a)⁻¹ := by positivity
    have hv : 0 ≤ (y ^ a)⁻¹ := by positivity
    nlinarith
  have hminus : 0 ≤ 1 - (y ^ a)⁻¹ := by
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have hshift : 0 ≤ 2 - ((y - 1) ^ a)⁻¹ - ((y + 1) ^ a)⁻¹ := by
    have hl : ((y - 1) ^ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have hr : ((y + 1) ^ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith
  have hs := sq_nonneg (((y - 1) ^ a)⁻¹ - ((y + 1) ^ a)⁻¹)
  have hmul := mul_nonneg (show 0 ≤ ((y - 1) ^ a)⁻¹ + ((y + 1) ^ a)⁻¹ -
    2 * (y ^ a)⁻¹ by linarith)
    (show 0 ≤ 4 - ((y - 1) ^ a)⁻¹ - ((y + 1) ^ a)⁻¹ - 2 * (y ^ a)⁻¹ by linarith)
  nlinarith

private theorem plus_power_midpoint (a : ℕ) (ha : 5 ≤ a) {y : ℝ} (hy : 2 ≤ y) :
    ((y - 1) ^ (a - 1) * (1 + ((y - 1) ^ a)⁻¹)) *
        ((y + 1) ^ (a - 1) * (1 + ((y + 1) ^ a)⁻¹)) ≤
      (y ^ (a - 1) * (1 + (y ^ a)⁻¹)) ^ 2 := by
  let d : ℝ := (y - 1) * (y + 1)
  have hd : 3 ≤ d := by dsimp [d]; nlinarith
  have hdpos : 0 < d := by linarith
  have hleft : 1 ≤ y - 1 := by linarith
  have hright : 3 ≤ y + 1 := by linarith
  have hn : a - 1 + 1 = a := by omega
  have hl : d * ((y - 1) ^ a)⁻¹ ≤ 3 := by
    have hp : y - 1 ≤ (y - 1) ^ (a - 1) := by
      simpa using pow_le_pow_right₀ hleft (show 1 ≤ a - 1 by omega)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [← hn, pow_succ]
    change (y - 1) * (y + 1) ≤ 3 * ((y - 1) ^ (a - 1) * (y - 1))
    calc
      _ ≤ (y - 1) * (3 * (y - 1)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := by
        rw [show (y - 1) * (3 * (y - 1)) = 3 * ((y - 1) * (y - 1)) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by linarith)) (by norm_num)
  have hr : d * ((y + 1) ^ a)⁻¹ ≤ 1 / 27 := by
    have hp : (y + 1) ^ 2 * 27 ≤ (y + 1) ^ a := by
      calc
        (y + 1) ^ 2 * 27 ≤ (y + 1) ^ 2 * (y + 1) ^ 3 := by
          gcongr
          have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (3 : ℝ)) hright 3
          norm_num at h ⊢
          exact h
        _ = (y + 1) ^ 5 := by rw [← pow_add]
        _ ≤ _ := pow_le_pow_right₀ (by linarith) ha
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    dsimp [d]
    nlinarith
  have hboth : d * (d ^ a)⁻¹ ≤ 1 / 81 := by
    have hp : 81 ≤ d ^ (a - 1) := by
      calc
        81 = (3 : ℝ) ^ 4 := by norm_num
        _ ≤ d ^ 4 := pow_le_pow_left₀ (by norm_num) hd _
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hdpos _), ← hn, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hp hdpos.le]
  have hcast : (4 : ℝ) ≤ (↑(a - 1) : ℝ) := by exact_mod_cast (show 4 ≤ a - 1 by omega)
  have hcorr : (1 + ((y - 1) ^ a)⁻¹) * (1 + ((y + 1) ^ a)⁻¹) ≤
      1 + (↑(a - 1) : ℝ) * d⁻¹ := by
    have hcross : ((y - 1) ^ a)⁻¹ * ((y + 1) ^ a)⁻¹ = (d ^ a)⁻¹ := by
      rw [← mul_inv, ← mul_pow]
    apply le_of_mul_le_mul_left _ hdpos
    calc
      d * ((1 + ((y - 1) ^ a)⁻¹) * (1 + ((y + 1) ^ a)⁻¹)) =
          d + d * ((y - 1) ^ a)⁻¹ + d * ((y + 1) ^ a)⁻¹ +
          d * (((y - 1) ^ a)⁻¹ * ((y + 1) ^ a)⁻¹) := by ring
      _ ≤ d + (↑(a - 1) : ℝ) := by rw [hcross]; linarith
      _ = _ := by
        rw [mul_add, mul_one, ← mul_assoc, mul_comm d, mul_assoc, mul_inv_cancel₀ hdpos.ne', mul_one]
  have hbern : 1 + (↑(a - 1) : ℝ) * d⁻¹ ≤ (1 + d⁻¹) ^ (a - 1) :=
    one_add_le_pow_of_two_add_nonneg (by positivity) _
  have hd_equation : d * (1 + d⁻¹) = y ^ 2 := by
    rw [mul_add, mul_one, mul_inv_cancel₀ hdpos.ne']
    dsimp [d]
    ring
  calc
    _ = d ^ (a - 1) * ((1 + ((y - 1) ^ a)⁻¹) * (1 + ((y + 1) ^ a)⁻¹)) := by
      dsimp [d]
      rw [mul_pow]
      ring
    _ ≤ d ^ (a - 1) * (1 + d⁻¹) ^ (a - 1) :=
      mul_le_mul_of_nonneg_left (hcorr.trans hbern) (by positivity)
    _ = (y ^ (a - 1)) ^ 2 := by rw [← mul_pow, hd_equation, ← pow_mul, mul_comm 2, pow_mul]
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

/-- Every cycle factor for a piece of length at least four has a strict midpoint
inequality at real centers `y ≥ 2` in the shifted variable. -/
theorem cycleFactor_midpoint {a : ℕ} (ha : 3 ≤ a) {y : ℝ} (hy : 2 ≤ y) :
    (cycleFactor a).eval (y - 1) * (cycleFactor a).eval (y + 1) <
      (cycleFactor a).eval y ^ 2 := by
  by_cases h3 : a = 3
  · subst a
    simp only [square_factor]
    nlinarith [mul_nonneg (show 0 ≤ y - 2 by linarith) (show 0 ≤ y by linarith)]
  have hy₀ : 0 < y - 1 := by linarith
  have hy₁ : 0 < y := by linarith
  have hy₂ : 0 < y + 1 := by linarith
  have ha₀ : 0 < a := by omega
  rw [factor_split a ha₀ hy₀, factor_split a ha₀ hy₁, factor_split a ha₀ hy₂]
  rcases Nat.even_or_odd a with he | ho
  · simp only [he.neg_one_pow, one_mul]
    apply mul_midpoint_strict (by positivity)
    · apply mul_midpoint (power_midpoint _ hy) (minus_correction_midpoint a hy)
      apply mul_nonneg <;> exact sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
    · simpa only [sub_add_cancel, add_assoc, one_add_one_eq_two] using linear_fraction_midpoint hy
    · have hp : 1 < y ^ a := one_lt_pow₀ (by linarith) ha₀.ne'
      have hi : (y ^ a)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
      exact pow_pos (mul_pos (pow_pos hy₁ _) (sub_pos.mpr hi)) _
  · simp only [ho.neg_one_pow, neg_one_mul, sub_neg_eq_add]
    apply mul_midpoint_strict (by positivity) (plus_power_midpoint a (by
      obtain ⟨k, hk⟩ := ho
      omega) hy)
    · simpa only [sub_add_cancel, add_assoc, one_add_one_eq_two] using linear_fraction_midpoint hy
    · positivity

/-- At the common rational witness, a long even cycle outweighs the midpoint
ratio of the initial edge. The center here is in the shifted variable. -/
theorem cycleFactor_long_even_obstruction {a : ℕ} (ha : 5 ≤ a) (ho : Odd a) :
    (cycleFactor a).eval (5 / 4) ^ 2 <
      (13 / 45) * ((cycleFactor a).eval (1 / 4) * (cycleFactor a).eval (9 / 4)) := by
  have hsmall : (4 / 5 : ℝ) ^ a ≤ (4 / 5 : ℝ) ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have hlarge : (36 / 25 : ℝ) ^ 5 ≤ (36 / 25 : ℝ) ^ a :=
    pow_le_pow_right₀ (by norm_num) ha
  have hbounded : (1 + (4 / 5 : ℝ) ^ a) ^ 2 <
      (9 / 25) * (36 / 25 : ℝ) ^ a := by
    calc
      _ ≤ (1 + (4 / 5 : ℝ) ^ 5) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ < (9 / 25) * (36 / 25 : ℝ) ^ 5 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by norm_num)
  have h := mul_lt_mul_of_pos_left hbounded (show 0 < ((5 / 4 : ℝ) ^ a) ^ 2 by positivity)
  have hcenter : (5 / 4 : ℝ) ^ a * (1 + (4 / 5 : ℝ) ^ a) = (5 / 4 : ℝ) ^ a + 1 := by
    rw [mul_add, mul_one, ← mul_pow]
    norm_num
  have hshift : ((5 / 4 : ℝ) ^ a) ^ 2 * (36 / 25 : ℝ) ^ a = (9 / 4 : ℝ) ^ a := by
    rw [← pow_mul, mul_comm a 2, pow_mul, ← mul_pow]
    norm_num
  rw [← mul_pow, hcenter, ← mul_assoc, mul_comm (((5 / 4 : ℝ) ^ a) ^ 2), mul_assoc, hshift] at h
  have hprod : (9 / 4 : ℝ) ^ a ≤
      ((1 / 4 : ℝ) ^ a + 1) * ((9 / 4 : ℝ) ^ a + 1) := by
    calc
      _ ≤ (9 / 4 : ℝ) ^ a + 1 := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))
  rw [factor_odd a ho (by norm_num), factor_odd a ho (by norm_num), factor_odd a ho (by norm_num)]
  have hterm := h.trans_le (mul_le_mul_of_nonneg_left hprod (show 0 ≤ (9 / 25 : ℝ) by norm_num))
  ring_nf at hterm ⊢
  linarith

/-- The polynomial of an even cycle of length at least six, evaluated at
`x - 1` in its normalized factor, has negative midpoint deficit at `x = 9/4`. -/
theorem even_cycle_obstruction {a : ℕ} (ha : 5 ≤ a) (ho : Odd a) :
    let p := fun x : ℝ => x * (x - 1) * (cycleFactor a).eval (x - 1)
    p (9 / 4) ^ 2 < p (5 / 4) * p (13 / 4) := by
  dsimp only
  have h := cycleFactor_long_even_obstruction ha ho
  norm_num at ⊢
  ring_nf at h ⊢
  linarith

private def factorProduct (pieces : List ℕ) : ℝ[X] :=
  (pieces.map cycleFactor).prod

/-- The polynomial model in the original variable, with base edge and all cycle
factors evaluated at the shifted argument. -/
def edgeCyclePolynomial (pieces : List ℕ) : ℝ[X] :=
  ((X + 1) * X * factorProduct pieces).comp (X - 1)

/-- The number of odd-length pieces when each entry denotes the length minus one. -/
def oddPieceCount (pieces : List ℕ) : ℕ :=
  pieces.countP fun a => decide (Even a)

/-- Discrete midpoint deficit at a real center. -/
def midpointDeficit (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval x ^ 2 - p.eval (x - 1) * p.eval (x + 1)

private def shiftedModel (pieces : List ℕ) : ℝ[X] :=
  (X + 1) * X * factorProduct pieces

private theorem edge_eval (pieces : List ℕ) (x : ℝ) :
    (edgeCyclePolynomial pieces).eval x = (shiftedModel pieces).eval (x - 1) := by
  simp [edgeCyclePolynomial, shiftedModel, eval_comp]

private theorem product_cons (a : ℕ) (pieces : List ℕ) (y : ℝ) :
    (factorProduct (a :: pieces)).eval y =
      (cycleFactor a).eval y * (factorProduct pieces).eval y := by
  simp [factorProduct]

private theorem shifted_eval (pieces : List ℕ) (y : ℝ) :
    (shiftedModel pieces).eval y = (y + 1) * y * (factorProduct pieces).eval y := by
  simp [shiftedModel]

private theorem factor_pos {a : ℕ} (ha : 0 < a) {y : ℝ} (hy : 1 < y) :
    0 < (cycleFactor a).eval y := by
  rcases Nat.even_or_odd a with he | ho
  · rw [factor_even a he (by linarith)]
    exact div_pos (sub_pos.mpr (one_lt_pow₀ hy ha.ne')) (by linarith)
  · rw [factor_odd a ho (by linarith)]
    have hy₀ : 0 < y := by linarith
    positivity

private theorem factor_nonneg {a : ℕ} (ha : 0 < a) {y : ℝ} (hy : 1 ≤ y) :
    0 ≤ (cycleFactor a).eval y := by
  obtain rfl | hy := hy.eq_or_lt
  · rcases Nat.even_or_odd a with he | ho
    · rw [factor_even a he (by norm_num)]
      simp
    · rw [factor_odd a ho (by norm_num)]
      norm_num
  · exact (factor_pos ha hy).le

private theorem product_one (pieces : List ℕ) :
    (factorProduct pieces).eval 1 = if oddPieceCount pieces = 0 then 1 else 0 := by
  induction pieces with
  | nil => simp [factorProduct, oddPieceCount]
  | cons a pieces ih =>
    rw [product_cons, ih]
    by_cases h : Even a
    · rw [factor_even a h (by norm_num)]
      simp [oddPieceCount, h]
    · have ho := (Nat.not_even_iff_odd).1 h
      rw [factor_odd a ho (by norm_num)]
      norm_num [oddPieceCount, List.countP_cons, h]

private theorem product_zero (pieces : List ℕ) (hs : ∀ a ∈ pieces, 3 ≤ a) :
    (factorProduct pieces).eval 0 = (-1 : ℝ) ^ oddPieceCount pieces := by
  induction pieces with
  | nil => simp [factorProduct, oddPieceCount]
  | cons a pieces ih =>
    have ha : a ≠ 0 := by have := hs a (by simp); omega
    rw [product_cons, ih (fun b hb => hs b (by simp [hb]))]
    by_cases h : Even a
    · rw [factor_even a h (by norm_num)]
      simp [oddPieceCount, h, zero_pow ha, pow_succ, mul_comm]
    · rw [factor_odd a (Nat.not_even_iff_odd.mp h) (by norm_num)]
      simp [oddPieceCount, h, zero_pow ha]

private theorem product_pos (pieces : List ℕ) (hs : ∀ a ∈ pieces, 3 ≤ a)
    {y : ℝ} (hy : 1 < y) : 0 < (factorProduct pieces).eval y := by
  induction pieces with
  | nil => simp [factorProduct]
  | cons a pieces ih =>
    rw [product_cons]
    exact mul_pos (factor_pos (by have := hs a (by simp); omega) hy)
      (ih (fun b hb => hs b (by simp [hb])))

private theorem product_signed_pos (pieces : List ℕ) (hs : ∀ a ∈ pieces, 3 ≤ a)
    {y : ℝ} (h₀ : 0 < y) (h₁ : y < 1) :
    0 < (-1 : ℝ) ^ oddPieceCount pieces * (factorProduct pieces).eval y := by
  induction pieces with
  | nil => simp [oddPieceCount, factorProduct]
  | cons a pieces ih =>
    have hp : a ≠ 0 := by have := hs a (by simp); omega
    have ht := ih (fun b hb => hs b (by simp [hb]))
    rw [product_cons]
    by_cases h : Even a
    · have hn : (cycleFactor a).eval y < 0 := by
        rw [factor_even a h (by linarith)]
        exact div_neg_of_neg_of_pos (sub_neg.mpr (pow_lt_one₀ h₀.le h₁ hp)) (by linarith)
      have hm := mul_pos (neg_pos.mpr hn) ht
      simp only [oddPieceCount, List.countP_cons, h, decide_true, ite_true, pow_succ] at hm ⊢
      convert hm using 1
      ring
    · have hn : 0 < (cycleFactor a).eval y := by
        rw [factor_odd a (Nat.not_even_iff_odd.mp h) (by linarith)]
        positivity
      have hm := mul_pos hn ht
      simp [oddPieceCount, h] at hm ⊢
      convert hm using 1
      ring

private theorem product_midpoint (pieces : List ℕ) (hs : ∀ a ∈ pieces, 3 ≤ a)
    {y : ℝ} (hy : 2 ≤ y) :
    0 ≤ (factorProduct pieces).eval (y - 1) ∧
      (factorProduct pieces).eval (y - 1) * (factorProduct pieces).eval (y + 1) ≤
        (factorProduct pieces).eval y ^ 2 := by
  induction pieces with
  | nil => simp [factorProduct]
  | cons a pieces ih =>
    have ha := hs a (by simp)
    obtain ⟨hl, hm⟩ := ih (fun b hb => hs b (by simp [hb]))
    have hfa := factor_nonneg (a := a) (by omega) (show 1 ≤ y - 1 by linarith)
    have hfb := factor_nonneg (a := a) (by omega) (show 1 ≤ y + 1 by linarith)
    simp only [product_cons]
    refine ⟨mul_nonneg hfa hl, ?_⟩
    calc
      _ = ((factorProduct pieces).eval (y - 1) * (cycleFactor a).eval (y - 1)) *
          ((factorProduct pieces).eval (y + 1) * (cycleFactor a).eval (y + 1)) := by ring
      _ ≤ _ := by
        rw [mul_comm ((cycleFactor a).eval y)]
        exact mul_midpoint hm (cycleFactor_midpoint ha hy).le (mul_nonneg hfa hfb)

private theorem shifted_strict_large (pieces : List ℕ) (hs : ∀ a ∈ pieces, 3 ≤ a)
    {y : ℝ} (hy : 2 ≤ y) : 0 < midpointDeficit (shiftedModel pieces) y := by
  have h₁ : 1 < y := by linarith
  have h₂ : 1 < y + 1 := by linarith
  obtain ⟨hl, hm⟩ := product_midpoint pieces hs hy
  have hbase : ((y - 1 + 1) * (y - 1)) * ((y + 1 + 1) * (y + 1)) <
      ((y + 1) * y) ^ 2 := by
    nlinarith [sq_nonneg y]
  simp only [midpointDeficit, shifted_eval]
  apply sub_pos.mpr
  rw [mul_comm ((y - 1 + 1) * (y - 1)), mul_comm ((y + 1 + 1) * (y + 1)),
    mul_comm ((y + 1) * y)]
  apply mul_midpoint_strict _ hm hbase (pow_pos (product_pos pieces hs h₁) _)
  have : 0 ≤ y - 1 := by linarith
  positivity

private theorem shifted_odd_strict (pieces : List ℕ) (hs : ∀ a ∈ pieces, 3 ≤ a)
    (hr : Odd (oddPieceCount pieces)) {y : ℝ} (hy : 1 < y) :
    0 < midpointDeficit (shiftedModel pieces) y := by
  by_cases hbig : 2 ≤ y
  · exact shifted_strict_large pieces hs hbig
  have hl := product_signed_pos pieces hs (show 0 < y - 1 by linarith)
    (show y - 1 < 1 by linarith)
  rw [hr.neg_one_pow, neg_one_mul] at hl
  have hm := product_pos pieces hs hy
  have hu := product_pos pieces hs (show 1 < y + 1 by linarith)
  have h₀ : 0 < y - 1 := by linarith
  have h₁ : 0 < y := by linarith
  have h₂ : 0 < y - 1 + 1 := by linarith
  have hneg : (shiftedModel pieces).eval (y - 1) < 0 := by
    rw [shifted_eval]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_pos.mp hl)
  have hpos : 0 < (shiftedModel pieces).eval (y + 1) := by
    rw [shifted_eval]
    positivity
  unfold midpointDeficit
  linarith [mul_neg_of_neg_of_pos hneg hpos, sq_nonneg ((shiftedModel pieces).eval y)]

private theorem shifted_endpoint (pieces : List ℕ) :
    midpointDeficit (shiftedModel pieces) 1 =
      if oddPieceCount pieces = 0 then 4 else 0 := by
  simp only [midpointDeficit, shifted_eval, sub_self, product_one]
  split <;> ring

private theorem shifted_failure_near_one (pieces : List ℕ)
    (hs : ∀ a ∈ pieces, 3 ≤ a) (hr : Even (oddPieceCount pieces))
    (hn : oddPieceCount pieces ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, 1 < y → y < 1 + ε →
      midpointDeficit (shiftedModel pieces) y < 0 := by
  have hroot : (shiftedModel pieces).IsRoot 1 := by
    simp [IsRoot, shifted_eval, product_one, hn]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  let F := shiftedModel pieces
  let P := factorProduct pieces
  let g := fun u : ℝ => u * q.eval (u + 1) ^ 2 - ((u + 1) * P.eval u) * F.eval (u + 2)
  have hct : Continuous g := by
    unfold g
    fun_prop
  have hp : 0 < (shiftedModel pieces).eval 2 := by
    have := product_pos pieces hs (show (1 : ℝ) < 2 by norm_num)
    rw [shifted_eval]
    positivity
  have hg : g 0 < 0 := by
    simpa [g, F, P, product_zero pieces hs, hr.neg_one_pow] using neg_lt_zero.mpr hp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hct.continuousAt.eventually_lt
    continuousAt_const hg)
  refine ⟨ε, hε, fun y hy₀ hy₁ => ?_⟩
  have hneg : g (y - 1) < 0 := hball (y - 1) (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith)
  have hq' : F.eval y = (y - 1) * q.eval y := by
    change (shiftedModel pieces).eval y = _
    rw [hq, eval_mul, eval_sub, eval_X, eval_C]
  have hdef : midpointDeficit F y = (y - 1) * g (y - 1) := by
    change F.eval y ^ 2 - F.eval (y - 1) * F.eval (y + 1) = _
    rw [hq']
    have hleft : F.eval (y - 1) = (y - 1 + 1) * (y - 1) * P.eval (y - 1) := shifted_eval _ _
    rw [hleft]
    dsimp only [g]
    rw [sub_add_cancel, show y - 1 + 2 = y + 1 by ring]
    ring
  change midpointDeficit F y < 0
  rw [hdef]
  exact mul_neg_of_pos_of_neg (by linarith) hneg

private theorem shifted_squares_strict (pieces : List ℕ) (hs : ∀ a ∈ pieces, a = 3)
    (hlen : pieces.length ≤ 2) {y : ℝ} (hy : 1 ≤ y) :
    0 < midpointDeficit (shiftedModel pieces) y := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ y = 1 + u :=
    ⟨y - 1, by linarith, by ring⟩
  rcases pieces with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · have h : midpointDeficit (shiftedModel []) (1 + u) = 2*u^2 + 6*u + 4 := by
      simp [midpointDeficit, shifted_eval, factorProduct]
      ring
    rw [h]
    positivity
  · have ha : a = 3 := hs a (by simp)
    subst a
    have h : midpointDeficit (shiftedModel [3]) (1 + u) =
        4*u^6 + 24*u^5 + 54*u^4 + 52*u^3 + 16*u^2 + 2*u + 4 := by
      simp [midpointDeficit, shifted_eval, square_factor, factorProduct]
      ring
    rw [h]
    positivity
  · have ha : a = 3 := hs a (by simp)
    have hb : b = 3 := hs b (by simp)
    subst a b
    have h : midpointDeficit (shiftedModel [3, 3]) (1 + u) =
        6*u^10 + 50*u^9 + 176*u^8 + 340*u^7 + 406*u^6 + 354*u^5 +
          276*u^4 + 152*u^3 + 2*u^2 - 26*u + 4 := by
      simp [midpointDeficit, shifted_eval, square_factor, factorProduct]
      ring
    rw [h]
    have hrem : 0 ≤ 6*u^10 + 50*u^9 + 176*u^8 + 340*u^7 + 406*u^6 + 354*u^5 + 2*u^2 := by
      positivity
    by_cases hcut : u ≤ 1 / 5
    · have hu2 : u ^ 2 ≤ 1 / 25 := by nlinarith [mul_nonneg hu (sub_nonneg.mpr hcut)]
      have hder : 0 ≤ 26 - 152 * (u ^ 2 + u / 5 + 1 / 25) := by linarith
      have hsign := mul_nonneg (sub_nonneg.mpr hcut) hder
      nlinarith [show 0 ≤ u ^ 4 by positivity]
    · have hv : 0 ≤ u - 1 / 5 := by linarith
      have hpos : 0 < 286/625 + (134/125)*(u-1/5) + (3936/25)*(u-1/5)^2 +
          (1864/5)*(u-1/5)^3 + 276*(u-1/5)^4 := by positivity
      linarith [show 286/625 + (134/125)*(u-1/5) + (3936/25)*(u-1/5)^2 +
        (1864/5)*(u-1/5)^3 + 276*(u-1/5)^4 =
        276*u^4 + 152*u^3 - 26*u + 4 by ring]
  · simp at hlen

private def witnessRatio (a : ℕ) : ℝ :=
  ((cycleFactor a).eval (1 / 4) * (cycleFactor a).eval (9 / 4)) /
    (cycleFactor a).eval (5 / 4) ^ 2

private theorem witness_square : witnessRatio 3 = 793 / 441 := by
  norm_num [witnessRatio, square_factor]

private theorem witness_long {a : ℕ} (ha : 5 ≤ a) (ho : Odd a) :
    45 / 13 < witnessRatio a := by
  have hp := factor_pos (a := a) (by omega) (show (1 : ℝ) < 5 / 4 by norm_num)
  rw [witnessRatio, lt_div_iff₀ (pow_pos hp _)]
  linarith [cycleFactor_long_even_obstruction ha ho]

private theorem witness_at_least_square {a : ℕ} (ha : 3 ≤ a) (ho : Odd a) :
    793 / 441 ≤ witnessRatio a := by
  by_cases h : a = 3
  · simp [h, witness_square]
  · have ha' : 5 ≤ a := by obtain ⟨k, hk⟩ := ho; omega
    exact (show (793 / 441 : ℝ) < 45 / 13 by norm_num).le.trans (witness_long ha' ho).le

private theorem witness_product_bound (pieces : List ℕ)
    (hs : ∀ a ∈ pieces, 3 ≤ a) (ho : ∀ a ∈ pieces, Odd a) :
    (793 / 441 : ℝ) ^ pieces.length ≤ (pieces.map witnessRatio).prod := by
  induction pieces with
  | nil => simp
  | cons a pieces ih =>
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    have ha := witness_at_least_square (hs a (by simp)) (ho a (by simp))
    have ht := ih (fun b hb => hs b (by simp [hb])) (fun b hb => ho b (by simp [hb]))
    exact mul_le_mul ha ht (by positivity) (by linarith)

private theorem witness_product_identity (pieces : List ℕ) :
    (factorProduct pieces).eval (1 / 4) * (factorProduct pieces).eval (9 / 4) =
      ((pieces.map witnessRatio).prod) * (factorProduct pieces).eval (5 / 4) ^ 2 := by
  by_cases hs : ∀ a ∈ pieces, 0 < a
  · induction pieces with
    | nil => simp [factorProduct]
    | cons a pieces ih =>
      have hm := factor_pos (hs a (by simp)) (show (1 : ℝ) < 5 / 4 by norm_num)
      have htail := ih (fun b hb => hs b (by simp [hb]))
      simp only [product_cons, List.map_cons, List.prod_cons, witnessRatio]
      field_simp [hm.ne']
      linear_combination (cycleFactor a).eval (1 / 4) * (cycleFactor a).eval (9 / 4) * htail
  · push Not at hs
    obtain ⟨a, ha, hzero⟩ := hs
    have he : a = 0 := by omega
    subst a
    have hz : factorProduct pieces = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨0, ha, rfl⟩
    simp [hz]

private theorem zero_count_odd (pieces : List ℕ) (hr : oddPieceCount pieces = 0) :
    ∀ a ∈ pieces, Odd a := by
  induction pieces with
  | nil => simp
  | cons a pieces ih =>
    by_cases he : Even a
    · simp [oddPieceCount, he] at hr
    · have ht : oddPieceCount pieces = 0 := by simpa [oddPieceCount, he] using hr
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.not_even_iff_odd.mp he
      · exact ih ht b hb

private theorem shifted_failure_witness (pieces : List ℕ) (hs : ∀ a ∈ pieces, 3 ≤ a)
    (hr : oddPieceCount pieces = 0)
    (hf : ¬ ((∀ a ∈ pieces, a = 3) ∧ pieces.length ≤ 2)) :
    midpointDeficit (shiftedModel pieces) (5 / 4) < 0 := by
  have ho := zero_count_odd pieces hr
  have hrat : 45 / 13 < (pieces.map witnessRatio).prod := by
    by_cases hlen : 3 ≤ pieces.length
    · calc
        _ < (793 / 441 : ℝ) ^ 3 := by norm_num
        _ ≤ (793 / 441 : ℝ) ^ pieces.length := pow_le_pow_right₀ (by norm_num) hlen
        _ ≤ _ := witness_product_bound pieces hs ho
    · have hlong : ∃ a ∈ pieces, a ≠ 3 := by
        by_contra! h
        exact hf ⟨h, by omega⟩
      obtain ⟨a, ha, hne⟩ := hlong
      obtain ⟨l, r, rfl⟩ := List.append_of_mem ha
      have hoa := ho a (by simp)
      have haa := hs a (by simp)
      have h5 : 5 ≤ a := by obtain ⟨k, hk⟩ := hoa; omega
      have hₗ : (1 : ℝ) ≤ (l.map witnessRatio).prod :=
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 793 / 441)).trans
          (witness_product_bound l (fun b hb => hs b (by simp [hb]))
            (fun b hb => ho b (by simp [hb])))
      have hᵣ : (1 : ℝ) ≤ (r.map witnessRatio).prod :=
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 793 / 441)).trans
          (witness_product_bound r (fun b hb => hs b (by simp [hb]))
            (fun b hb => ho b (by simp [hb])))
      simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      have hw := witness_long h5 hoa
      have hpos : 0 ≤ witnessRatio a := by linarith
      exact hw.trans_le ((le_mul_of_one_le_right hpos hᵣ).trans
        (le_mul_of_one_le_left (mul_nonneg hpos (by linarith)) hₗ))
  have hp := product_pos pieces hs (show (1 : ℝ) < 5 / 4 by norm_num)
  have h := mul_lt_mul_of_pos_right hrat (pow_pos hp 2)
  rw [← witness_product_identity] at h
  unfold midpointDeficit
  apply sub_neg.mpr
  simp only [shifted_eval]
  ring_nf at h ⊢
  linarith

private theorem deficit_shift (pieces : List ℕ) (x : ℝ) :
    midpointDeficit (edgeCyclePolynomial pieces) x =
      midpointDeficit (shiftedModel pieces) (x - 1) := by
  simp only [midpointDeficit, edge_eval]
  rw [show x + 1 - 1 = x - 1 + 1 by ring]

/-- The real clique-threshold inequality for the polynomial model holds exactly
for an odd number of odd pieces or for at most two pieces all of length four. -/
theorem edge_cycle_classification (pieces : List ℕ) (hs : ∀ a ∈ pieces, 3 ≤ a) :
    (∀ x : ℝ, 2 ≤ x → 0 ≤ midpointDeficit (edgeCyclePolynomial pieces) x) ↔
      Odd (oddPieceCount pieces) ∨ ((∀ a ∈ pieces, a = 3) ∧ pieces.length ≤ 2) := by
  constructor
  · intro hall
    by_cases ho : Odd (oddPieceCount pieces)
    · exact Or.inl ho
    · right
      by_contra hf
      by_cases hz : oddPieceCount pieces = 0
      · have h := hall (9 / 4) (by norm_num)
        rw [deficit_shift] at h
        norm_num at h
        linarith [shifted_failure_witness pieces hs hz hf]
      · obtain ⟨ε, hε, hneg⟩ := shifted_failure_near_one pieces hs (Nat.not_odd_iff_even.mp ho) hz
        have h := hall (2 + ε / 2) (by linarith)
        rw [deficit_shift] at h
        linarith [hneg (2 + ε / 2 - 1) (by linarith) (by linarith)]
  · rintro (ho | ⟨hfour, hlen⟩) x hx
    · rw [deficit_shift]
      rcases hx.eq_or_lt with he | hlt
      · subst x
        rw [show (2 : ℝ) - 1 = 1 by norm_num, shifted_endpoint]
        have hn : oddPieceCount pieces ≠ 0 := fun h => by simp [h] at ho
        simp [hn]
      · exact (shifted_odd_strict pieces hs ho (by linarith)).le
    · rw [deficit_shift]
      exact (shifted_squares_strict pieces hfour hlen (by linarith)).le

/-- The endpoint value and the strictness and failure clauses of the classification. -/
theorem edge_cycle_boundaries (pieces : List ℕ) (hs : ∀ a ∈ pieces, 3 ≤ a) :
    midpointDeficit (edgeCyclePolynomial pieces) 2 =
      (if oddPieceCount pieces = 0 then 4 else 0) ∧
    (Odd (oddPieceCount pieces) → ∀ x : ℝ, 2 ≤ x →
      (midpointDeficit (edgeCyclePolynomial pieces) x = 0 ↔ x = 2)) ∧
    (((∀ a ∈ pieces, a = 3) ∧ pieces.length ≤ 2) → ∀ x : ℝ, 2 ≤ x →
      0 < midpointDeficit (edgeCyclePolynomial pieces) x) ∧
    (Even (oddPieceCount pieces) → oddPieceCount pieces ≠ 0 →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 2 < x → x < 2 + ε →
        midpointDeficit (edgeCyclePolynomial pieces) x < 0) ∧
    (oddPieceCount pieces = 0 → ¬ ((∀ a ∈ pieces, a = 3) ∧ pieces.length ≤ 2) →
      midpointDeficit (edgeCyclePolynomial pieces) (9 / 4) < 0) := by
  have htwo : (2 : ℝ) - 1 = 1 := by norm_num
  refine ⟨by rw [deficit_shift, htwo, shifted_endpoint], ?_, ?_, ?_, ?_⟩
  · intro ho x hx
    constructor
    · intro he
      by_contra hn
      rw [deficit_shift] at he
      exact (shifted_odd_strict pieces hs ho (by linarith [lt_of_le_of_ne hx (Ne.symm hn)])).ne' he
    · rintro rfl
      rw [deficit_shift, htwo, shifted_endpoint]
      have hn : oddPieceCount pieces ≠ 0 := fun h => by simp [h] at ho
      simp [hn]
  · rintro ⟨hfour, hlen⟩ x hx
    rw [deficit_shift]
    exact shifted_squares_strict pieces hfour hlen (by linarith)
  · intro he hn
    obtain ⟨ε, hp, h⟩ := shifted_failure_near_one pieces hs he hn
    refine ⟨ε, hp, fun x hx₀ hx₁ => ?_⟩
    rw [deficit_shift]
    exact h (x - 1) (by linarith) (by linarith)
  · intro hz hf
    rw [deficit_shift, show (9 / 4 : ℝ) - 1 = 5 / 4 by norm_num]
    exact shifted_failure_witness pieces hs hz hf

/-- The factors from complete-graph attachments and either parity of cycle
preserve strictness at every real center at least the clique threshold.
The list `offsets` contains the colors removed by complete-graph attachments.
The exponent `vertices` counts cycle attachments along one vertex. -/
theorem mixed_cycle_clique_midpoint (pieces offsets : List ℕ) (vertices : ℕ)
    (hp : ∀ a ∈ pieces, 3 ≤ a) {x : ℝ} (hx : 3 ≤ x)
    (ho : ∀ j ∈ offsets, (j : ℝ) + 1 ≤ x) :
    let p : ℝ[X] := X * ((X - 1) ^ vertices) *
      (offsets.map (fun j : ℕ => X - C (j : ℝ))).prod *
      ((pieces.map cycleFactor).prod.comp (X - 1))
    0 < midpointDeficit p x := by
  have hxp : 0 < x := by linarith
  have hxl : 0 ≤ x - 1 := by linarith
  have hline (j : ℝ) (hj : j + 1 ≤ x) :
      0 ≤ x - 1 - j ∧ 0 < x - j ∧ 0 ≤ x + 1 - j ∧
      (x - 1 - j) * (x + 1 - j) ≤ (x - j) ^ 2 := by
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    nlinarith
  have hprod : ∀ os : List ℕ, (∀ j ∈ os, (j : ℝ) + 1 ≤ x) →
      let p : ℝ[X] := (os.map (fun j : ℕ => X - C (j : ℝ))).prod
      0 ≤ p.eval (x - 1) ∧ 0 < p.eval x ∧ 0 ≤ p.eval (x + 1) ∧
        p.eval (x - 1) * p.eval (x + 1) ≤ p.eval x ^ 2 := by
    intro os h
    induction os with
    | nil => simp
    | cons j os ih =>
      obtain ⟨hl, hm, hu, hi⟩ := hline j (h j (by simp))
      obtain ⟨tl, tm, tu, ti⟩ := ih (fun k hk => h k (by simp [hk]))
      simp only [List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X, eval_C]
      refine ⟨mul_nonneg hl tl, mul_pos hm tm, mul_nonneg hu tu, ?_⟩
      exact mul_midpoint hi ti (mul_nonneg tl tu)
  obtain ⟨ol, om, ou, oi⟩ := hprod offsets ho
  have hy : 2 ≤ x - 1 := by linarith
  obtain ⟨pl, pi⟩ := product_midpoint pieces hp hy
  have pm := product_pos pieces hp (show 1 < x - 1 by linarith)
  have pu := product_pos pieces hp (show 1 < x - 1 + 1 by linarith)
  have hpow := power_midpoint vertices hy
  have hzero : 0 ≤ x - 1 - 1 := by linarith
  have hoq := mul_midpoint oi pi (mul_nonneg pl pu.le)
  have hq := mul_midpoint hpow hoq
    (mul_nonneg (mul_nonneg ol pl) (mul_nonneg ou pu.le))
  have hstrict :=
    mul_midpoint_strict (show 0 ≤ (x - 1) * (x + 1) by positivity)
      hq (show (x - 1) * (x + 1) < x ^ 2 by nlinarith)
      (pow_pos (mul_pos (pow_pos (show 0 < x - 1 by linarith) _) (mul_pos om pm)) _)
  have he : x - 1 + 1 = x + 1 - 1 := by ring
  dsimp only
  simp only [midpointDeficit, eval_mul, eval_X, eval_pow, eval_sub, eval_one, eval_comp]
  change 0 < (x * (x - 1) ^ vertices * _ * (factorProduct pieces).eval (x - 1)) ^ 2 - _
  rw [← he]
  apply sub_pos.mpr
  simp only [factorProduct] at hstrict ⊢
  convert hstrict using 1 <;> ring

end

end D5.S3.Combinatorics.Graph.Coloring.ZhangDongCycleFactors
