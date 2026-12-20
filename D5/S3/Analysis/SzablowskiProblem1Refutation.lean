/- GID: D5/S3/Analysis/SzablowskiProblem1Refutation
   generality: I
   mirror-B: D5/B/S3/Analysis/SzablowskiProblem1Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Analysis/SzablowskiProblem1Refutation.claim; result=D5/S3/Analysis/SzablowskiProblem1Refutation.result; claim=D5/S3/Analysis/SzablowskiProblem1Refutation.claim
   digest: An admissible Askey–Wilson generating series has no polynomial first Jackson quotient. -/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

namespace D5.S3.Analysis.SzablowskiProblem1Refutation

open Polynomial
open scoped Topology

private theorem no_polynomial_cleared :
    ¬ ∃ p : ℝ[X], ∀ x : ℝ, |x| ≤ 1 / 4 →
      (x + 55) * p.eval x = 130 * x - 50 := by
  rintro ⟨p, hp⟩
  let h : ℝ[X] := (X + C 55) * p - C 130 * X + C 50
  have hInf : (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)).Infinite :=
    Set.Icc_infinite (by norm_num)
  have hZero : h = 0 := h.eq_zero_of_infinite_isRoot (hInf.mono (by
    intro x hx
    have hpx := hp x (abs_le.mpr hx)
    change h.eval x = 0
    dsimp [h]
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C]
    linarith))
  have he := congrArg (fun r : ℝ[X] => r.eval (-55)) hZero
  norm_num [h] at he

/-- The four initial values and tail recurrence after weighting by `(1/2)^n`. -/
private structure WeightedRecurrence (x : ℝ) (u : ℕ → ℝ) : Prop where
  zero : u 0 = 1
  one : u 1 = x
  two : u 2 = x ^ 2 - 25 / 64
  three : u 3 = x ^ 3 - 5 * x / 8
  step : ∀ k : ℕ, u (k + 4) = x * u (k + 3) - (1 / 4) * u (k + 2)

private theorem weighted_bound {x : ℝ} {u : ℕ → ℝ} (hx : |x| ≤ 1 / 4)
    (hu : WeightedRecurrence x u) (n : ℕ) : |u n| ≤ (3 / 4 : ℝ) ^ n := by
  have hxSq : x ^ 2 ≤ 1 / 16 := by
    have habs := abs_le.mp hx
    nlinarith [mul_nonneg (sub_nonneg.mpr habs.2) (sub_nonneg.mpr habs.1)]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [hu.zero]
    | 1 => rw [hu.one, pow_one]; linarith
    | 2 =>
      rw [hu.two, abs_of_nonpos (by linarith)]
      nlinarith [sq_nonneg x]
    | 3 =>
      rw [hu.three, show x ^ 3 - 5 * x / 8 = -(x * (5 / 8 - x ^ 2)) by ring,
        abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 5 / 8 - x ^ 2)]
      calc
        |x| * (5 / 8 - x ^ 2) ≤ (1 / 4) * (5 / 8) :=
          mul_le_mul hx (by nlinarith [sq_nonneg x]) (by linarith) (by norm_num)
        _ ≤ (3 / 4 : ℝ) ^ 3 := by norm_num
    | k + 4 =>
      have h₃ := ih (k + 3) (by omega)
      have h₂ := ih (k + 2) (by omega)
      have hmul := mul_le_mul hx h₃ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      calc
        |u (k + 4)| ≤ |x| * |u (k + 3)| + (1 / 4) * |u (k + 2)| := by
          rw [hu.step, sub_eq_add_neg]
          simpa only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            using abs_add_le (x * u (k + 3)) (-(1 / 4 * u (k + 2)))
        _ ≤ (1 / 4) * (3 / 4) ^ (k + 3) + (1 / 4) * (3 / 4) ^ (k + 2) := by
          linarith
        _ ≤ (3 / 4) ^ (k + 4) := by
          simp only [pow_add]
          norm_num
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k]

private theorem weighted_summable_abs {x : ℝ} {u : ℕ → ℝ} (hx : |x| ≤ 1 / 4)
    (hu : WeightedRecurrence x u) : Summable (fun n => |u n|) :=
  Summable.of_nonneg_of_le (fun n => abs_nonneg (u n)) (weighted_bound hx hu)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private theorem weighted_tsum {x : ℝ} {u : ℕ → ℝ} (hx : |x| ≤ 1 / 4)
    (hu : WeightedRecurrence x u) : HasSum u ((x + 55) / (64 * (5 / 4 - x))) := by
  have hs : Summable u :=
    (weighted_summable_abs hx hu).of_norm_bounded (fun _ => by rw [Real.norm_eq_abs])
  have hs₂ : Summable (fun n => u (n + 2)) := (summable_nat_add_iff 2).mpr hs
  have hs₃ : Summable (fun n => u (n + 3)) := (summable_nat_add_iff 3).mpr hs
  have hsum :
      (∑' n : ℕ, u (n + 4)) = x * (∑' n : ℕ, u (n + 3)) -
        (1 / 4) * (∑' n : ℕ, u (n + 2)) := by
    calc
      _ = ∑' n : ℕ, (x * u (n + 3) - (1 / 4) * u (n + 2)) := tsum_congr hu.step
      _ = _ := by
        rw [(hs₃.mul_left x).tsum_sub (hs₂.mul_left (1 / 4)),
          hs₃.tsum_mul_left, hs₂.tsum_mul_left]
  have h₂ := hs.sum_add_tsum_nat_add 2
  have h₃ := hs.sum_add_tsum_nat_add 3
  have h₄ := hs.sum_add_tsum_nat_add 4
  rw [show (3 : ℕ) = 2 + 1 by rfl, Finset.sum_range_succ] at h₃
  rw [show (4 : ℕ) = 3 + 1 by rfl, Finset.sum_range_succ,
    show (3 : ℕ) = 2 + 1 by rfl, Finset.sum_range_succ] at h₄
  have hprefix : (∑ n ∈ Finset.range 2, u n) = 1 + x := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
      hu.zero, hu.one]
  simp only [hprefix, hu.two, hu.three] at h₂ h₃ h₄
  have hd : 64 * (5 / 4 - x) ≠ 0 := by linarith [(abs_le.mp hx).2]
  refine (hs.hasSum_iff).mpr ((eq_div_iff hd).mpr ?_)
  nlinarith only [hsum, h₂, h₃, h₄, congrArg (x * ·) h₃]

/-- The displayed coefficient in (1.5), with the exponent `n-1` interpreted in ℤ. -/
private noncomputable def printedCdhD (a b c q : ℝ) (n : ℕ) : ℝ :=
  (a + b + c) * q ^ n + a * b * c * q ^ ((n : ℤ) - 1) * (1 - q ^ n - q ^ (n + 1))

/-- The coefficient in (1.5), filled by its punctured limit at `n=0, q=0`. -/
private noncomputable def cdhD (a b c q : ℝ) : ℕ → ℝ
  | 0 => if q = 0 then Filter.limUnder (𝓝[≠] (0 : ℝ)) (fun r => printedCdhD a b c r 0)
      else printedCdhD a b c q 0
  | k + 1 => printedCdhD a b c q (k + 1)

private theorem printedCdhD_zero_limit (a b c : ℝ) :
    Filter.Tendsto (fun q => printedCdhD a b c q 0) (𝓝[≠] (0 : ℝ))
      (𝓝 (a + b + c - a * b * c)) := by
  apply tendsto_nhdsWithin_congr (f := fun _ => a + b + c - a * b * c)
  · intro q hq
    have hq' : q ≠ 0 := hq
    simp [printedCdhD]
    field_simp [hq']
    ring
  · exact continuous_const.continuousWithinAt

private noncomputable def cdhF (a b c q : ℝ) (n : ℕ) : ℝ :=
  (1 - a * b * q ^ n) * (1 - a * c * q ^ n) * (1 - b * c * q ^ n)

/-- Equation (1.5), omitting the zero second term at index zero as specified in v2. -/
private noncomputable def cdh (a b c q x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * x - cdhD a b c q 0
  | k + 2 => (2 * x - cdhD a b c q (k + 1)) * cdh a b c q x (k + 1) -
      cdhF a b c q k * (1 - q ^ (k + 1)) * cdh a b c q x k

noncomputable def pochhammer (z q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - z * q ^ j)

private theorem pochhammer_zero_left (q : ℝ) (n : ℕ) : pochhammer 0 q n = 1 := by
  simp [pochhammer]

private theorem pochhammer_base_zero_succ (z : ℝ) (n : ℕ) :
    pochhammer z 0 (n + 1) = 1 - z := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    rw [show pochhammer z 0 (n + 1 + 1) =
      pochhammer z 0 (n + 1) * (1 - z * 0 ^ (n + 1)) by
      simp only [pochhammer, Finset.prod_range_succ]]
    simp [ih]

private theorem pochhammer_q_q_at_zero (n : ℕ) : pochhammer 0 0 n = 1 :=
  pochhammer_zero_left 0 n

/-- The factorial of the q-integers of §1.2. -/
private noncomputable def qFactorial (q : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), q ^ j

private noncomputable def qBinomial (q : ℝ) (n i : ℕ) : ℝ :=
  if i ≤ n then qFactorial q n / (qFactorial q (n - i) * qFactorial q i) else 0

private theorem qFactorial_at_zero (n : ℕ) : qFactorial 0 n = 1 := by
  have hsum (k : ℕ) : (∑ j ∈ Finset.range (k + 1), (0 : ℝ) ^ j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      exact zero_pow hj
    · simp
  simp [qFactorial, hsum]

private theorem qBinomial_at_zero {n i : ℕ} (hi : i ≤ n) : qBinomial 0 n i = 1 := by
  simp [qBinomial, hi, qFactorial_at_zero]

/-- The denominator in (1.6), with its printed integer exponent. -/
noncomputable def connectionDenom (a b c d q : ℝ) (n i : ℕ) : ℝ :=
  pochhammer (a * b * c * d * q ^ ((n : ℤ) + (i : ℤ) - 1)) q (n - i)

/-- The `i`-th summand of (1.6). -/
private noncomputable def connectionTerm (a b c d q x : ℝ) (n i : ℕ) : ℝ :=
  qBinomial q n i * (-a) ^ (n - i) * q ^ ((n - i).choose 2) *
    (pochhammer (b * c * q ^ i) q (n - i) * pochhammer (b * d * q ^ i) q (n - i) *
      pochhammer (c * d * q ^ i) q (n - i) / connectionDenom a b c d q n i) *
    cdh b c d q x i

/-- Equation (1.6) using the normalization printed in v2. -/
noncomputable def askeyWilson (a b c d q x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), connectionTerm a b c d q x n i

private noncomputable def witnessCdh (x : ℝ) (n : ℕ) : ℝ :=
  cdh (1 / 2) (-1 / 2) (-1 / 2) 0 x n

private noncomputable def witnessAW (x : ℝ) (n : ℕ) : ℝ :=
  askeyWilson (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 x n

private theorem witnessCdh_zero (x : ℝ) : witnessCdh x 0 = 1 := rfl

private theorem witnessCdh_one (x : ℝ) : witnessCdh x 1 = 2 * x + 5 / 8 := by
  change 2 * x - cdhD (1 / 2) (-1 / 2) (-1 / 2) 0 0 = _
  rw [cdhD, ite_eq_left rfl, (printedCdhD_zero_limit (1 / 2) (-1 / 2) (-1 / 2)).limUnder_eq]
  norm_num

private theorem witnessCdh_two (x : ℝ) : witnessCdh x 2 = 4 * x ^ 2 + x - 5 / 4 := by
  change (2 * x - cdhD (1 / 2) (-1 / 2) (-1 / 2) 0 1) * witnessCdh x 1 -
    cdhF (1 / 2) (-1 / 2) (-1 / 2) 0 0 * (1 - 0 ^ (1 : ℕ)) * witnessCdh x 0 = _
  rw [witnessCdh_one, witnessCdh_zero]
  norm_num [cdhD, printedCdhD, cdhF]
  ring

private theorem witnessCdh_step (x : ℝ) (k : ℕ) :
    witnessCdh x (k + 3) = 2 * x * witnessCdh x (k + 2) - witnessCdh x (k + 1) := by
  change (2 * x - cdhD (1 / 2) (-1 / 2) (-1 / 2) 0 (k + 2)) * witnessCdh x (k + 2) -
    cdhF (1 / 2) (-1 / 2) (-1 / 2) 0 (k + 1) * (1 - 0 ^ (k + 2)) *
      witnessCdh x (k + 1) = _
  rw [cdhD, printedCdhD, zero_zpow _ (by omega)]
  simp [cdhF, pow_succ]

private theorem connectionDenom_at_zero_of_two (a b c d : ℝ) {n i : ℕ} (hn : 2 ≤ n) :
    connectionDenom a b c d 0 n i = 1 := by
  rw [connectionDenom, zero_zpow _ (by omega), mul_zero, pochhammer_zero_left]

private theorem witness_denom_nonzero {n i : ℕ} (hi : i ≤ n) :
    connectionDenom (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 n i ≠ 0 := by
  rcases n with _ | _ | k
  · have : i = 0 := by omega
    subst i
    simp [connectionDenom, pochhammer]
  · have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · norm_num [connectionDenom, pochhammer]
    · simp [connectionDenom, pochhammer]
  · rw [connectionDenom_at_zero_of_two _ _ _ _ (by omega)]
    norm_num

private theorem connection_at_zero_diagonal (a b c d x : ℝ) (n : ℕ) :
    connectionTerm a b c d 0 x n n = cdh b c d 0 x n := by
  simp [connectionTerm, connectionDenom, qBinomial_at_zero, pochhammer]

private theorem witnessAW_zero (x : ℝ) : witnessAW x 0 = 1 := by
  change (∑ i ∈ Finset.range 1, connectionTerm (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 x 0 i) = _
  rw [Finset.sum_range_one, connection_at_zero_diagonal]
  rfl

private theorem witnessAW_one (x : ℝ) : witnessAW x 1 = 2 * x := by
  change (∑ i ∈ Finset.range (1 + 1), connectionTerm (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 x 1 i) = _
  rw [Finset.sum_range_succ, Finset.sum_range_one, connection_at_zero_diagonal]
  change connectionTerm (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 x 1 0 + witnessCdh x 1 = _
  rw [witnessCdh_one]
  norm_num [connectionTerm, connectionDenom, qBinomial_at_zero, pochhammer, cdh]

private theorem witnessAW_connection_tail (x : ℝ) (k : ℕ) :
    witnessAW x (k + 2) = witnessCdh x (k + 2) - (1 / 2) * witnessCdh x (k + 1) := by
  change (∑ i ∈ Finset.range (k + 1 + 1 + 1),
    connectionTerm (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 x (k + 2) i) = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, connection_at_zero_diagonal]
  have hdead : (∑ i ∈ Finset.range (k + 1),
      connectionTerm (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 x (k + 2) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hchoose : 0 < (k + 2 - i).choose 2 :=
      Nat.choose_pos (by have := Finset.mem_range.mp hi; omega)
    simp [connectionTerm, zero_pow hchoose.ne']
  have hsub : k + 2 - (k + 1) = 1 := by omega
  have hle : k + 1 ≤ k + 2 := by omega
  have hden := connectionDenom_at_zero_of_two (1 / 2) (1 / 2) (-1 / 2) (-1 / 2)
    (n := k + 2) (i := k + 1) (by omega)
  rw [hdead, connectionTerm, hden]
  simp [qBinomial_at_zero hle, hsub, pochhammer_base_zero_succ, witnessCdh]
  ring

private theorem witnessAW_two (x : ℝ) : witnessAW x 2 = 4 * x ^ 2 - 25 / 16 := by
  rw [witnessAW_connection_tail x 0, witnessCdh_two, witnessCdh_one]
  ring

private theorem witnessAW_three (x : ℝ) : witnessAW x 3 = 8 * x ^ 3 - 5 * x := by
  rw [witnessAW_connection_tail x 1, witnessCdh_step x 0, witnessCdh_two, witnessCdh_one]
  ring

private theorem witnessAW_step (x : ℝ) (k : ℕ) :
    witnessAW x (k + 4) = 2 * x * witnessAW x (k + 3) - witnessAW x (k + 2) := by
  rw [witnessAW_connection_tail x (k + 2), witnessAW_connection_tail x (k + 1),
    witnessAW_connection_tail x k, witnessCdh_step x (k + 1), witnessCdh_step x k]
  ring

private theorem witnessWeightedRecurrence (x : ℝ) :
    WeightedRecurrence x (fun n => (1 / 2 : ℝ) ^ n * witnessAW x n) := by
  constructor
  · norm_num [witnessAW_zero]
  · rw [witnessAW_one]
    ring
  · rw [witnessAW_two]
    ring
  · rw [witnessAW_three]
    ring
  · intro k
    rw [witnessAW_step]
    simp only [pow_succ (1 / 2 : ℝ) (k + 3), pow_succ (1 / 2 : ℝ) (k + 2)]
    ring

/-- The summands on both sides of Problem 1. -/
noncomputable def seriesTerm (a b c d q x t : ℝ) (n : ℕ) : ℝ :=
  t ^ n / pochhammer q q n * askeyWilson a b c d q x n

/-- The generating series in Problem 1, evaluated where its terms are summable. -/
noncomputable def generating (a b c d q x t : ℝ) : ℝ :=
  ∑' n : ℕ, seriesTerm a b c d q x t n

noncomputable def witnessGenerating (x t : ℝ) : ℝ :=
  generating (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 x t

private theorem witness_series_half {x : ℝ} (hx : |x| ≤ 1 / 4) :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n / pochhammer 0 0 n * witnessAW x n)
      ((x + 55) / (64 * (5 / 4 - x))) := by
  simpa only [pochhammer_q_q_at_zero, div_one] using
    weighted_tsum hx (witnessWeightedRecurrence x)

/-- The order-one witness series at one half has this value on the test interval. -/
theorem witness_generating_half {x : ℝ} (hx : |x| ≤ 1 / 4) :
    witnessGenerating x (1 / 2) = (x + 55) / (64 * (5 / 4 - x)) :=
  (witness_series_half hx).tsum_eq

private theorem witness_series_zero (x : ℝ) :
    HasSum (fun n : ℕ => (0 : ℝ) ^ n / pochhammer 0 0 n * witnessAW x n) 1 := by
  have h := hasSum_single (f := fun n : ℕ => (0 : ℝ) ^ n / pochhammer 0 0 n * witnessAW x n)
    0 (fun n hn => by simp [zero_pow hn])
  simpa only [pow_zero, pochhammer_q_q_at_zero, div_one, one_mul, witnessAW_zero] using h

private theorem witness_generating_zero (x : ℝ) : witnessGenerating x 0 = 1 :=
  (witness_series_zero x).tsum_eq

/-- The difference quotient in Remark 3. -/
noncomputable def jackson (q : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f (q * t) - f t) / (t * (q - 1))

private theorem jackson_zero_half (f : ℝ → ℝ) :
    jackson 0 f (1 / 2) = 2 * (f (1 / 2) - f 0) := by
  norm_num [jackson]
  ring

private theorem no_polynomial_problem1_on_quarter :
    ¬ ∃ p : ℝ[X], ∀ x : ℝ, |x| ≤ 1 / 4 →
      jackson 0 (witnessGenerating x) (1 / 2) =
        p.eval x * witnessGenerating x (1 / 2) := by
  rintro ⟨p, hp⟩
  apply no_polynomial_cleared
  refine ⟨p, fun x hx => ?_⟩
  have h := hp x hx
  rw [jackson_zero_half, witness_generating_half hx, witness_generating_zero] at h
  have hd : (5 - x * 4 : ℝ) ≠ 0 := by linarith [(abs_le.mp hx).2]
  field_simp [hd] at h
  nlinarith only [h]

/-- Remark 3's iterates, with the value at zero supplied by the power-series rule (3.1). -/
noncomputable def jacksonIterate (a b c d q x : ℝ) : ℕ → ℝ → ℝ
  | 0 => generating a b c d q x
  | k + 1 => fun t =>
      if t = 0 then askeyWilson a b c d q x (k + 1) / (1 - q) ^ (k + 1)
      else jackson q (jacksonIterate a b c d q x k) t

/-- The generating function is defined at every argument used through order `n`. -/
def SeriesDefinedThrough (a b c d q x t : ℝ) (n : ℕ) : Prop :=
  ∀ j ≤ n, Summable (seriesTerm a b c d q x (q ^ j * t))

/-- A three-term polynomial recurrence with unspecified coefficients and initial member. -/
def ThreeTermRecurrence (p : ℕ → ℝ[X]) : Prop :=
  ∃ previous : ℝ[X], ∃ α β γ : ℕ → ℝ,
    (∀ n, α n ≠ 0) ∧ (∀ n, γ (n + 1) ≠ 0) ∧
    ∀ n, p (n + 1) = (C (α n) * X + C (β n)) * p n -
      C (γ n) * (if n = 0 then previous else p (n - 1))

/-- Problem 1 for the real generating series in §3 of the author's v2. -/
def claim : Prop :=
  ∀ a b c d q t : ℝ, -1 < q → q < 1 → |t| < 1 →
    (∀ n i : ℕ, i ≤ n → connectionDenom a b c d q n i ≠ 0) →
    ∃ p : ℕ → ℝ[X], ThreeTermRecurrence p ∧
      ∀ (n : ℕ) (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
        SeriesDefinedThrough a b c d q x t n →
        jacksonIterate a b c d q x n t = (p n).eval x * generating a b c d q x t

private theorem witness_series_defined {x : ℝ} (hx : |x| ≤ 1 / 4) :
    SeriesDefinedThrough (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 x (1 / 2) 1 := by
  intro j hj
  cases j with
  | zero =>
    rw [pow_zero, one_mul]
    exact (witness_series_half hx).summable
  | succ k =>
    rw [zero_pow (Nat.succ_ne_zero k), zero_mul]
    exact (witness_series_zero x).summable

/-- At admissible parameters the order-one identity already fails for every polynomial. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨p, _, hp⟩ := h (1 / 2) (1 / 2) (-1 / 2) (-1 / 2) 0 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (fun _ _ hi => witness_denom_nonzero hi)
  apply no_polynomial_problem1_on_quarter
  refine ⟨p 1, fun x hx => ?_⟩
  have hinterval : x ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  have heq := hp 1 x hinterval (witness_series_defined hx)
  simp only [jacksonIterate, ite_eq_right (by norm_num : (1 / 2 : ℝ) ≠ 0)] at heq
  exact heq

end D5.S3.Analysis.SzablowskiProblem1Refutation
