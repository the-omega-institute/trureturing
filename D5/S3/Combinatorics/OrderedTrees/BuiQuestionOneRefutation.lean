/- GID: D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics, mathlib/module/Mathlib.Data.Tree.Basic]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.claim; result=D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.result; claim=D5/S3/Combinatorics/OrderedTrees/BuiQuestionOneRefutation.claim
   digest: An attained bilinear-tree maximum with growth rate one fails every two-sided power order. -/

/-
admission_basis: escape-witness
result: proof_shape: content
escape_witness: dyadic_maximum gives the attained maximum 1 + k at 2^k leaves.
The logarithmic bound on every bracketing and complete-tree attainment supply the dyadic
values used to rule out both nonpositive and positive exponents.
The public result is the designated refutation result (basis=refutes) and is exempt
from four-slot escape registration (CLAUDE.md §3.9).
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Tree.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Exact power order for bilinear tree growth

Vuong Bui, *Growth of bilinear maps II: Bounds and orders*, arXiv:2110.15060v4,
Question 1 and Section 2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set Topology
open scoped BigOperators

namespace D5.S3.Combinatorics.OrderedTrees.BuiQuestionOneRefutation

noncomputable section

/-- Evaluate a full ordered binary tree by placing the seed at each leaf and applying
the coefficient tensor at every internal node. -/
private def evaluate {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) (s : Fin d → ℝ) :
    BinaryTree Unit → Fin d → ℝ
  | .nil => s
  | .node _ left right => fun k =>
    ∑ i : Fin d, ∑ j : Fin d, c k i j * evaluate c s left i * evaluate c s right j

/-- All coordinates obtained on all bracketings of exactly `n` copies of the seed. -/
private def coordinatesAt {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ)
    (s : Fin d → ℝ) (n : ℕ) : Set ℝ :=
  {v | ∃ t : BinaryTree Unit, t.numLeaves = n ∧ ∃ k : Fin d, evaluate c s t k = v}

private def AttainsMaxima {d : ℕ} (c : Fin d → Fin d → Fin d → ℝ) (s : Fin d → ℝ)
    (g : ℕ → ℝ) : Prop :=
  ∀ n, 0 < n → IsGreatest (coordinatesAt c s n) (g n)

/-- The universal comparison in Bui's Question 1, on positive leaf counts. -/
def claim : Prop :=
  ∀ (d : ℕ) (c : Fin d → Fin d → Fin d → ℝ) (s : Fin d → ℝ),
    0 < d → (∀ k, 0 < s k) → (∀ k i j, 0 ≤ c k i j) →
    ∃ (g : ℕ → ℝ) (rate : ℝ), AttainsMaxima c s g ∧
      Tendsto (fun n : ℕ => g n ^ (1 / (n : ℝ))) atTop (𝓝 rate) ∧
      ∃ r a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ, 0 < n →
        a * (n : ℝ) ^ r * rate ^ n ≤ g n ∧ g n ≤ b * (n : ℝ) ^ r * rate ^ n

private def seed : Fin 2 → ℝ := fun _ => 1

private def coefficients (k i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 0 then 1 else if k = 1 ∧ i ≠ j then 1 / 2 else 0

private theorem coefficients_nonneg (k i j : Fin 2) : 0 ≤ coefficients k i j := by
  unfold coefficients
  split_ifs <;> norm_num

private def product (x y : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * y.1, x.1 * y.1 + (x.2 * y.1 + x.1 * y.2) / 2)

private def eval : BinaryTree Unit → ℝ × ℝ
  | .nil => (1, 1)
  | .node _ left right => product (eval left) (eval right)

private def score (t : BinaryTree Unit) : ℝ := max (eval t).1 (eval t).2

private def complete : ℕ → BinaryTree Unit
  | 0 => .nil
  | k + 1 => .node () (complete k) (complete k)

private theorem eval_fst (t : BinaryTree Unit) : (eval t).1 = 1 := by
  induction t <;> simp_all [eval, product]

private theorem eval_fork_snd (left right : BinaryTree Unit) :
    (eval (.node () left right)).2 = 1 + ((eval left).2 + (eval right).2) / 2 := by
  simp [eval, product, eval_fst]

private theorem eval_snd_ge_one (t : BinaryTree Unit) : 1 ≤ (eval t).2 := by
  induction t with
  | nil => simp [eval]
  | node _ left right ihLeft ihRight =>
    rw [eval_fork_snd]
    linarith

private theorem score_eq (t : BinaryTree Unit) : score t = (eval t).2 := by
  rw [score, eval_fst, max_eq_right (eval_snd_ge_one t)]

private theorem score_le_leaves (t : BinaryTree Unit) : score t ≤ t.numLeaves := by
  rw [score_eq]
  induction t with
  | nil => simp [eval, BinaryTree.numLeaves]
  | node _ left right ihLeft ihRight =>
    rw [eval_fork_snd, BinaryTree.numLeaves, Nat.cast_add]
    linarith [eval_snd_ge_one left, eval_snd_ge_one right]

private theorem score_le_log (t : BinaryTree Unit) :
    score t ≤ 1 + Real.log t.numLeaves / Real.log 2 := by
  rw [score_eq]
  induction t with
  | nil => simp [eval, BinaryTree.numLeaves]
  | node _ left right ihLeft ihRight =>
    have hl : (0 : ℝ) < left.numLeaves := by exact_mod_cast BinaryTree.numLeaves_pos left
    have hr : (0 : ℝ) < right.numLeaves := by exact_mod_cast BinaryTree.numLeaves_pos right
    have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hAMGM : (2 * (left.numLeaves : ℝ)) * (2 * (right.numLeaves : ℝ)) ≤
        ((left.numLeaves : ℝ) + (right.numLeaves : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((left.numLeaves : ℝ) - (right.numLeaves : ℝ))]
    have hLog := Real.log_le_log (by positivity) hAMGM
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hl.ne', Real.log_mul (by norm_num) hr.ne',
      Real.log_pow] at hLog
    have havg : (2 * Real.log 2 + Real.log left.numLeaves + Real.log right.numLeaves) /
        Real.log 2 ≤ 2 * Real.log ((left.numLeaves : ℝ) + (right.numLeaves : ℝ)) /
        Real.log 2 := by
      apply div_le_div_of_nonneg_right _ h2.le
      push_cast at hLog
      linarith
    simp only [add_div, mul_div_assoc, div_self h2.ne', mul_one] at havg
    rw [eval_fork_snd, BinaryTree.numLeaves, Nat.cast_add]
    linarith

private theorem complete_leaves (k : ℕ) : (complete k).numLeaves = 2 ^ k := by
  induction k with
  | zero => simp [complete, BinaryTree.numLeaves]
  | succ k ih => simp [complete, BinaryTree.numLeaves, ih, pow_succ, mul_two]

private theorem complete_score (k : ℕ) : score (complete k) = 1 + (k : ℝ) := by
  simp only [score_eq]
  induction k with
  | zero => simp [complete, eval]
  | succ k ih =>
    rw [complete, eval_fork_snd, ih, Nat.cast_succ]
    ring

private def scoresAt (n : ℕ) : Set ℝ := {v | ∃ t, t.numLeaves = n ∧ score t = v}

private def MatchesMaxima (g : ℕ → ℝ) : Prop :=
  ∀ n, 0 < n → IsGreatest (scoresAt n) (g n)

private def comb : ℕ → BinaryTree Unit
  | 0 => .nil
  | k + 1 => .node () .nil (comb k)

private theorem comb_leaves (k : ℕ) : (comb k).numLeaves = k + 1 := by
  induction k <;> simp_all [comb, BinaryTree.numLeaves, Nat.add_comm]

private def bracketsOfHeightAtMost : ℕ → Finset (BinaryTree Unit)
  | 0 => {.nil}
  | k + 1 => insert .nil
    (((bracketsOfHeightAtMost k).product (bracketsOfHeightAtMost k)).image
      (fun p => .node () p.1 p.2))

private theorem mem_bracketsOfHeightAtMost (t : BinaryTree Unit) (k : ℕ) (hk : t.numLeaves ≤ k) :
    t ∈ bracketsOfHeightAtMost k := by
  induction t generalizing k with
  | nil => cases k <;> simp [bracketsOfHeightAtMost]
  | node _ left right ihLeft ihRight =>
    have hLeft := BinaryTree.numLeaves_pos left
    have hRight := BinaryTree.numLeaves_pos right
    rw [BinaryTree.numLeaves] at hk
    cases k with
    | zero => omega
    | succ k =>
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(left, right), Finset.mk_mem_product (ihLeft k (by omega))
          (ihRight k (by omega)), rfl⟩)

private theorem exists_matchesMaxima : ∃ g, MatchesMaxima g := by
  classical
  have h : ∀ n : ℕ, ∃ x, 0 < n → IsGreatest (scoresAt n) x := by
    intro n
    by_cases hn : 0 < n
    · let candidates := (bracketsOfHeightAtMost n).filter (fun t => t.numLeaves = n)
      have hcomb : (comb (n - 1)).numLeaves = n := by rw [comb_leaves]; omega
      obtain ⟨winner, hw, hmax⟩ := Finset.exists_max_image candidates score
        ⟨comb (n - 1), Finset.mem_filter.mpr
          ⟨mem_bracketsOfHeightAtMost _ _ hcomb.le, hcomb⟩⟩
      refine ⟨score winner, fun _ => ⟨⟨winner, (Finset.mem_filter.mp hw).2, rfl⟩, ?_⟩⟩
      intro value hv
      obtain ⟨t, ht, rfl⟩ := hv
      exact hmax t (Finset.mem_filter.mpr ⟨mem_bracketsOfHeightAtMost t n ht.le, ht⟩)
    · exact ⟨0, fun hp => (hn hp).elim⟩
  choose g hg using h
  exact ⟨g, hg⟩

private theorem dyadic_maximum {g : ℕ → ℝ} (hg : MatchesMaxima g) (k : ℕ) :
    g (2 ^ k) = 1 + (k : ℝ) := by
  have hm := hg (2 ^ k) (by positivity)
  have hw : 1 + (k : ℝ) ∈ scoresAt (2 ^ k) :=
    ⟨complete k, complete_leaves k, complete_score k⟩
  obtain ⟨t, ht, hv⟩ := hm.1
  have h := score_le_log t
  rw [ht, hv, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  rw [mul_div_assoc, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    mul_one] at h
  exact le_antisymm h (hm.2 hw)

private theorem growth_rate {g : ℕ → ℝ} (hg : MatchesMaxima g) :
    Tendsto (fun n : ℕ => g n ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have hb : ∀ᶠ n : ℕ in atTop, 1 ≤ g n ∧ g n ≤ (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    obtain ⟨t, ht, hv⟩ := (hg n hn).1
    have hLower := eval_snd_ge_one t
    rw [← score_eq, hv] at hLower
    have hUpper := score_le_leaves t
    rw [ht, hv] at hUpper
    exact ⟨hLower, hUpper⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop) ?_ ?_
  · filter_upwards [hb] with n hn
    calc
      (1 : ℝ) = (1 : ℝ) ^ (1 / (n : ℝ)) := (Real.one_rpow _).symm
      _ ≤ g n ^ (1 / (n : ℝ)) := Real.rpow_le_rpow zero_le_one hn.1 (by positivity)
  · filter_upwards [hb] with n hn
    exact Real.rpow_le_rpow (zero_le_one.trans hn.1) hn.2 (by positivity)

private theorem no_eventual_power_bounds {g : ℕ → ℝ} (hg : MatchesMaxima g) :
    ¬ ∃ r a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) ^ r ≤ g n ∧ g n ≤ b * (n : ℝ) ^ r := by
  rintro ⟨r, a, b, ha, hb, hbounds⟩
  have hTwo : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  by_cases hr : r ≤ 0
  · have hEventually := hTwo.eventually hbounds
    have hUpper : ∀ᶠ k : ℕ in atTop, (k : ℝ) ≤ b := by
      filter_upwards [hEventually] with k hk
      simp only [dyadic_maximum hg, Nat.cast_pow, Nat.cast_ofNat] at hk
      have hbase : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hpow : ((2 : ℝ) ^ k) ^ r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase hr
      linarith [mul_le_mul_of_nonneg_left hpow hb.le]
    obtain ⟨k, hle, hlt⟩ := (hUpper.and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b))).exists
    exact (not_lt_of_ge hle) hlt
  · have hr' : 0 < r := lt_of_not_ge hr
    have hLog : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤
        (a * Real.log 2 / 4) * ‖x ^ r‖ :=
      (isLittleO_log_rpow_atTop hr').bound (by positivity)
    have hExp : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop := by
      exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hFalse : ∀ᶠ k : ℕ in atTop, False := by
      filter_upwards [hTwo.eventually hbounds, hExp.eventually hLog,
        eventually_ge_atTop (1 : ℕ)] with k hk hl hk1
      simp only [dyadic_maximum hg, Nat.cast_pow, Nat.cast_ofNat] at hk
      simp only [Real.norm_eq_abs, Real.log_pow] at hl
      have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hp : 0 < ((2 : ℝ) ^ k) ^ r := Real.rpow_pos_of_pos (by positivity) _
      rw [abs_of_nonneg (by positivity), abs_of_pos hp] at hl
      have hl' : (k : ℝ) ≤ a * ((2 : ℝ) ^ k) ^ r / 4 := by
        apply (le_of_mul_le_mul_right _ h2)
        calc
          (k : ℝ) * Real.log 2 ≤ (a * Real.log 2 / 4) * ((2 : ℝ) ^ k) ^ r := hl
          _ = (a * ((2 : ℝ) ^ k) ^ r / 4) * Real.log 2 := by ring
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith [hk.1]
    exact hFalse.exists.choose_spec


private theorem evaluate_coordinates (t : BinaryTree Unit) :
    evaluate coefficients seed t 0 = (eval t).1 ∧
      evaluate coefficients seed t 1 = (eval t).2 := by
  induction t with
  | nil => simp [evaluate, seed, eval]
  | node value left right ihLeft ihRight =>
    have hLeft₀ := ihLeft.1
    have hLeft₁ := ihLeft.2
    have hRight₀ := ihRight.1
    have hRight₁ := ihRight.2
    constructor
    · simp [evaluate, eval, product, Fin.sum_univ_two, coefficients,
        hLeft₀, hRight₀]
    · simp [evaluate, eval, product, Fin.sum_univ_two, coefficients,
        hLeft₀, hLeft₁, hRight₀, hRight₁]
      ring

private theorem attainsMaxima_of_matches {g : ℕ → ℝ} (hg : MatchesMaxima g) :
    AttainsMaxima coefficients seed g := by
  intro n hn
  obtain ⟨⟨t, ht, hscore⟩, hmax⟩ := hg n hn
  refine ⟨⟨t, ht, 1, (evaluate_coordinates t).2.trans ((score_eq t).symm.trans hscore)⟩, ?_⟩
  rintro v ⟨u, hu, k, rfl⟩
  apply le_trans _ (hmax ⟨u, hu, rfl⟩)
  fin_cases k
  · change evaluate coefficients seed u 0 ≤ score u
    rw [(evaluate_coordinates u).1, eval_fst, score_eq]
    exact eval_snd_ge_one u
  · change evaluate coefficients seed u 1 ≤ score u
    rw [(evaluate_coordinates u).2, ← score_eq]

/-- The fixed positive seed and nonnegative tensor defeat even eventual bounds at their
attained maximum's growth rate. -/
private theorem counterexample :
    ∃ g : ℕ → ℝ, AttainsMaxima coefficients seed g ∧
      Tendsto (fun n : ℕ => g n ^ (1 / (n : ℝ))) atTop (𝓝 1) ∧
      ¬ ∃ r a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
        a * (n : ℝ) ^ r ≤ g n ∧ g n ≤ b * (n : ℝ) ^ r := by
  obtain ⟨g, hg⟩ := exists_matchesMaxima
  exact ⟨g, attainsMaxima_of_matches hg, growth_rate hg, no_eventual_power_bounds hg⟩

/-- Bui's Question 1 has a negative answer for the maximum over all binary bracketings. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨g, hg, hrate, hno⟩ := counterexample
  obtain ⟨f, rate, hf, hlimit, r, a, b, ha, hb, hbounds⟩ :=
    h 2 coefficients seed (by decide) (fun _ => zero_lt_one) coefficients_nonneg
  have heq : f =ᶠ[atTop] g := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (hf n hn).unique (hg n hn)
  have hRoots : (fun n : ℕ => g n ^ (1 / (n : ℝ))) =ᶠ[atTop]
      (fun n : ℕ => f n ^ (1 / (n : ℝ))) :=
    heq.mono fun n hn => congrArg (fun x : ℝ => x ^ (1 / (n : ℝ))) hn.symm
  have hrate_eq : rate = 1 := tendsto_nhds_unique hlimit (hrate.congr' hRoots)
  apply hno
  refine ⟨r, a, b, ha, hb, ?_⟩
  filter_upwards [heq, eventually_gt_atTop (0 : ℕ)] with n he hn
  simpa [he, hrate_eq] using hbounds n hn

end

end D5.S3.Combinatorics.OrderedTrees.BuiQuestionOneRefutation
