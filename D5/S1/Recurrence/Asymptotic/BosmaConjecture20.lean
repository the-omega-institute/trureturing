/- GID: D5/S1/Recurrence/Asymptotic/BosmaConjecture20
   generality: I
   mirror-B: D5/B/S1/Recurrence/Asymptotic/BosmaConjecture20
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The unique positive metallic-mean tail is the limit of ordinary truncations and has the prescribed Beatty floor. -/

import D5.S1.Recurrence.ContinuedFractionTailBeattyRefutation
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Bosma–Dekking–Steiner's continued-fraction conjecture

Conjecture 20 in Fokkink and Joshi, *On Cloitre’s hiccup sequences*,
arXiv:2507.16956v4. The terminal index of a depth `k` truncation from
index `n` is `n+k`.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S1.Recurrence.Asymptotic.BosmaConjecture20

open Filter
open scoped Topology
open D5.S0.Asymptotics.MetallicFamily (metallicValue metallic_family_value)
open D5.S1.Recurrence.ContinuedFractionTailBeattyRefutation (IsTail)

private abbrev a (u : ℕ) : ℝ := metallicValue u

private def discriminantRoot (u : ℕ) : ℝ := 2 * a u - u

private def c (u : ℕ) : ℝ := (a u - 1) / discriminantRoot u

/-- The line inside the floor in Conjecture 20. -/
def beattyLine (u n : ℕ) : ℝ := a u * n - (a u + 1) / discriminantRoot u

/-- The additive upper error in the invariant interval. -/
private def errorBound (u n : ℕ) : ℝ := c u ^ 2 / (a u * ((n : ℝ) + c u))

/-- The partial denominator at index `n` in Equation (11). -/
def base (u n : ℕ) : ℝ := (n : ℝ) * u - 1

private def step (u n : ℕ) (y : ℝ) : ℝ := base u n + (n : ℝ) ^ 2 / y

private def ratio (u : ℕ) : ℝ := 1 / ((u : ℝ) * a u)

variable {u : ℕ}

private theorem a_pos (u : ℕ) : 0 < a u := by
  unfold a
  rw [(metallic_family_value u).1]
  exact div_pos
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg u) (Real.sqrt_pos.2 (by positivity)))
    (by norm_num)

private theorem a_sq (u : ℕ) : a u ^ 2 = (u : ℝ) * a u + 1 := by
  have h := (div_eq_iff (a_pos u).ne').mp (metallic_family_value u).2
  nlinarith only [h]

private theorem u_lt_a (u : ℕ) : (u : ℝ) < a u := by
  have h : 0 < 1 / a u := one_div_pos.mpr (a_pos u)
  rw [(metallic_family_value u).2] at h
  linarith

private theorem one_lt_a (hu : 1 ≤ u) : 1 < a u :=
  lt_of_le_of_lt (by exact_mod_cast hu) (u_lt_a u)

private theorem discriminantRoot_pos (hu : 1 ≤ u) : 0 < discriminantRoot u := by
  unfold discriminantRoot
  linarith [one_lt_a hu, u_lt_a u]

private theorem c_pos (hu : 1 ≤ u) : 0 < c u :=
  div_pos (sub_pos.mpr (one_lt_a hu)) (discriminantRoot_pos hu)

private theorem c_lt_one (hu : 1 ≤ u) : c u < 1 := by
  unfold c
  apply (div_lt_iff₀ (discriminantRoot_pos hu)).2
  unfold discriminantRoot
  linarith [u_lt_a u]

private theorem c_mul_discriminantRoot (hu : 1 ≤ u) :
    c u * discriminantRoot u = a u - 1 :=
  div_mul_cancel₀ _ (discriminantRoot_pos hu).ne'

private theorem beattyLine_succ (hu : 1 ≤ u) (n : ℕ) :
    beattyLine u (n + 1) = a u * ((n : ℝ) + c u) := by
  have hD : a u * discriminantRoot u = a u ^ 2 + 1 := by
    unfold discriminantRoot
    nlinarith only [a_sq u]
  have hc := c_mul_discriminantRoot hu
  have hoffset : (a u + 1) / discriminantRoot u = a u - a u * c u := by
    apply (div_eq_iff (discriminantRoot_pos hu).ne').2
    linear_combination -hD + a u * hc
  rw [beattyLine, Nat.cast_add, Nat.cast_one, hoffset]
  ring

private theorem beattyLine_eq_base_add (hu : 1 ≤ u) (n : ℕ) :
    beattyLine u n = base u n + ((n : ℝ) - c u) / a u := by
  have hD : a u * (a u + 1 - discriminantRoot u) = a u - 1 := by
    unfold discriminantRoot
    nlinarith only [a_sq u]
  have hc := c_mul_discriminantRoot hu
  have hoffset : a u * ((a u + 1) / discriminantRoot u) = a u + c u := by
    rw [← mul_div_assoc]
    apply (div_eq_iff (discriminantRoot_pos hu).ne').2
    linear_combination hD - hc
  have hreciprocal : (a u - u) * a u = 1 := by
    nlinarith only [a_sq u]
  suffices h : beattyLine u n - base u n = ((n : ℝ) - c u) / a u by
    linarith only [h]
  apply (eq_div_iff (a_pos u).ne').2
  unfold beattyLine base
  linear_combination (n : ℝ) * hreciprocal - hoffset

private theorem beattyLine_pos (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    0 < beattyLine u n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one, beattyLine_succ hu]
  exact mul_pos (a_pos u) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) (c_pos hu))

private theorem errorBound_nonneg (hu : 1 ≤ u) (n : ℕ) : 0 ≤ errorBound u n := by
  unfold errorBound
  exact div_nonneg (sq_nonneg _) (mul_nonneg (a_pos u).le
    (add_nonneg (Nat.cast_nonneg n) (c_pos hu).le))

private theorem errorBound_le_one (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    errorBound u n ≤ 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := c_pos hu
  have hden : 1 ≤ a u * ((n : ℝ) + c u) := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ a u * ((n : ℝ) + c u) :=
        mul_le_mul (one_lt_a hu).le (by linarith) zero_le_one (a_pos u).le
  unfold errorBound
  apply (div_le_iff₀ (zero_lt_one.trans_le hden)).2
  rw [one_mul]
  exact (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr (c_lt_one hu).le)] :
    c u ^ 2 ≤ 1).trans hden

/-- A single backward step takes the next interval into the current one.
The lower endpoint inequality is strict. -/
private theorem step_mem_interval (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : y ∈ Set.Icc (beattyLine u (n + 1))
      (beattyLine u (n + 1) + errorBound u (n + 1))) :
    step u n y ∈ Set.Ioc (beattyLine u n) (beattyLine u n + errorBound u n) := by
  let t := y - beattyLine u (n + 1)
  let d := a u * ((n : ℝ) + c u)
  let dNext := a u * ((n : ℝ) + 1 + c u)
  let r := ((n : ℝ) - c u) / a u
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 ≤ t := sub_nonneg.mpr hy.1
  have htBand : t ≤ errorBound u (n + 1) := by
    have hyUpper := hy.2
    dsimp only [t]
    linarith only [hyUpper]
  have htBound : t ≤ c u ^ 2 / dNext := by
    simpa only [errorBound, Nat.cast_add, Nat.cast_one, dNext] using htBand
  have hd : 0 < d := mul_pos (a_pos u) (by linarith [c_pos hu])
  have hdNext : 0 < dNext := mul_pos (a_pos u) (by linarith [c_pos hu])
  have hden : 0 < d + t := add_pos_of_pos_of_nonneg hd ht
  have hr : 0 ≤ r := div_nonneg (by linarith [c_lt_one hu]) (a_pos u).le
  have hrn : r ≤ n := by
    apply (div_le_iff₀ (a_pos u)).2
    have hmul := mul_le_mul_of_nonneg_left (one_lt_a hu).le
      (zero_le_one.trans hnR)
    linarith only [hmul, (c_pos hu).le]
  have hrlt : r < dNext := by
    apply hrn.trans_lt
    have hmul := mul_le_mul_of_nonneg_right (one_lt_a hu).le
      (by linarith [c_pos hu] : 0 ≤ (n : ℝ) + 1 + c u)
    dsimp [dNext]
    linarith only [hmul, c_pos hu]
  have hnum : 0 < c u ^ 2 - r * t := by
    have hB : 0 < c u ^ 2 / dNext := div_pos (pow_pos (c_pos hu) _) hdNext
    apply sub_pos.mpr
    calc
      r * t ≤ r * (c u ^ 2 / dNext) := mul_le_mul_of_nonneg_left htBound hr
      _ < dNext * (c u ^ 2 / dNext) := mul_lt_mul_of_pos_right hrlt hB
      _ = c u ^ 2 := by
        rw [mul_comm, div_mul_cancel₀ _ hdNext.ne']
  have hyEq : y = d + t := by
    dsimp [t, d]
    rw [beattyLine_succ hu]
    ring
  have herror : step u n y - beattyLine u n = (c u ^ 2 - r * t) / (d + t) := by
    apply (eq_div_iff hden.ne').2
    rw [step, hyEq, beattyLine_eq_base_add hu n]
    change (base u n + (n : ℝ) ^ 2 / (d + t) - (base u n + r)) * (d + t) =
      c u ^ 2 - r * t
    have hdiv := div_mul_cancel₀ ((n : ℝ) ^ 2) hden.ne'
    have hrec : r * a u = (n : ℝ) - c u := div_mul_cancel₀ _ (a_pos u).ne'
    dsimp only [d] at hdiv ⊢
    linear_combination hdiv - ((n : ℝ) + c u) * hrec
  have hupper : step u n y - beattyLine u n ≤ errorBound u n := by
    rw [herror]
    change (c u ^ 2 - r * t) / (d + t) ≤ c u ^ 2 / d
    calc
      _ ≤ c u ^ 2 / (d + t) :=
        div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg hr ht)) hden.le
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hd (le_add_of_nonneg_right ht)
  have hlower : 0 < step u n y - beattyLine u n := by
    rw [herror]
    exact div_pos hnum hden
  exact ⟨sub_pos.mp hlower, by linarith only [hupper]⟩

private theorem base_nonneg (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ base u n := by
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmul := mul_le_mul hnR huR zero_le_one (zero_le_one.trans hnR)
  unfold base
  linarith only [hmul]

private theorem mul_le_base_succ (hu : 1 ≤ u) (n : ℕ) :
    (u : ℝ) * n ≤ base u (n + 1) := by
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  rw [base, Nat.cast_add, Nat.cast_one]
  nlinarith only [huR]

private theorem step_ge_base (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    base u n ≤ step u n y :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hy)

private theorem ratio_pos (hu : 1 ≤ u) : 0 < ratio u := by
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  exact one_div_pos.mpr (mul_pos (zero_lt_one.trans_le huR) (a_pos u))

private theorem ratio_lt_one (hu : 1 ≤ u) : ratio u < 1 := by
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hden : 1 < (u : ℝ) * a u := by
    calc
      1 < a u := one_lt_a hu
      _ = 1 * a u := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right huR (a_pos u).le
  unfold ratio
  exact (div_lt_iff₀ (zero_lt_one.trans hden)).2 (by rwa [one_mul])

/-- Compare a denominator from the invariant interval with an ordinary
denominator or a denominator from a positive recurrence solution. -/
private theorem step_dist_le (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) {y z : ℝ}
    (hy : a u * (n : ℝ) ≤ y) (hz : (u : ℝ) * n ≤ z) :
    dist (step u n y) (step u n z) ≤ ratio u * dist y z := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hy0 : 0 < y := (mul_pos (a_pos u) hn0).trans_le hy
  have hz0 : 0 < z := (mul_pos hu0 hn0).trans_le hz
  have hprod : ((u : ℝ) * a u) * (n : ℝ) ^ 2 ≤ y * z := by
    calc
      _ = (a u * (n : ℝ)) * ((u : ℝ) * n) := by ring
      _ ≤ _ := mul_le_mul hy hz (mul_nonneg hu0.le hn0.le) hy0.le
  have hcoef : (n : ℝ) ^ 2 / (y * z) ≤ ratio u := by
    unfold ratio
    apply (div_le_div_iff₀ (mul_pos hy0 hz0) (mul_pos hu0 (a_pos u))).2
    simpa only [one_mul, mul_comm ((n : ℝ) ^ 2)] using hprod
  have hdiff : step u n y - step u n z =
      -((n : ℝ) ^ 2 / (y * z)) * (y - z) := by
    calc
      _ = (n : ℝ) ^ 2 / y - (n : ℝ) ^ 2 / z := by unfold step; ring
      _ = _ := by rw [div_sub_div _ _ hy0.ne' hz0.ne']; ring
  rw [Real.dist_eq, Real.dist_eq, hdiff, abs_mul, abs_neg,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg hy0.le hz0.le))]
  exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

/-- At depth \(k\) the terminal seed is evaluated at \(n+k\). -/
private def backward (u : ℕ) (seed : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => seed n
  | k + 1, n => step u n (backward u seed k (n + 1))

/-- The ordinary tail truncated at index \(n+k\) ends at \((n+k)u-1\). -/
def ordinaryTruncation (u n k : ℕ) : ℝ := backward u (base u) k n

private theorem backward_line_mem (hu : 1 ≤ u) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    backward u (beattyLine u) k n ∈
      Set.Icc (beattyLine u n) (beattyLine u n + errorBound u n) := by
  induction k generalizing n with
  | zero =>
    exact ⟨le_rfl, le_add_of_nonneg_right (errorBound_nonneg hu n)⟩
  | succ k ih =>
    have h := step_mem_interval hu hn (ih (by omega : 1 ≤ n + 1))
    exact ⟨h.1.le, h.2⟩

private theorem beattyLine_mul_le (hu : 1 ≤ u) (n : ℕ) :
    a u * (n : ℝ) ≤ beattyLine u (n + 1) := by
  rw [beattyLine_succ hu]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (c_pos hu).le) (a_pos u).le

private theorem backward_line_denominator (hu : 1 ≤ u) (k n : ℕ) :
    a u * (n : ℝ) ≤ backward u (beattyLine u) k (n + 1) :=
  (beattyLine_mul_le hu n).trans (backward_line_mem hu k (n := n + 1) (by omega)).1

private theorem ordinary_ge_base (hu : 1 ≤ u) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    base u n ≤ ordinaryTruncation u n k := by
  induction k generalizing n with
  | zero => exact le_rfl
  | succ k ih =>
    change base u n ≤ step u n (ordinaryTruncation u (n + 1) k)
    have hn' : 1 ≤ n + 1 := by omega
    exact step_ge_base n ((base_nonneg hu hn').trans (ih hn'))

private theorem backward_solution_eq {s : ℕ → ℝ} (hs : IsTail u (-1) s)
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : backward u s k n = s n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change step u n (backward u s k (n + 1)) = s n
    rw [ih (by omega : 1 ≤ n + 1)]
    simpa only [step, base, sub_eq_add_neg] using (hs n hn).2.symm

private theorem solution_ge_base {s : ℕ → ℝ} (hs : IsTail u (-1) s)
    {n : ℕ} (hn : 1 ≤ n) : base u n ≤ s n := by
  have heq : s n = step u n (s (n + 1)) := by
    simpa only [step, base, sub_eq_add_neg] using (hs n hn).2
  rw [heq]
  exact step_ge_base n (hs (n + 1) (by omega)).1.le

private theorem solution_le_linear {s : ℕ → ℝ} (hu : 1 ≤ u) (hs : IsTail u (-1) s)
    {n : ℕ} (hn : 1 ≤ n) : s n ≤ ((u : ℝ) + 1) * n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hden : (n : ℝ) ≤ s (n + 1) := calc
    (n : ℝ) = 1 * n := (one_mul _).symm
    _ ≤ (u : ℝ) * n := mul_le_mul_of_nonneg_right huR hn0
    _ ≤ base u (n + 1) := mul_le_base_succ hu n
    _ ≤ s (n + 1) := solution_ge_base hs (by omega)
  have hquot : (n : ℝ) ^ 2 / s (n + 1) ≤ n := by
    apply (div_le_iff₀ (hs (n + 1) (by omega)).1).2
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hden hn0
  nlinarith only [(hs n hn).2, hquot]

/-- Propagate a comparison at index \(n+k\) to the fixed index \(n\).
The second truncation can continue for any additional number of steps. -/
private theorem backward_dist_le (hu : 1 ≤ u) (seed : ℕ → ℝ)
    (hseed : ∀ d j : ℕ, 1 ≤ j → (u : ℝ) * j ≤ backward u seed d (j + 1))
    (extra k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    dist (backward u (beattyLine u) k n) (backward u seed (k + extra) n) ≤
      ratio u ^ k * dist (beattyLine u (n + k)) (backward u seed extra (n + k)) := by
  induction k generalizing n with
  | zero => simp [backward]
  | succ k ih =>
    rw [Nat.succ_add]
    change dist (step u n (backward u (beattyLine u) k (n + 1)))
        (step u n (backward u seed (k + extra) (n + 1))) ≤
      ratio u ^ (k + 1) * dist (beattyLine u (n + (k + 1)))
        (backward u seed extra (n + (k + 1)))
    calc
      _ ≤ ratio u * dist (backward u (beattyLine u) k (n + 1))
          (backward u seed (k + extra) (n + 1)) :=
        step_dist_le hu hn (backward_line_denominator hu k n) (hseed (k + extra) n hn)
      _ ≤ ratio u * (ratio u ^ k * dist (beattyLine u (n + 1 + k))
          (backward u seed extra (n + 1 + k))) :=
        mul_le_mul_of_nonneg_left (ih (by omega : 1 ≤ n + 1)) (ratio_pos hu).le
      _ = _ := by
        rw [show n + 1 + k = n + (k + 1) by omega, pow_succ]
        ring

private theorem ratio_pow_tendsto_zero (hu : 1 ≤ u) :
    Tendsto (fun k : ℕ => ratio u ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_pos hu).le (ratio_lt_one hu)

private theorem backward_line_converges (hu : 1 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    ∃ l : ℝ, Tendsto (fun k => backward u (beattyLine u) k n) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0' (fun k => ratio u ^ k) ?_ (ratio_pow_tendsto_zero hu)
  intro k l hkl
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hkl
  have hden (d j : ℕ) (_ : 1 ≤ j) :
      (u : ℝ) * j ≤ backward u (beattyLine u) d (j + 1) :=
    (mul_le_mul_of_nonneg_right (u_lt_a u).le (Nat.cast_nonneg j)).trans
      (backward_line_denominator hu d j)
  have hnk : 1 ≤ n + k := by omega
  have hmem := backward_line_mem hu extra hnk
  have hdist : dist (beattyLine u (n + k)) (backward u (beattyLine u) extra (n + k)) ≤ 1 := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hmem.1)]
    linarith only [hmem.2, errorBound_le_one hu hnk]
  calc
    _ ≤ ratio u ^ k * dist (beattyLine u (n + k))
        (backward u (beattyLine u) extra (n + k)) :=
      backward_dist_le hu (beattyLine u) hden extra k hn
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg (ratio_pos hu).le k) hdist

private theorem linear_mul_ratio_pow_tendsto_zero (hu : 1 ≤ u) (n : ℕ) (C : ℝ) :
    Tendsto (fun k : ℕ => ratio u ^ k * (C * ((n + k : ℕ) : ℝ))) atTop (𝓝 0) := by
  have hp := (ratio_pow_tendsto_zero hu).const_mul (n : ℝ)
  have hk := tendsto_self_mul_const_pow_of_lt_one (ratio_pos hu).le (ratio_lt_one hu)
  have h := (hp.add hk).const_mul C
  simp only [mul_zero, add_zero] at h
  refine h.congr' (Eventually.of_forall (fun k => ?_))
  push_cast
  ring

private theorem backward_dist_tendsto_zero (hu : 1 ≤ u) (seed : ℕ → ℝ)
    (hseed : ∀ d j : ℕ, 1 ≤ j → (u : ℝ) * j ≤ backward u seed d (j + 1))
    (hlinear : ∀ j : ℕ, 1 ≤ j → 0 ≤ seed j ∧ seed j ≤ ((u : ℝ) + 1) * j)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun k => dist (backward u (beattyLine u) k n) (backward u seed k n))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (linear_mul_ratio_pow_tendsto_zero hu n (a u + (u : ℝ) + 1))
  intro k
  have hnk : 1 ≤ n + k := by omega
  have hx0 := beattyLine_pos hu hnk
  have hx : beattyLine u (n + k) ≤ a u * ((n + k : ℕ) : ℝ) := by
    unfold beattyLine
    exact sub_le_self _ (div_nonneg (by linarith [a_pos u]) (discriminantRoot_pos hu).le)
  obtain ⟨hseed0, hseedUpper⟩ := hlinear (n + k) hnk
  have hdist : dist (beattyLine u (n + k)) (seed (n + k)) ≤
      (a u + (u : ℝ) + 1) * ((n + k : ℕ) : ℝ) := by
    have haMul : 0 ≤ a u * ((n + k : ℕ) : ℝ) :=
      mul_nonneg (a_pos u).le (Nat.cast_nonneg _)
    have huMul : 0 ≤ ((u : ℝ) + 1) * ((n + k : ℕ) : ℝ) := by positivity
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith only [hx0, hx, hseed0, hseedUpper, haMul, huMul]
  calc
    _ ≤ ratio u ^ k * dist (beattyLine u (n + k)) (seed (n + k)) := by
      simpa only [Nat.add_zero, backward] using backward_dist_le hu seed hseed 0 k hn
    _ ≤ _ := mul_le_mul_of_nonneg_left hdist (pow_nonneg (ratio_pos hu).le _)

/-- Ordinary truncations have a limit at each positive index. The sequence
of limits lies in the invariant intervals and is the unique positive tail
sequence on the positive indices. -/
private theorem exists_tail_ordinary_limit (hu : 1 ≤ u) :
    ∃ s : ℕ → ℝ, IsTail u (-1) s ∧
      (∀ n : ℕ, 1 ≤ n →
        s n ∈ Set.Icc (beattyLine u n) (beattyLine u n + errorBound u n) ∧
        Tendsto (ordinaryTruncation u n) atTop (𝓝 (s n))) ∧
      (∀ t : ℕ → ℝ, IsTail u (-1) t → ∀ n : ℕ, 1 ≤ n → t n = s n) := by
  classical
  let s (n : ℕ) : ℝ :=
    if hn : 1 ≤ n then Classical.choose (backward_line_converges hu hn) else 0
  have hlim (n : ℕ) (hn : 1 ≤ n) :
      Tendsto (fun k => backward u (beattyLine u) k n) atTop (𝓝 (s n)) := by
    simpa only [s, dite_eq_left hn] using Classical.choose_spec (backward_line_converges hu hn)
  have hmem (n : ℕ) (hn : 1 ≤ n) :
      s n ∈ Set.Icc (beattyLine u n) (beattyLine u n + errorBound u n) :=
    ⟨ge_of_tendsto' (hlim n hn) (fun k => (backward_line_mem hu k hn).1),
      le_of_tendsto' (hlim n hn) (fun k => (backward_line_mem hu k hn).2)⟩
  have hsPos (n : ℕ) (hn : 1 ≤ n) : 0 < s n :=
    (beattyLine_pos hu hn).trans_le (hmem n hn).1
  refine ⟨s, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨hsPos n hn, ?_⟩
    have hn' : 1 ≤ n + 1 := by omega
    have hstep : Tendsto (fun k => step u n (backward u (beattyLine u) k (n + 1))) atTop
        (𝓝 (step u n (s (n + 1)))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div (hlim (n + 1) hn') (hsPos (n + 1) hn').ne')
    have hshift : Tendsto (fun k => step u n (backward u (beattyLine u) k (n + 1))) atTop
        (𝓝 (s n)) :=
      (tendsto_add_atTop_iff_nat (f := fun k => backward u (beattyLine u) k n) 1).2 (hlim n hn)
    simpa only [step, base, sub_eq_add_neg] using tendsto_nhds_unique hshift hstep
  · intro n hn
    refine ⟨hmem n hn, (hlim n hn).congr_dist ?_⟩
    change Tendsto (fun k =>
      dist (backward u (beattyLine u) k n) (backward u (base u) k n)) atTop (𝓝 0)
    apply backward_dist_tendsto_zero hu (base u) ?_ ?_ hn
    · intro d j _
      exact (mul_le_base_succ hu j).trans (ordinary_ge_base hu d (n := j + 1) (by omega))
    · intro j hj
      refine ⟨base_nonneg hu hj, ?_⟩
      unfold base
      nlinarith only [Nat.cast_nonneg (α := ℝ) j]
  · intro t ht n hn
    have hden (d j : ℕ) (_ : 1 ≤ j) : (u : ℝ) * j ≤ backward u t d (j + 1) := by
      have hj : 1 ≤ j + 1 := by omega
      rw [backward_solution_eq ht d hj]
      exact (mul_le_base_succ hu j).trans (solution_ge_base ht hj)
    have hzero := backward_dist_tendsto_zero hu t hden
      (fun j hj => ⟨(ht j hj).1.le, solution_le_linear hu ht hj⟩) hn
    have htrunc (k : ℕ) : backward u t k n = t n := backward_solution_eq ht k hn
    have hconst : Tendsto (fun _ : ℕ => t n) atTop (𝓝 (s n)) := by
      apply (hlim n hn).congr_dist
      simpa only [htrunc] using hzero
    exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- The positive backward recurrence is equivalent to the forward
recurrence stated in Conjecture 20. -/
private theorem isTail_iff_forward (s : ℕ → ℝ) :
    IsTail u (-1) s ↔ ∀ n : ℕ, 1 ≤ n →
      0 < s n ∧ s (n + 1) = (n : ℝ) ^ 2 / (s n - base u n) := by
  constructor
  · intro hs n hn
    have hp := (hs (n + 1) (by omega)).1
    have heq := (hs n hn).2
    have hd : s n - base u n = (n : ℝ) ^ 2 / s (n + 1) := by
      unfold base
      linarith only [heq]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hdPos : 0 < s n - base u n := by
      rw [hd]
      exact div_pos (pow_pos hn0 _) hp
    refine ⟨(hs n hn).1, (eq_div_iff hdPos.ne').2 ?_⟩
    rw [hd, mul_comm, div_mul_cancel₀ _ hp.ne']
  · intro hs n hn
    have hp := (hs (n + 1) (by omega)).1
    have heq := (hs n hn).2
    have hd : s n - base u n ≠ 0 := by
      intro hz
      rw [hz, div_zero] at heq
      exact hp.ne' heq
    have hcross := (eq_div_iff hd).1 heq
    have hsub : s n - base u n = (n : ℝ) ^ 2 / s (n + 1) :=
      (eq_div_iff hp.ne').2 ((mul_comm _ _).trans hcross)
    refine ⟨(hs n hn).1, ?_⟩
    unfold base at hsub
    linarith only [hsub]

/-- Exactly one starting value has a positive forward orbit in Conjecture 20. -/
private theorem existsUnique_positive_initial (hu : 1 ≤ u) :
    ∃! x : ℝ, ∃ s : ℕ → ℝ, s 1 = x ∧
      ∀ n : ℕ, 1 ≤ n →
        0 < s n ∧ s (n + 1) = (n : ℝ) ^ 2 / (s n - base u n) := by
  obtain ⟨s, hs, _, hunique⟩ := exists_tail_ordinary_limit hu
  refine ⟨s 1, ⟨s, rfl, (isTail_iff_forward s).1 hs⟩, ?_⟩
  rintro x ⟨t, rfl, ht⟩
  exact hunique t ((isTail_iff_forward t).2 ht) 1 le_rfl

/-- The product of the two real factors is an integer plus `u / D²`. -/
private theorem quadratic_norm (u n : ℕ) (k : ℤ) {a D c : ℝ}
    (ha : a * (a - (u : ℝ)) = 1) (hD : D = 2 * a - (u : ℝ)) (hD0 : D ≠ 0)
    (hc : c = (a - 1) / D) :
    (a * (k : ℝ) - (n : ℝ) + c) * (-(a - (u : ℝ)) * (k : ℝ) - (n : ℝ) + 1 - c) =
      (((n : ℤ) * ((n : ℤ) - 1) - k * (k - 1) - (u : ℤ) * k * (n : ℤ) : ℤ) : ℝ) +
        (u : ℝ) / D ^ 2 := by
  have hcD : c * D = a - 1 := (eq_div_iff hD0).mp hc
  have hlinear : a - (a + (a - (u : ℝ))) * c = 1 := by
    linear_combination -hcD + c * hD
  have hconstant : c * (1 - c) = (u : ℝ) / D ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hD0)).mpr
    calc
      c * (1 - c) * D ^ 2 = (c * D) * (D - c * D) := by ring
      _ = (u : ℝ) := by
        rw [hcD, hD]
        linear_combination ha
  push_cast
  linear_combination -((k : ℝ) ^ 2) * ha + (k : ℝ) * hlinear + hconstant

/-- Even the closed upper endpoint lies strictly below the next integer. -/
private theorem upper_endpoint_lt_next_integer (u n : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n) :
    beattyLine u n + errorBound u n < (⌊beattyLine u n⌋ : ℝ) + 1 := by
  let a := metallicValue u
  let b := a - (u : ℝ)
  let D := discriminantRoot u
  let c := D5.S1.Recurrence.Asymptotic.BosmaConjecture20.c u
  let x := beattyLine u n
  have ha : 1 < a := one_lt_a hu
  have ha0 : 0 < a := a_pos u
  have hrecip : 1 / a = b := (metallic_family_value u).2
  have hab : a * b = 1 := by
    rw [mul_comm a b]
    exact ((div_eq_iff ha0.ne').mp hrecip).symm
  have hb0 : 0 < b := by
    rw [← hrecip]
    exact one_div_pos.mpr ha0
  have hb1 : b < 1 := by
    rw [← hrecip]
    exact (div_lt_iff₀ ha0).mpr (by simpa only [one_mul] using ha)
  have hDsum : D = a + b := by
    change 2 * a - (u : ℝ) = a + (a - (u : ℝ))
    ring
  have hD0 : 0 < D := discriminantRoot_pos hu
  have hcdef : c = (a - 1) / D := rfl
  have hc0 : 0 < c := c_pos hu
  have hc1 : c < 1 := c_lt_one hu

  let baseInt : ℤ := (n : ℤ) * (u : ℤ) - 1
  let m : ℤ := ⌊x⌋ + 1
  let k : ℤ := m - baseInt
  have hx : x = (baseInt : ℝ) + ((n : ℝ) - c) * b := by
    change beattyLine u n = _
    have hbaseCast : base u n = (baseInt : ℝ) := by
      simp only [base, baseInt, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
    rw [beattyLine_eq_base_add hu n, hbaseCast]
    change (baseInt : ℝ) + ((n : ℝ) - c) / a = _
    rw [div_eq_mul_one_div, hrecip]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnc : 0 < (n : ℝ) - c := by linarith only [hnR, hc1]
  have hbase : (baseInt : ℝ) ≤ x := by
    rw [hx]
    exact le_add_of_nonneg_right (mul_nonneg hnc.le hb0.le)
  have hbaseUpper : x < ((baseInt + (n : ℤ) : ℤ) : ℝ) := by
    have hmul : ((n : ℝ) - c) * b < (n : ℝ) - c := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hb1 hnc
    rw [hx, Int.cast_add, Int.cast_natCast]
    linarith only [hmul, hc0]
  have hk : 1 ≤ k ∧ k ≤ (n : ℤ) := by
    have hlower : baseInt ≤ ⌊x⌋ := Int.le_floor.mpr hbase
    have hupper : ⌊x⌋ < baseInt + (n : ℤ) := Int.floor_lt.mpr hbaseUpper
    dsimp only [k, m]
    constructor <;> omega
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkUpper : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
  have hmCast : (m : ℝ) = (⌊x⌋ : ℝ) + 1 := by simp only [m, Int.cast_add, Int.cast_one]
  have hm : x < (m : ℝ) := by
    rw [hmCast]
    exact Int.lt_floor_add_one x

  -- `S` is the negative of the conjugate factor, so `R * S` is positive.
  let R := a * ((m : ℝ) - x)
  let S := b * (k : ℝ) + (n : ℝ) - 1 + c
  have hR : R = a * (k : ℝ) - (n : ℝ) + c := by
    dsimp only [R, k]
    rw [Int.cast_sub, hx]
    linear_combination (c - (n : ℝ)) * hab
  have hR0 : 0 < R := mul_pos ha0 (sub_pos.mpr hm)
  have hS0 : 0 < S := by
    dsimp only [S]
    linarith only [mul_pos hb0 hk0, hnR, hc0]
  have hSlt : S < (n : ℝ) * (1 + b) := by
    have hbk := mul_le_mul_of_nonneg_left hkUpper hb0.le
    dsimp only [S]
    rw [mul_add, mul_one, mul_comm (n : ℝ) b]
    linarith only [hbk, hc1]

  let z : ℤ := (n : ℤ) * ((n : ℤ) - 1) - k * (k - 1) - (u : ℤ) * k * (n : ℤ)
  have hproduct : -(R * S) = (z : ℝ) + (u : ℝ) / D ^ 2 := by
    calc
      -(R * S) = (a * (k : ℝ) - (n : ℝ) + c) * (-b * (k : ℝ) - (n : ℝ) + 1 - c) := by
        rw [hR]
        dsimp only [S]
        ring
      _ = _ := quadratic_norm u n k hab rfl hD0.ne' hcdef
  have hDsq : 0 < D ^ 2 := pow_pos hD0 2
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hNormNeg : -(R * S) < 0 := neg_lt_zero.mpr (mul_pos hR0 hS0)
  have hzNeg : (z : ℝ) < 0 := by
    linarith only [hproduct, hNormNeg, div_pos huR hDsq]
  -- A negative integer is at most `-1`.
  have hzInt : z < 0 := by exact_mod_cast hzNeg
  have hz : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
  have hNormLower : 1 - (u : ℝ) / D ^ 2 ≤ R * S := by
    linarith only [hproduct, hz]

  have hmargin : c ^ 2 * (1 + b) < 1 - (u : ℝ) / D ^ 2 := by
    have hidentity : D ^ 2 - (u : ℝ) - (a - 1) ^ 2 * (1 + b) = 3 + b ^ 2 := by
      have huSub : (u : ℝ) = a - b := by
        dsimp only [b]
        ring
      rw [hDsum, huSub]
      linear_combination (4 - a) * hab
    have hnum : (a - 1) ^ 2 * (1 + b) < D ^ 2 - (u : ℝ) := by
      linarith only [hidentity, sq_nonneg b]
    calc
      c ^ 2 * (1 + b) = (a - 1) ^ 2 * (1 + b) / D ^ 2 := by
        rw [hcdef, div_pow, div_mul_eq_mul_div₀]
      _ < (D ^ 2 - (u : ℝ)) / D ^ 2 := (div_lt_div_iff_of_pos_right hDsq).mpr hnum
      _ = 1 - (u : ℝ) / D ^ 2 := by rw [sub_div, div_self hDsq.ne']
  have hcSq : c ^ 2 < R * (n : ℝ) := by
    apply (mul_lt_mul_iff_of_pos_right (add_pos zero_lt_one hb0)).mp
    calc
      c ^ 2 * (1 + b) < 1 - (u : ℝ) / D ^ 2 := hmargin
      _ ≤ R * S := hNormLower
      _ < R * ((n : ℝ) * (1 + b)) := mul_lt_mul_of_pos_left hSlt hR0
      _ = R * (n : ℝ) * (1 + b) := (mul_assoc _ _ _).symm
  have han : 0 < a * (n : ℝ) := mul_pos ha0 (zero_lt_one.trans_le hnR)
  have hgap : c ^ 2 / (a * (n : ℝ)) < (m : ℝ) - x := by
    apply (div_lt_iff₀ han).mpr
    calc
      c ^ 2 < R * (n : ℝ) := hcSq
      _ = ((m : ℝ) - x) * (a * (n : ℝ)) := by dsimp only [R]; ring
  have hbound : errorBound u n ≤ c ^ 2 / (a * (n : ℝ)) := by
    change c ^ 2 / (a * ((n : ℝ) + c)) ≤ _
    exact div_le_div_of_nonneg_left (sq_nonneg c) han
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc0.le) ha0.le)
  change x + errorBound u n < (⌊x⌋ : ℝ) + 1
  rw [← hmCast]
  linarith only [hbound.trans_lt hgap]

/-- Any value in the invariant interval has the prescribed Beatty floor. -/
private theorem floor_eq_of_interval (u n : ℕ) (hu : 1 ≤ u) (hn : 1 ≤ n) {s : ℝ}
    (hlower : beattyLine u n ≤ s) (hupper : s ≤ beattyLine u n + errorBound u n) :
    ⌊s⌋ = ⌊beattyLine u n⌋ := by
  apply Int.floor_eq_iff.mpr
  exact ⟨(Int.floor_le (beattyLine u n)).trans hlower,
    hupper.trans_lt (upper_endpoint_lt_next_integer u n hu hn)⟩

/-- Conjecture 20 (#44219). The unique positive forward orbit gives the
ordinary continued-fraction limits at every positive index. Their floors
equal the prescribed Beatty floors, which also hold for all sufficiently
deep truncations at each fixed index. -/
theorem conjecture20 (u : ℕ) (hu : 1 ≤ u) :
    (∃! x : ℝ, ∃ s : ℕ → ℝ, s 1 = x ∧
      ∀ n : ℕ, 1 ≤ n →
        0 < s n ∧ s (n + 1) = (n : ℝ) ^ 2 / (s n - base u n)) ∧
    (∀ t : ℕ → ℝ, IsTail u (-1) t → ∀ n : ℕ, 1 ≤ n →
      ⌊t n⌋ = ⌊beattyLine u n⌋ ∧
      Tendsto (ordinaryTruncation u n) atTop (𝓝 (t n)) ∧
      ∀ᶠ k in atTop, ⌊ordinaryTruncation u n k⌋ = ⌊beattyLine u n⌋) := by
  refine ⟨existsUnique_positive_initial hu, ?_⟩
  obtain ⟨s, hs, hlimit, hunique⟩ := exists_tail_ordinary_limit hu
  intro t ht n hn
  rw [hunique t ht n hn]
  obtain ⟨hband, hlim⟩ := hlimit n hn
  refine ⟨floor_eq_of_interval u n hu hn hband.1 hband.2, hlim, ?_⟩
  have hstep : step u n (s (n + 1)) = s n := backward_solution_eq hs 1 hn
  have hstrict : beattyLine u n < s n := by
    rw [← hstep]
    exact (step_mem_interval hu hn (hlimit (n + 1) (by omega)).1).1
  have hlower : (⌊beattyLine u n⌋ : ℝ) < s n :=
    (Int.floor_le (beattyLine u n)).trans_lt hstrict
  have hupper : s n < (⌊beattyLine u n⌋ : ℝ) + 1 :=
    hband.2.trans_lt (upper_endpoint_lt_next_integer u n hu hn)
  filter_upwards [hlim.eventually_const_lt hlower, hlim.eventually_lt_const hupper] with k hklo hkhi
  exact Int.floor_eq_iff.mpr ⟨hklo.le, hkhi⟩

end D5.S1.Recurrence.Asymptotic.BosmaConjecture20
