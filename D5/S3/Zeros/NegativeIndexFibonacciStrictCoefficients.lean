/- GID: D5/S3/Zeros/NegativeIndexFibonacciStrictCoefficients
   generality: I
   mirror-B: D5/B/S3/Zeros/NegativeIndexFibonacciStrictCoefficients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Choose.Basic, mathlib/module/Mathlib.Data.Nat.Factorial.BigOperators, mathlib/module/Mathlib.Analysis.Complex.ExponentialBounds]
   utility: none
   digest: Finite positive-index sums of the factorial majorant are ≤ 77 / 95. -/

/- Source: S. R. Mane, Identically vanishing k-generalized Fibonacci polynomials,
     arXiv:2507.11596v5, §8.5, Conjecture 8.8.
     https://arxiv.org/html/2507.11596v5#S8.Thmtheorem8
   Preregistration: https://github.com/the-omega-institute/trureturing/issues/43498
   admission_basis: escape-witness
   Direct frozen dependencies: none.
   Direct Mathlib dependencies for the estimates:
     Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_mul_descFactorial,
     Nat.descFactorial_eq_prod_range, Real.one_add_inv_pow_le_exp, Real.exp_one_lt_d9,
     Finset.subset_range_sup_succ, Finset.sum_Ico_eq_sum_range.

   A, B, b: definitions; consumer: NegativeIndexFibonacciStrictAmplitude.reciprocalTerm_rescale.
   A, B, b, m, L: definitions; consumer: A_add_B_mul_m_le.
   L: definition; consumer: sum_L_le.
   m: definition; consumer: NegativeIndexFibonacciStrictAmplitude.reciprocalSum_ne_zero_of_norm_le.

   cast_choose:
   proof_shape: bind-only
   Consumer: choose_ratio_eq.

   A_add_B_mul_m_le:
   proof_shape: content
   escape_witness: D_div_gap_le retains two falling factors in the ratio of the
     binomial weight to the factorial weight. D_mul_amplification_le_one uses
     those factors to absorb the divided-difference amplification.
   Consumer: NegativeIndexFibonacciStrictAmplitude.reciprocalSum_ne_zero_of_norm_le.

   sum_L_le:
   proof_shape: content
   escape_witness: sum_L_three_le and sum_L_ge_four_le give geometric bounds
     77 / 95 at k = 3 and 171 / 245 for k ≥ 4 from the respective
     first-term and step estimates.
   Consumer: NegativeIndexFibonacciStrictAmplitude.reciprocalSum_ne_zero_of_norm_le.
-/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pointwise and summed coefficient estimates for the strict reciprocal disk.
The parameter `q` here is the quotient `h` in the reciprocal root equation. -/

set_option autoImplicit false

namespace D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients

open scoped BigOperators

section

open Nat

/-- The factorial weight at exponent `p = k * i`. -/
private noncomputable def alpha (r p : ℕ) : ℝ :=
  (r ! : ℝ) * (r : ℝ) ^ p / ((r + p)! : ℝ)

/-- The factorial majorant for the coefficient at index `i`. -/
noncomputable def L (k r i : ℕ) : ℝ :=
  alpha r (k * i) * (1 + ((k * i : ℕ) : ℝ) ^ 2 / (r : ℝ))

end

/-! ## Active reciprocal coefficients -/

section

open Finset

/-- The reciprocal summand's binomial ratio times its radius factor. -/
noncomputable def A (k q r i : ℕ) : ℝ :=
  let R : ℝ := (r : ℝ) / q
  ((q - i).choose (r + k * i) : ℝ) / (q.choose r : ℝ) *
    R ^ (k * i) / (1 - R) ^ (k * i + i)

/-- For `0 < r` and active indices `1 ≤ i` with `r + (k + 1) * i ≤ q`, this is the
linear term's root in the variable rescaled by `r / q`. -/
noncomputable def b (k q r i : ℕ) : ℝ :=
  ((r + k * i : ℕ) : ℝ) / (((q - i : ℕ) : ℝ) * ((r : ℝ) / q))

/-- The weight subtracted from the rescaled linear term centered at one. -/
noncomputable def B (k q r i : ℕ) : ℝ :=
  A k q r i * (b k q r i - 1)

/-- For `0 < r < q`, this is the divided-difference norm majorant at radius `r / q`. -/
noncomputable def m (k q r i : ℕ) : ℝ :=
  ((k * i : ℕ) : ℝ) + ((k * i + i : ℕ) : ℝ) * ((r : ℝ) / ((q - r : ℕ) : ℝ))

private noncomputable def D (k q r i : ℕ) : ℝ :=
  A k q r i / alpha r (k * i)

private noncomputable def fallingFactor (n t : ℕ) : ℝ :=
  1 - (t : ℝ) / n

private noncomputable def fallingProduct (n d : ℕ) : ℝ :=
  ∏ t ∈ range d, fallingFactor n t

private theorem cast_choose (n d : ℕ) :
    (n.choose d : ℝ) = (n.descFactorial d : ℝ) / (d.factorial : ℝ) := by
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast ((Nat.mul_comm (n.choose d) d.factorial).trans
    (Nat.descFactorial_eq_factorial_mul_choose n d).symm)

private theorem choose_ratio_eq {q r i p : ℕ} (hactive : r + p + i ≤ q) :
    ((q - i).choose (r + p) : ℝ) / (q.choose r : ℝ) =
      ((q - r).descFactorial (p + i) : ℝ) / (q.descFactorial i : ℝ) *
        ((r.factorial : ℝ) / ((r + p).factorial : ℝ)) := by
  have hsplit_r :
      (q - r).descFactorial (p + i) * q.descFactorial r =
        q.descFactorial (r + p + i) := by
    simpa only [show r + p + i - r = p + i by omega] using
      (Nat.descFactorial_mul_descFactorial (n := q) (k := r) (m := r + p + i) (by omega))
  have hsplit_i :
      (q - i).descFactorial (r + p) * q.descFactorial i =
        q.descFactorial (r + p + i) := by
    simpa only [show r + p + i - i = r + p by omega] using
      (Nat.descFactorial_mul_descFactorial (n := q) (k := i) (m := r + p + i) (by omega))
  have hdesc_r : (q.descFactorial r : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show r ≤ q by omega)).ne'
  have hdesc_i : (q.descFactorial i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show i ≤ q by omega)).ne'
  have hratio :
      ((q - i).descFactorial (r + p) : ℝ) / (q.descFactorial r : ℝ) =
        ((q - r).descFactorial (p + i) : ℝ) / (q.descFactorial i : ℝ) := by
    apply (div_eq_div_iff hdesc_r hdesc_i).2
    exact_mod_cast hsplit_i.trans hsplit_r.symm
  rw [cast_choose (q - i), cast_choose q, ← hratio]
  have hfac_r : (r.factorial : ℝ) ≠ 0 := by positivity
  have hfac_rp : ((r + p).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hdesc_r, hfac_r, hfac_rp]

private theorem fallingFactor_eq {n t : ℕ} (hn : 0 < n) (ht : t ≤ n) :
    fallingFactor n t = ((n - t : ℕ) : ℝ) / n := by
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold fallingFactor
  rw [Nat.cast_sub ht, sub_div, div_self hn₀]

private theorem fallingProduct_eq {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    fallingProduct n d = (n.descFactorial d : ℝ) / (n : ℝ) ^ d := by
  unfold fallingProduct
  calc
    _ = ∏ t ∈ range d, ((n - t : ℕ) : ℝ) / n := by
      apply prod_congr rfl
      intro t ht
      exact fallingFactor_eq hn ((mem_range.mp ht).le.trans hd)
    _ = _ := by
      rw [prod_div_distrib, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      simp only [prod_const, card_range]

/-- The exact normalized product for `A / alpha`. -/
private theorem D_eq_prod {k q r i : ℕ} (hr : 1 ≤ r) (hi : 1 ≤ i)
    (hactive : r + (k + 1) * i ≤ q) :
    D k q r i =
      (∏ t ∈ range (k * i + i), (1 - (t : ℝ) / ((q - r : ℕ) : ℝ))) /
        (∏ t ∈ range i, (1 - (t : ℝ) / q)) := by
  let p := k * i
  let s := q - r
  have hactive' : r + p + i ≤ q := by
    simpa only [p, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hactive
  have hq : 0 < q := by omega
  have hs : 0 < s := by dsimp only [s]; omega
  have hp : p + i ≤ s := by dsimp only [s]; omega
  have hir : i ≤ q := by omega
  have hgap : 1 - (r : ℝ) / q = (s : ℝ) / q :=
    fallingFactor_eq hq (show r ≤ q by omega)
  have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs₀ : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hr₀ : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hdesc : (q.descFactorial i : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hir).ne'
  have hfac : ((r + p).factorial : ℝ) ≠ 0 := by positivity
  have hfac_r : (r.factorial : ℝ) ≠ 0 := by positivity
  change
    (((q - i).choose (r + p) : ℝ) / (q.choose r : ℝ) *
        ((r : ℝ) / q) ^ p / (1 - (r : ℝ) / q) ^ (p + i)) /
      ((r.factorial : ℝ) * (r : ℝ) ^ p / ((r + p).factorial : ℝ)) =
      fallingProduct s (p + i) / fallingProduct q i
  rw [choose_ratio_eq hactive', hgap, fallingProduct_eq hs hp, fallingProduct_eq hq hir,
    div_pow (r : ℝ) (q : ℝ) p, div_pow (s : ℝ) (q : ℝ) (p + i), pow_add (q : ℝ) p i]
  field_simp [hq₀, hs₀, hr₀, pow_ne_zero p hq₀, pow_ne_zero i hq₀, pow_ne_zero (p + i) hs₀,
    pow_ne_zero p hr₀, hdesc, hfac, hfac_r]
  ring

private theorem fallingFactor_pos {n t : ℕ} (ht : t < n) :
    0 < fallingFactor n t := by
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold fallingFactor
  exact sub_pos.mpr ((div_lt_one hn).2 (by exact_mod_cast ht))

private theorem fallingFactor_le_one (n t : ℕ) : fallingFactor n t ≤ 1 := by
  unfold fallingFactor
  exact sub_le_self _ (by positivity)

private theorem fallingFactor_le {s q a b : ℕ} (hs : 0 < s) (hsq : s ≤ q) (hba : b ≤ a) :
    fallingFactor s a ≤ fallingFactor q b := by
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsq' : (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hsq
  have hba' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  unfold fallingFactor
  apply sub_le_sub_left
  exact (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (b : ℝ)) hs' hsq').trans
    ((div_le_div_iff_of_pos_right hs').2 hba')

/-- Pair indices `0, …, i` and retain the last two numerator factors. -/
private theorem fallingProduct_div_le_last_two {s q i d k : ℕ}
    (hs : 0 < s) (hsq : s ≤ q) (hd : d ≤ s) (hk : 1 ≤ k)
    (hpair : i + 1 ≤ d - 2) (hpenultimate : k - 1 ≤ d - 2) (hlast : k ≤ d - 1) :
    fallingProduct s d / fallingProduct q (i + 1) ≤
      fallingFactor s k * fallingFactor s (k - 1) := by
  have hsf : ∀ t ∈ range (d - 2), 0 ≤ fallingFactor s t := by
    intro t ht
    have ht' := mem_range.mp ht
    exact (fallingFactor_pos (show t < s by omega)).le
  have hdrop : fallingProduct s (d - 2) ≤ fallingProduct s (i + 1) := by
    unfold fallingProduct
    exact prod_le_prod_of_subset_of_le_one₀ (range_mono hpair) hsf
      (fun t _ _ => fallingFactor_le_one s t)
  have hpaired : fallingProduct s (i + 1) ≤ fallingProduct q (i + 1) := by
    unfold fallingProduct
    apply prod_le_prod₀ (fun t ht => hsf t (range_mono hpair ht))
    intro t _
    exact fallingFactor_le hs hsq le_rfl
  have hden : 0 < fallingProduct q (i + 1) := by
    unfold fallingProduct
    apply prod_pos
    intro t ht
    have ht' := mem_range.mp ht
    exact fallingFactor_pos (show t < q by omega)
  have hsplit : fallingProduct s d =
      fallingProduct s (d - 2) * fallingFactor s (d - 2) * fallingFactor s (d - 1) := by
    unfold fallingProduct
    conv_lhs =>
      rw [show d = (d - 2 + 1) + 1 by omega]
      rw [prod_range_succ (fallingFactor s) (d - 2 + 1),
        prod_range_succ (fallingFactor s) (d - 2)]
    rw [show d - 2 + 1 = d - 1 by omega]
  have hlast_pos : 0 < fallingFactor s (d - 1) := fallingFactor_pos (by omega)
  have htail_nonneg :
      0 ≤ fallingFactor s (d - 2) * fallingFactor s (d - 1) :=
    mul_nonneg (fallingFactor_pos (show d - 2 < s by omega)).le hlast_pos.le
  have hpen_le : fallingFactor s (d - 2) ≤ fallingFactor s (k - 1) :=
    fallingFactor_le hs le_rfl hpenultimate
  have hlast_le : fallingFactor s (d - 1) ≤ fallingFactor s k :=
    fallingFactor_le hs le_rfl hlast
  calc
    _ = (fallingProduct s (d - 2) / fallingProduct q (i + 1)) *
        (fallingFactor s (d - 2) * fallingFactor s (d - 1)) := by
      rw [hsplit]
      ring
    _ ≤ 1 * (fallingFactor s (d - 2) * fallingFactor s (d - 1)) :=
      mul_le_mul_of_nonneg_right ((div_le_one hden).2 (hdrop.trans hpaired)) htail_nonneg
    _ = fallingFactor s (d - 1) * fallingFactor s (d - 2) := by rw [one_mul, mul_comm]
    _ ≤ _ := mul_le_mul hlast_le hpen_le
      (fallingFactor_pos (show d - 2 < s by omega)).le (hlast_pos.le.trans hlast_le)

private theorem D_div_gap_le {k q r i : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hi : 1 ≤ i)
    (hactive : r + (k + 1) * i ≤ q) :
    D k q r i / (1 - (i : ℝ) / q) ≤
      fallingFactor (q - r) k * fallingFactor (q - r) (k - 1) := by
  have hki : k ≤ k * i := by simpa only [mul_one] using Nat.mul_le_mul_left k hi
  have hactive' : r + (k * i + i) ≤ q := by
    simpa only [Nat.add_mul, Nat.one_mul] using hactive
  have hD := D_eq_prod hr hi hactive
  change D k q r i = fallingProduct (q - r) (k * i + i) / fallingProduct q i at hD
  have hsplit : fallingProduct q (i + 1) = fallingProduct q i * fallingFactor q i :=
    prod_range_succ (fallingFactor q) i
  change D k q r i / fallingFactor q i ≤ _
  rw [hD, div_div, ← hsplit]
  exact fallingProduct_div_le_last_two (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

private theorem D_le_one {k q r i : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hi : 1 ≤ i)
    (hactive : r + (k + 1) * i ≤ q) : D k q r i ≤ 1 := by
  have hactive' : r + (k * i + i) ≤ q := by
    simpa only [Nat.add_mul, Nat.one_mul] using hactive
  have hgap : 0 < fallingFactor q i := fallingFactor_pos (by omega)
  have hlast : 0 ≤ fallingFactor (q - r) k := by
    have : k ≤ k * i := by simpa only [mul_one] using Nat.mul_le_mul_left k hi
    exact (fallingFactor_pos (show k < q - r by omega)).le
  have htail : fallingFactor (q - r) k * fallingFactor (q - r) (k - 1) ≤ 1 := by
    calc
      _ ≤ fallingFactor (q - r) k * 1 :=
        mul_le_mul_of_nonneg_left (fallingFactor_le_one _ _) hlast
      _ ≤ 1 := by rw [mul_one]; exact fallingFactor_le_one _ _
  have hD : D k q r i / fallingFactor q i ≤ 1 :=
    (D_div_gap_le hk hr hi hactive).trans htail
  exact ((div_le_one hgap).1 hD).trans (fallingFactor_le_one q i)

/-- The two retained factors absorb the two factors from the radius scaling. -/
private theorem last_two_mul_le_one {q r k s : ℝ} (hs : 0 < s) (hk : 3 ≤ k)
    (hr : 0 ≤ r) (hrk : r ≤ k - 1) (hks : k ≤ s) (hsq : s ≤ q) :
    (1 - k / s) * (1 - (k - 1) / s) *
      ((1 + r / s) * (1 + r / (k * q)) ^ 2) ≤ 1 := by
  let y := r / (k * q)
  have hk₀ : 0 < k := by linarith
  have hq : 0 < q := hs.trans_le hsq
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have hfirst : (1 - k / s) * (1 + r / s) ≤ 1 := by
    have hdiff : (r - k) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    calc
      _ = 1 + (r - k) / s - (k / s) * (r / s) := by rw [sub_div]; ring
      _ ≤ 1 + (r - k) / s :=
        sub_le_self _ (mul_nonneg (div_nonneg hk₀.le hs.le) (div_nonneg hr hs.le))
      _ ≤ 1 := by linarith
  have htwo : 2 * y ≤ (k - 1) / s := by
    calc
      _ = (2 * r / k) / q := by
        dsimp only [y]
        rw [← mul_div_assoc, div_div]
      _ ≤ r / q := by
        apply (div_le_div_iff_of_pos_right hq).2
        apply (div_le_iff₀ hk₀).2
        rw [mul_comm (2 : ℝ) r]
        exact mul_le_mul_of_nonneg_left (by linarith only [hk]) hr
      _ ≤ r / s := div_le_div_of_nonneg_left hr hs hsq
      _ ≤ _ := (div_le_div_iff_of_pos_right hs).2 hrk
  have hsecond : (1 - (k - 1) / s) * (1 + y) ^ 2 ≤ 1 := by
    calc
      _ ≤ (1 - 2 * y) * (1 + y) ^ 2 :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left htwo 1) (sq_nonneg _)
      _ = 1 - 3 * y ^ 2 - 2 * (y * y ^ 2) := by ring
      _ ≤ 1 - 3 * y ^ 2 :=
        sub_le_self _ (mul_nonneg (by norm_num) (mul_nonneg hy (sq_nonneg y)))
      _ ≤ 1 := sub_le_self _ (by positivity)
  have hsecond_nonneg : 0 ≤ (1 - (k - 1) / s) * (1 + y) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr ((div_le_one hs).2 (by linarith))) (sq_nonneg _)
  change (1 - k / s) * (1 - (k - 1) / s) * ((1 + r / s) * (1 + y) ^ 2) ≤ 1
  calc
    _ = ((1 - k / s) * (1 + r / s)) * ((1 - (k - 1) / s) * (1 + y) ^ 2) := by ring
    _ ≤ 1 * 1 := mul_le_mul hfirst hsecond hsecond_nonneg zero_le_one
    _ = 1 := one_mul _

private noncomputable def amplification (k q r i : ℕ) : ℝ :=
  ((q : ℝ) + (r : ℝ) / k) ^ 2 / (((q - i : ℕ) : ℝ) * ((q - r : ℕ) : ℝ))

private theorem gap_mul_amplification {k q r i : ℕ} (hk : 0 < k) (hqi : i < q)
    (hqr : r < q) :
    fallingFactor q i * amplification k q r i =
      (1 + (r : ℝ) / ((q - r : ℕ) : ℝ)) * (1 + (r : ℝ) / ((k : ℝ) * q)) ^ 2 := by
  have hq : 0 < q := by omega
  have hq₀ : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqi₀ : ((q - i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hqi).ne'
  have hqr₀ : ((q - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hqr).ne'
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hsum : ((q - r : ℕ) : ℝ) + (r : ℝ) = (q : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hqr.le
  have hquot : (q : ℝ) / ((q - r : ℕ) : ℝ) = 1 + (r : ℝ) / ((q - r : ℕ) : ℝ) := by
    calc
      _ = (((q - r : ℕ) : ℝ) + (r : ℝ)) / ((q - r : ℕ) : ℝ) := by rw [hsum]
      _ = _ := by rw [add_div, div_self hqr₀]
  rw [← hquot, fallingFactor_eq hq hqi.le, amplification]
  field_simp [hq₀, hqi₀, hqr₀, hk₀]

private theorem D_mul_amplification_le_one {k q r i : ℕ} (hk : 3 ≤ k)
    (hr : 1 ≤ r) (hrk : r < k) (hi : 1 ≤ i) (hactive : r + (k + 1) * i ≤ q) :
    D k q r i * amplification k q r i ≤ 1 := by
  let s := q - r
  have hki : k ≤ k * i := by simpa only [mul_one] using Nat.mul_le_mul_left k hi
  have hactive' : r + (k * i + i) ≤ q := by
    simpa only [Nat.add_mul, Nat.one_mul] using hactive
  have hgap : 0 < fallingFactor q i := fallingFactor_pos (by omega)
  have hs : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by dsimp only [s]; omega)
  have hks : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show k ≤ s by dsimp only [s]; omega)
  have hsq : (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show s ≤ q by dsimp only [s]; omega)
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hrk' : (r : ℝ) ≤ (k : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ k by omega)]
    exact_mod_cast (show r ≤ k - 1 by omega)
  have hscale := gap_mul_amplification (k := k) (q := q) (r := r) (i := i)
    (by omega) (by omega) (by omega)
  have hscale_nonneg : 0 ≤ fallingFactor q i * amplification k q r i := by
    rw [hscale]
    positivity
  calc
    _ = (D k q r i / fallingFactor q i) *
        (fallingFactor q i * amplification k q r i) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hgap.ne']
    _ ≤ (fallingFactor s k * fallingFactor s (k - 1)) *
        (fallingFactor q i * amplification k q r i) :=
      mul_le_mul_of_nonneg_right (D_div_gap_le hk hr hi hactive) hscale_nonneg
    _ ≤ 1 := by
      rw [hscale]
      simp only [fallingFactor, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
      exact last_two_mul_le_one hs hk' (by positivity) hrk' hks hsq

private theorem b_sub_one_mul_m {k q r i : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hqi : i < q) (hqr : r < q) :
    (b k q r i - 1) * m k q r i =
      (((k * i : ℕ) : ℝ) ^ 2 / (r : ℝ)) * amplification k q r i := by
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hqi' : (i : ℝ) < (q : ℝ) := by exact_mod_cast hqi
  have hqr' : (r : ℝ) < (q : ℝ) := by exact_mod_cast hqr
  unfold b m amplification
  simp only [Nat.cast_sub hqi.le, Nat.cast_sub hqr.le, Nat.cast_add, Nat.cast_mul]
  field_simp [hq.ne', hk'.ne', hr'.ne', (sub_pos.mpr hqi').ne', (sub_pos.mpr hqr').ne']
  ring

/-- The pointwise majorant for the active divided-difference coefficients. -/
theorem A_add_B_mul_m_le {k q r i : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hrk : r < k)
    (hi : 1 ≤ i) (hactive : r + (k + 1) * i ≤ q) :
    A k q r i + B k q r i * m k q r i ≤ L k r i := by
  unfold L
  have hactive' : r + (k * i + i) ≤ q := by
    simpa only [Nat.add_mul, Nat.one_mul] using hactive
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have halpha : 0 < alpha r (k * i) := by
    unfold alpha
    exact div_pos (mul_pos (by positivity) (pow_pos hr' _)) (by positivity)
  have hA : A k q r i = alpha r (k * i) * D k q r i := by
    unfold D
    rw [mul_comm (alpha r (k * i)), div_mul_cancel₀ _ halpha.ne']
  have hD := D_le_one hk hr hi hactive
  have hbound := D_mul_amplification_le_one hk hr hrk hi hactive
  have hb := b_sub_one_mul_m (k := k) (q := q) (r := r) (i := i)
    (by omega) (by omega) (by omega) (by omega)
  have hmul :
      (((k * i : ℕ) : ℝ) ^ 2 / (r : ℝ)) * (D k q r i * amplification k q r i) ≤
        ((k * i : ℕ) : ℝ) ^ 2 / (r : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hbound
      (show 0 ≤ ((k * i : ℕ) : ℝ) ^ 2 / (r : ℝ) by positivity)
  calc
    _ = alpha r (k * i) * (D k q r i +
        (((k * i : ℕ) : ℝ) ^ 2 / (r : ℝ)) * (D k q r i * amplification k q r i)) := by
      unfold B
      rw [mul_assoc (A k q r i), hb, hA]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hD hmul) halpha.le

end

/-! ## Geometric sum of the majorants -/

section

open Nat

private theorem L_nonneg (k r i : ℕ) : 0 ≤ L k r i := by
  unfold L alpha
  positivity

/-- The factor for the increment from exponent `j` to exponent `j + 1`. -/
private noncomputable def factor (r j : ℕ) : ℝ :=
  (r : ℝ) / ((r : ℝ) + j + 1)

private theorem factor_nonneg (r j : ℕ) : 0 ≤ factor r j := by
  unfold factor
  positivity

private theorem factor_le_factor {r s j l : ℕ} (hrs : r ≤ s) (hlj : l ≤ j) :
    factor r j ≤ factor s l := by
  unfold factor
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have hlj' : (l : ℝ) ≤ j := by exact_mod_cast hlj
  have hmul : (r : ℝ) * ((l : ℝ) + 1) ≤ (s : ℝ) * ((j : ℝ) + 1) :=
    mul_le_mul hrs' (add_le_add_left hlj' 1) (by positivity) (by positivity)
  nlinarith only [hmul]

private theorem alpha_succ (r p : ℕ) :
    alpha r (p + 1) = alpha r p * factor r p := by
  unfold alpha factor
  rw [show r + (p + 1) = (r + p) + 1 by omega, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp [show ((r + p)! : ℝ) ≠ 0 by positivity,
    show (r : ℝ) + p + 1 ≠ 0 by positivity]

private theorem alpha_add (r p d : ℕ) :
    alpha r (p + d) = alpha r p * ∏ j ∈ Finset.range d, factor r (p + j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      alpha r (p + (d + 1)) = alpha r (p + d) * factor r (p + d) :=
        alpha_succ r (p + d)
      _ = _ := by rw [ih, Finset.prod_range_succ, mul_assoc]

private theorem alpha_mono {r s : ℕ} (hrs : r ≤ s) (p : ℕ) :
    alpha r p ≤ alpha s p := by
  induction p with
  | zero =>
    simp [alpha, show (r ! : ℝ) ≠ 0 by positivity, show (s ! : ℝ) ≠ 0 by positivity]
  | succ p ih =>
    rw [alpha_succ r p, alpha_succ s p]
    exact mul_le_mul ih (factor_le_factor hrs le_rfl)
      (factor_nonneg r p) (by unfold alpha; positivity)

/-- Combining the last two factors absorbs the `1 / r`. -/
private theorem alpha_div_mono {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ n + 1) :
    alpha r (n + 2) / (r : ℝ) ≤ alpha s (n + 2) / (s : ℝ) := by
  have hsplit (t : ℕ) (ht : 1 ≤ t) : alpha t (n + 2) / (t : ℝ) =
      alpha t n * ((t : ℝ) / (((t : ℝ) + n + 1) * ((t : ℝ) + n + 2))) := by
    rw [alpha_succ t (n + 1), alpha_succ t n]
    unfold factor
    push_cast
    have ht' : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    field_simp [ne_of_gt ht',
      show (t : ℝ) + n + 1 ≠ 0 by positivity,
      show (t : ℝ) + (n + 1) + 1 ≠ 0 by positivity,
      show (t : ℝ) + n + 2 ≠ 0 by positivity]
    ring
  have hpair : (r : ℝ) / (((r : ℝ) + n + 1) * ((r : ℝ) + n + 2)) ≤
      (s : ℝ) / (((s : ℝ) + n + 1) * ((s : ℝ) + n + 2)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
    have hs' : (s : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hs
    have hs'' : (s : ℝ) ≤ (n : ℝ) + 2 := by linarith only [hs']
    have hgap : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) - (r : ℝ) * s :=
      sub_nonneg.mpr (mul_le_mul (hrs'.trans hs') hs'' (by positivity) (by positivity))
    -- The cross-multiplied difference is (s - r) * ((n + 1) * (n + 2) - r * s).
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrs') hgap]
  rw [hsplit r hr, hsplit s (hr.trans hrs)]
  exact mul_le_mul (alpha_mono hrs n) hpair (by positivity) (by unfold alpha; positivity)

private theorem le_mul_index (k : ℕ) {i : ℕ} (hi : 1 ≤ i) : k ≤ k * i := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left k hi

/-- For a positive index, the majorant increases with the positive remainder below `k`. -/
private theorem L_mono_r {k r s i : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hrs : r ≤ s)
    (hs : s < k) (hi : 1 ≤ i) : L k r i ≤ L k s i := by
  have hp := le_mul_index k hi
  have hp₂ : 2 ≤ k * i := (by decide : 2 ≤ 3).trans (hk.trans hp)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k * i = n + 2 :=
    ⟨k * i - 2, (Nat.sub_add_cancel hp₂).symm⟩
  unfold L
  rw [hn]
  have hdiv := alpha_div_mono (n := n) hr hrs (by omega)
  calc
    _ = alpha r (n + 2) + ((n + 2 : ℕ) : ℝ) ^ 2 * (alpha r (n + 2) / (r : ℝ)) := by
      ring
    _ ≤ alpha s (n + 2) + ((n + 2 : ℕ) : ℝ) ^ 2 * (alpha s (n + 2) / (s : ℝ)) :=
      add_le_add (alpha_mono hrs _) (mul_le_mul_of_nonneg_left hdiv (sq_nonneg _))
    _ = _ := by ring

private theorem L_step_product {k r i : ℕ} (hi : 1 ≤ i) :
    L k r (i + 1) ≤ (4 * ∏ j ∈ Finset.range k, factor r (k * i + j)) * L k r i := by
  have hkp : (k : ℝ) ≤ ((k * i : ℕ) : ℝ) := by exact_mod_cast le_mul_index k hi
  have hcast : ((k * i + k : ℕ) : ℝ) ≤ 2 * ((k * i : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    linarith only [hkp]
  have hsq : ((k * i + k : ℕ) : ℝ) ^ 2 ≤ 4 * ((k * i : ℕ) : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hcast 2).trans_eq (by ring)
  have hdiv := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ r by positivity)
  rw [mul_div_assoc] at hdiv
  have hbracket : 1 + ((k * i + k : ℕ) : ℝ) ^ 2 / (r : ℝ) ≤
      4 * (1 + ((k * i : ℕ) : ℝ) ^ 2 / (r : ℝ)) := by
    linarith only [hdiv]
  unfold L
  rw [Nat.mul_succ k i, alpha_add r (k * i) k]
  have hprod : 0 ≤ ∏ j ∈ Finset.range k, factor r (k * i + j) :=
    Finset.prod_nonneg (fun j _ => factor_nonneg _ _)
  calc
    _ ≤ (alpha r (k * i) * ∏ j ∈ Finset.range k, factor r (k * i + j)) *
        (4 * (1 + ((k * i : ℕ) : ℝ) ^ 2 / (r : ℝ))) :=
      mul_le_mul_of_nonneg_left hbracket (mul_nonneg (by unfold alpha; positivity) hprod)
    _ = _ := by ring

private theorem step_product_le_endpoint {k r i : ℕ} (hr : r < k) (hi : 1 ≤ i) :
    (∏ j ∈ Finset.range k, factor r (k * i + j)) ≤
      ∏ j ∈ Finset.range k, factor (k - 1) (k + j) := by
  apply Finset.prod_le_prod₀ (fun j _ => factor_nonneg _ _)
  intro j _
  exact factor_le_factor (by omega) (Nat.add_le_add_right (le_mul_index k hi) j)

private theorem L_step_three {r i : ℕ} (hr : r < 3) (hi : 1 ≤ i) :
    L 3 r (i + 1) ≤ (2 / 21 : ℝ) * L 3 r i := by
  refine (L_step_product hi).trans (mul_le_mul_of_nonneg_right ?_ (L_nonneg _ _ _))
  calc
    _ ≤ 4 * ∏ j ∈ Finset.range 3, factor 2 (3 + j) :=
      mul_le_mul_of_nonneg_left (step_product_le_endpoint hr hi) (by norm_num)
    _ = _ := by norm_num [Finset.prod_range_succ, factor]

private theorem L_step_four {r i : ℕ} (hr : r < 4) (hi : 1 ≤ i) :
    L 4 r (i + 1) ≤ (9 / 220 : ℝ) * L 4 r i := by
  refine (L_step_product hi).trans (mul_le_mul_of_nonneg_right ?_ (L_nonneg _ _ _))
  calc
    _ ≤ 4 * ∏ j ∈ Finset.range 4, factor 3 (4 + j) :=
      mul_le_mul_of_nonneg_left (step_product_le_endpoint hr hi) (by norm_num)
    _ = _ := by norm_num [Finset.prod_range_succ, factor]

private theorem step_product_le_half_pow {k r i : ℕ} (hr : r < k) (hi : 1 ≤ i) :
    (∏ j ∈ Finset.range k, factor r (k * i + j)) ≤ (1 / 2 : ℝ) ^ k := by
  calc
    _ ≤ ∏ _j ∈ Finset.range k, (1 / 2 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun j _ => factor_nonneg _ _)
      intro j _
      have hindex := le_mul_index k hi
      have hcast : (r : ℝ) ≤ ((k * i + j : ℕ) : ℝ) :=
        by exact_mod_cast (show r ≤ k * i + j by omega)
      unfold factor
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).2
      linarith only [hcast]
    _ = _ := by simp

private theorem L_step_ge_four {k r i : ℕ} (hk : 4 ≤ k) (hr : r < k) (hi : 1 ≤ i) :
    L k r (i + 1) ≤ (1 / 8 : ℝ) * L k r i := by
  rcases (show k = 4 ∨ 5 ≤ k by omega) with rfl | hk'
  · exact (L_step_four hr hi).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (L_nonneg _ _ _))
  · refine (L_step_product hi).trans (mul_le_mul_of_nonneg_right ?_ (L_nonneg _ _ _))
    calc
      _ ≤ 4 * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (step_product_le_half_pow hr hi) (by norm_num)
      _ ≤ 4 * (1 / 2 : ℝ) ^ 5 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk') (by norm_num)
      _ = _ := by norm_num

/-- The first term at the largest positive remainder. -/
private noncomputable def a (k : ℕ) : ℝ :=
  ((k - 1)! : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (k - 1) *
    ((k : ℝ) ^ 2 + k - 1) / ((2 * k - 1)! : ℝ)

private theorem a_at_succ (n : ℕ) :
    a (n + 1) = (n ! : ℝ) * (n : ℝ) ^ n *
      (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) - 1) / ((2 * n + 1)! : ℝ) := by
  simp only [a, Nat.add_sub_cancel, show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
    Nat.cast_add, Nat.cast_one]

private theorem L_first_at_endpoint {k : ℕ} (hk : 2 ≤ k) : L k (k - 1) 1 = a k := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [a_at_succ]
  simp only [L, Nat.mul_one, Nat.add_sub_cancel, alpha,
    show n + (n + 1) = 2 * n + 1 by omega, Nat.cast_add, Nat.cast_one, pow_succ (n : ℝ) n]
  field_simp [ne_of_gt hn, show ((2 * n + 1)! : ℝ) ≠ 0 by positivity]
  ring

private theorem L_first_le_a {k r : ℕ} (hk : 3 ≤ k) (hr₀ : 1 ≤ r) (hr : r < k) :
    L k r 1 ≤ a k :=
  (L_mono_r hk hr₀ (show r ≤ k - 1 by omega) (show k - 1 < k by omega) le_rfl).trans_eq
    (L_first_at_endpoint (by omega))

private theorem a_succ_eq_mul (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1 + 1) = a (n + 1) *
      (((n : ℝ) + 1) / (2 * (2 * ((n : ℝ) + 1) + 1)) *
        (1 + (n : ℝ)⁻¹) ^ n *
        ((((n : ℝ) + 1) ^ 2 + 3 * ((n : ℝ) + 1) + 1) /
          (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) - 1))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith only [hn']
  have hpow : ((n : ℝ) + 1) ^ n = (1 + (n : ℝ)⁻¹) ^ n * (n : ℝ) ^ n := by
    rw [← mul_pow]
    congr 1
    rw [add_mul, one_mul, inv_mul_cancel₀ (ne_of_gt hn₀)]
  rw [a_at_succ (n + 1), a_at_succ n,
    show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
    Nat.factorial_succ ((2 * n + 1) + 1), Nat.factorial_succ (2 * n + 1),
    Nat.factorial_succ n, pow_succ _ n]
  push_cast
  rw [hpow, show ((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1) - 1 = ((n : ℝ) + 1) ^ 2 + n by ring]
  field_simp [show ((2 * n + 1)! : ℝ) ≠ 0 by positivity]
  ring

/-- The first-term bound derived here decreases from `k = 4` onward. -/
private theorem a_succ_lt {k : ℕ} (hk : 4 ≤ k) : a (k + 1) < a k := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let x : ℝ := (n : ℝ) + 1
  have hx : 4 ≤ x := by
    dsimp only [x]
    exact_mod_cast hk
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have hnum : 0 ≤ x ^ 2 + 3 * x + 1 := by positivity
  have hden : 0 < x ^ 2 + x - 1 := by linarith only [hx, sq_nonneg x]
  have hlin : 0 < 2 * (2 * x + 1) := by positivity
  have he : (1 + (n : ℝ)⁻¹) ^ n ≤ 11 / 4 :=
    (Real.one_add_inv_pow_le_exp (n := n)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hpoly : 0 < 5 * x ^ 3 - 9 * x ^ 2 - 19 * x - 8 := by
    have ht : 0 ≤ x - 4 := sub_nonneg.mpr hx
    calc
      0 < 5 * (x - 4) ^ 3 + 51 * (x - 4) ^ 2 + 149 * (x - 4) + 92 := by positivity
      _ = _ := by ring
  have hratio : x / (2 * (2 * x + 1)) * (11 / 4) *
      ((x ^ 2 + 3 * x + 1) / (x ^ 2 + x - 1)) < 1 := by
    rw [div_mul_eq_mul_div₀ x (11 / 4) (2 * (2 * x + 1)), _root_.div_mul_div_comm]
    apply (div_lt_one (mul_pos hlin hden)).2
    nlinarith only [hpoly]
  have ha : 0 < a (n + 1) := by
    rw [a_at_succ]
    exact div_pos (mul_pos (mul_pos (by positivity) (pow_pos hn _)) hden) (by positivity)
  rw [a_succ_eq_mul n (by omega)]
  calc
    _ ≤ a (n + 1) * (x / (2 * (2 * x + 1)) * (11 / 4) *
        ((x ^ 2 + 3 * x + 1) / (x ^ 2 + x - 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (div_nonneg hx₀ hlin.le))
          (div_nonneg hnum hden.le)) ha.le
    _ < a (n + 1) * 1 := mul_lt_mul_of_pos_left hratio ha
    _ = _ := mul_one _

private theorem a_three : a 3 = 11 / 15 := by
  norm_num [a, Nat.factorial_succ]

private theorem a_four : a 4 = 171 / 280 := by
  norm_num [a, Nat.factorial_succ]

private theorem a_le_of_ge_four {k : ℕ} (hk : 4 ≤ k) : a k ≤ 171 / 280 := by
  induction k, hk using Nat.le_induction with
  | base => exact le_of_eq a_four
  | succ k hk ih => exact (a_succ_lt hk).le.trans ih

private theorem sum_range_le_of_geometric_step (N : ℕ) {f : ℕ → ℝ} {M q : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hM : 0 ≤ M) (h₀ : f 0 ≤ M)
    (hstep : ∀ n, f (n + 1) ≤ q * f n) :
    (∑ n ∈ Finset.range N, f n) ≤ M / (1 - q) := by
  have hden : 0 < 1 - q := sub_pos.mpr hq₁
  induction N generalizing f M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg hM hden.le
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have htail : (∑ n ∈ Finset.range N, f (n + 1)) ≤ (q * M) / (1 - q) :=
      ih (f := fun n => f (n + 1)) (M := q * M) (mul_nonneg hq₀ hM)
        ((hstep 0).trans (mul_le_mul_of_nonneg_left h₀ hq₀)) (fun n => hstep (n + 1))
    calc
      _ ≤ (q * M) / (1 - q) + M := add_le_add htail h₀
      _ = _ := by
        field_simp [ne_of_gt hden]
        ring

private theorem sum_active_le_of_geometric_step (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i)
    {f : ℕ → ℝ} {M q : ℝ} (hf : ∀ i, 0 ≤ f i) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hM : 0 ≤ M) (h₀ : f 1 ≤ M) (hstep : ∀ i, 1 ≤ i → f (i + 1) ≤ q * f i) :
    (∑ i ∈ s, f i) ≤ M / (1 - q) := by
  have hsubset : s ⊆ Finset.Ico 1 (s.sup id + 1) := by
    intro i hi
    exact Finset.mem_Ico.mpr ⟨hs i hi, Finset.mem_range.mp (Finset.subset_range_sup_succ s hi)⟩
  calc
    _ ≤ ∑ i ∈ Finset.Ico 1 (s.sup id + 1), f i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun i _ _ => hf i)
    _ = ∑ n ∈ Finset.range (s.sup id), f (n + 1) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    _ ≤ M / (1 - q) :=
      sum_range_le_of_geometric_step (s.sup id) (f := fun n => f (n + 1)) hq₀ hq₁ hM
        (show f (0 + 1) ≤ M from h₀) (fun n => hstep (n + 1) (by omega))

private theorem sum_L_three_le {r : ℕ} (hr₀ : 1 ≤ r) (hr : r < 3) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i) : (∑ i ∈ s, L 3 r i) ≤ 77 / 95 := by
  calc
    _ ≤ (11 / 15 : ℝ) / (1 - 2 / 21) :=
      sum_active_le_of_geometric_step s hs (L_nonneg 3 r)
        (by norm_num) (by norm_num) (by norm_num)
        ((L_first_le_a (by decide) hr₀ hr).trans_eq a_three)
        (fun _ hi => L_step_three hr hi)
    _ = _ := by norm_num

private theorem sum_L_ge_four_le {k r : ℕ} (hk : 4 ≤ k) (hr₀ : 1 ≤ r) (hr : r < k)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) : (∑ i ∈ s, L k r i) ≤ 171 / 245 := by
  calc
    _ ≤ (171 / 280 : ℝ) / (1 - 1 / 8) :=
      sum_active_le_of_geometric_step s hs (L_nonneg k r)
        (by norm_num) (by norm_num) (by norm_num)
        ((L_first_le_a (by omega) hr₀ hr).trans (a_le_of_ge_four hk))
        (fun _ hi => L_step_ge_four hk hr hi)
    _ = _ := by norm_num

/-- The uniform bound for any finite set of positive indices, including the active tail. -/
theorem sum_L_le {k r : ℕ} (hk : 3 ≤ k) (hr₀ : 1 ≤ r) (hr : r < k) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i) : (∑ i ∈ s, L k r i) ≤ 77 / 95 := by
  rcases (show k = 3 ∨ 4 ≤ k by omega) with rfl | hk'
  · exact sum_L_three_le hr₀ hr s hs
  · exact (sum_L_ge_four_le hk' hr₀ hr s hs).trans (by norm_num)

end

end D5.S3.Zeros.NegativeIndexFibonacciStrictCoefficients
