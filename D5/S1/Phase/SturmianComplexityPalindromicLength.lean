/- GID: D5/S1/Phase/SturmianComplexityPalindromicLength
   generality: I
   mirror-B: D5/B/S1/Phase/SturmianComplexityPalindromicLength
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Sturmian complexity and bounded partial quotients give a positive logarithmic limsup. -/

import D5.S1.Phase.CharacteristicPalindromeScore
import D5.S1.Words.Complexity.SturmianFactorLanguage
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Logarithmic palindromic length from Sturmian complexity

In Conjecture 6 of Ambrož and Pelantová, arXiv:1808.08879v1, the word is
specified by the cardinality of each factor set and the slope is the
frequency of the letter one. The characteristic witnesses transfer to this
factor language. Bounded partial quotients bound the logarithm of the witness
length by a linear function of the continuant index.
-/

compile_only_with_mathlib

namespace D5.S1.Phase.SturmianPalindromicLength

open D5.S1.Phase.CharacteristicPalindromeScore
open D5.S1.Words.Complexity
open D5.S1.Words.FridPrefix
open D5.S1.Words.Mechanical
open Filter

noncomputable section

/-- The maximum palindromic length of the length-n factors of u.
The factor set is nonempty because it contains the prefix. -/
def maxFactorPalindromicLength (u : ℕ → Bool) (n : ℕ) : ℕ :=
  (wordFactorSet u n).sup fun v => PL (List.ofFn v)

/-- Every nonnegative constant strictly below the explicit bound is attained at
arbitrarily large lengths in the fixed Sturmian word's factor language. -/
theorem frequently_log_lt_of_characteristic_language {α : ℝ} {B : ℕ}
    (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (hB : BoundedPartialQuotients α B)
    {u : ℕ → Bool} (hu : ∀ n, wordFactorSet u n = wordFactorSet (lowerMechanicalWord α α) n) {c : ℝ} (hc : 0 ≤ c)
    (hc' : c < 1 / (64 * Real.pi * Real.log ((B : ℝ) + 1))) :
    ∃ᶠ n : ℕ in atTop, 2 ≤ n ∧
      c < (maxFactorPalindromicLength u n : ℝ) / Real.log (n : ℝ) := by
  have hBpos : 1 ≤ B := by
    obtain ⟨a, ha, haB, _⟩ := hB 0
    exact ha.trans haB
  let K := 64 * Real.pi
  let L := Real.log ((B : ℝ) + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < B + 1 by omega))
  have hgap : 0 < 1 - c * (K * L) :=
    sub_pos.mpr ((lt_div_iff₀ (mul_pos hK hL)).mp hc')
  rw [frequently_atTop]
  intro N
  obtain ⟨M, hM⟩ := pinned_characteristic_witnesses_eventually_ge hα h0 h1 (max N 2)
  obtain ⟨j, hj⟩ := exists_nat_gt ((4 + c * K * (Real.log 4 + L)) / (1 - c * (K * L)))
  let m := max M j
  obtain ⟨n, _, hn, hnq, hpl⟩ := hM m (le_max_left _ _)
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  have hnReal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hw : wordFactor (lowerMechanicalWord α α) n 0 ∈ wordFactorSet u n := by
    rw [hu n]
    exact mem_wordFactorSet.mpr ⟨0, rfl⟩
  have hmax : PL (lowerMechanicalFactor α α n 0) ≤ maxFactorPalindromicLength u n :=
    Finset.le_sup (f := fun v => PL (List.ofFn v)) hw
  have hPL : ((m : ℝ) - 4) / K ≤ (maxFactorPalindromicLength u n : ℝ) :=
    Nat.ceil_le.mp (hpl.trans hmax)
  have hnBound : (n : ℝ) ≤ 4 * ((B : ℝ) + 1) ^ (m + 1) := by
    exact_mod_cast hnq.trans (Nat.mul_le_mul_left 4 (pinned_denominator_le_pow hα hB (m + 1)))
  have hlog := Real.log_le_log (zero_lt_one.trans hnReal) hnBound
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
    (by positivity : ((B : ℝ) + 1) ^ (m + 1) ≠ 0),
    Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  change Real.log (n : ℝ) ≤ Real.log 4 + ((m : ℝ) + 1) * L at hlog
  have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right M j
  have hmargin := (div_lt_iff₀ hgap).mp (hj.trans_le hjm)
  have hstrict : c * (Real.log 4 + ((m : ℝ) + 1) * L) < ((m : ℝ) - 4) / K := by
    apply (lt_div_iff₀ hK).mpr
    nlinarith only [hmargin]
  refine ⟨n, (le_max_left N 2).trans hn, hn2, (lt_div_iff₀ (Real.log_pos hnReal)).mpr ?_⟩
  exact ((mul_le_mul_of_nonneg_left hlog hc).trans_lt hstrict).trans_le hPL

/-- The bounded-type logarithmic limsup lower bound, with a positive explicit
constant. Extended reals allow a limsup independently of any upper estimate. -/
theorem log_limsup_lower_bound_of_characteristic_language {α : ℝ} {B : ℕ}
    (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (hB : BoundedPartialQuotients α B)
    {u : ℕ → Bool} (hu : ∀ n, wordFactorSet u n = wordFactorSet (lowerMechanicalWord α α) n) :
    (0 : EReal) < ((1 / (64 * Real.pi * Real.log ((B : ℝ) + 1)) : ℝ) : EReal) ∧
    ((1 / (64 * Real.pi * Real.log ((B : ℝ) + 1)) : ℝ) : EReal) ≤
      limsup (fun n : ℕ =>
        (((maxFactorPalindromicLength u n : ℝ) / Real.log (n : ℝ)) : EReal)) atTop := by
  let C := 1 / (64 * Real.pi * Real.log ((B : ℝ) + 1))
  have hC : 0 < C := by
    obtain ⟨a, ha, haB, _⟩ := hB 0
    have hL : 0 < Real.log ((B : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (show 1 < B + 1 by omega))
    dsimp [C]
    positivity
  refine ⟨EReal.coe_lt_coe hC, ?_⟩
  let ratio (n : ℕ) : EReal := (maxFactorPalindromicLength u n : ℝ) / Real.log (n : ℝ)
  change (C : EReal) ≤ limsup ratio atTop
  apply (Filter.le_limsup_iff (f := atTop) (u := ratio) (x := (C : EReal))).2
  intro y hy
  obtain ⟨c, hyc, hc⟩ := EReal.lt_iff_exists_real_btwn.mp hy
  have hc' : max c 0 < C := max_lt_iff.mpr ⟨EReal.coe_lt_coe_iff.mp hc, hC⟩
  exact (frequently_log_lt_of_characteristic_language hα h0 h1 hB hu
    (le_max_right c 0) hc').mono fun _ hn =>
      hyc.trans (EReal.coe_lt_coe ((le_max_left c 0).trans_lt hn.2))

/-- A Sturmian word whose true-letter frequency has bounded partial quotients
has a positive logarithmic palindromic-length limsup. -/
theorem sturmian_complexity_log_limsup_lower_bound {α : ℝ} {B : ℕ}
    (hB : BoundedPartialQuotients α B)
    {u : ℕ → Bool} (hfreq : Tendsto (fun n : ℕ => (factorTrueCount u 0 n : ℝ) / (n : ℝ))
      atTop (nhds α)) (hcomplexity : ∀ n, (wordFactorSet u n).card = n + 1) :
    (0 : EReal) < ((1 / (64 * Real.pi * Real.log ((B : ℝ) + 1)) : ℝ) : EReal) ∧
    ((1 / (64 * Real.pi * Real.log ((B : ℝ) + 1)) : ℝ) : EReal) ≤
      limsup (fun n : ℕ =>
        (((maxFactorPalindromicLength u n : ℝ) / Real.log (n : ℝ)) : EReal)) atTop := by
  have hα : Irrational α := by
    by_contra hn
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hn
    obtain ⟨k, hk⟩ := (GenContFract.terminates_iff_rat α).mpr ⟨q, hq⟩
    obtain ⟨a, _, _, ha⟩ := hB k
    change (GenContFract.of α).TerminatedAt k at hk
    rw [GenContFract.terminatedAt_iff_s_none, ha] at hk
    simp at hk
  have hcount (n : ℕ) : 0 ≤ factorTrueCount u 0 n ∧ factorTrueCount u 0 n ≤ (n : ℤ) := by
    simp only [factorTrueCount, Nat.zero_add]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      cases u n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have h0 : 0 ≤ α := by
    apply ge_of_tendsto hfreq
    exact Eventually.of_forall fun n => div_nonneg (by exact_mod_cast (hcount n).1) (by positivity)
  have h1 : α ≤ 1 := by
    apply le_of_tendsto hfreq
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    exact (div_le_one hn').mpr (by exact_mod_cast (hcount n).2)
  have ha0 : 0 < α := lt_of_le_of_ne h0 (by simpa only [Nat.cast_zero] using (hα.ne_nat 0).symm)
  have ha1 : α < 1 := lt_of_le_of_ne h1 (by simpa only [Nat.cast_one] using hα.ne_nat 1)
  exact log_limsup_lower_bound_of_characteristic_language hα ha0 ha1 hB
    (characteristic_factor_language_of_complexity hα ha0 ha1 hfreq hcomplexity)

#print axioms frequently_log_lt_of_characteristic_language
#print axioms log_limsup_lower_bound_of_characteristic_language
#print axioms sturmian_complexity_log_limsup_lower_bound

end

end D5.S1.Phase.SturmianPalindromicLength
