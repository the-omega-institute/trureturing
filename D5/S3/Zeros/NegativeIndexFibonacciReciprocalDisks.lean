/- GID: D5/S3/Zeros/NegativeIndexFibonacciReciprocalDisks
   generality: I
   mirror-B: D5/B/S3/Zeros/NegativeIndexFibonacciReciprocalDisks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The reciprocal sum and the zero-remainder factor for Mane's upper bound are zero-free
     on their stated disks. -/

/- Source: S. R. Mane, Identically vanishing k-generalized Fibonacci polynomials,
     arXiv:2507.11596v5, §6, Conjecture 6.6 (upper-bound clause).
     https://arxiv.org/html/2507.11596v5#S6.Thmtheorem6
   Preregistration: https://github.com/the-omega-institute/trureturing/issues/43471
   Definitions (proof_shape: not-applicable):
   positiveRemainderMajorant: consumers: positive_remainder_factorial_majorant,
     positive_remainder_step, positive_remainder_antitone, positive_remainder_at_three,
     positive_remainder_sum_le, positive_remainder_derivative_le,
     norm_deriv_reciprocalSum_sub_id_le.
   zeroRemainderMajorant: consumers: zero_remainder_expand, zero_remainder_step,
     zero_remainder_at_three, zero_remainder_antitoneOn, zero_remainder_sum_le,
     zero_remainder_term_le, norm_zero_remainder_sum_le.

   Private proofs and their consumers:
   factorial_ratio_le: positive_remainder_factorial_majorant.
   positive_remainder_factorial_majorant: positive_remainder_derivative_le.
   reciprocal_factorial_step: positive_remainder_step, zero_remainder_step.
   zero_remainder_expand: zero_remainder_step, zero_remainder_antitoneOn.
   positive_remainder_step, positive_remainder_at_three: positive_remainder_sum_le.
   zero_remainder_step, zero_remainder_at_three: zero_remainder_sum_le.
   sum_range_le_of_geometric_step: sum_active_le_of_geometric_step.
   reciprocal_factorial_antitone: positive_remainder_antitone, zero_remainder_antitoneOn.
   positive_remainder_antitone: positive_remainder_sum_le.
   zero_remainder_antitoneOn: zero_remainder_sum_le.
   sum_active_le_of_geometric_step: positive_remainder_sum_le, zero_remainder_sum_le.
   positive_remainder_sum_le: norm_deriv_reciprocalSum_sub_id_le.
   zero_remainder_sum_le: norm_zero_remainder_sum_le.
   positive_remainder_choose_ratio_le: positive_remainder_rescaled_choose_ratio_le.
   positive_remainder_rescaled_choose_ratio_le, factor_derivative_bound,
     derivative_bracket_le: positive_remainder_derivative_le.
   hasDerivAt_pow_mul_sub_div_one_sub_pow: norm_deriv_pow_mul_sub_div_one_sub_pow_le,
     differentiableAt_reciprocalTerm.
   norm_deriv_pow_mul_sub_div_one_sub_pow_le: positive_remainder_derivative_le.
   positive_remainder_derivative_le: norm_deriv_reciprocalSum_sub_id_le.
   active_indices_erase_zero_conditions: norm_deriv_reciprocalSum_sub_id_le,
     reciprocalSum_endpoint_re_nonpos.
   radius_lt_one: ne_one_of_norm_le_radius, reciprocalSum_endpoint_re_nonpos.
   ne_one_of_norm_le_radius: norm_deriv_reciprocalSum_sub_id_le, normalized_ne_zero_of_norm_lt.
   differentiableAt_reciprocalTerm: differentiableAt_reciprocalSum,
     norm_deriv_reciprocalSum_sub_id_le.
   differentiableAt_reciprocalSum, norm_deriv_reciprocalSum_sub_id_le, reciprocalSum_conj,
     reciprocalSum_endpoint_re_nonpos, ne_zero_of_norm_lt_of_deriv_sub_id_le:
     normalized_ne_zero_of_norm_lt.
   one_sub_reciprocal_pos: zero_remainder_choose_le, norm_normalized_numerator_le,
     zero_remainder_term_le.
   one_sub_radius_le_norm: norm_normalized_numerator_le, zero_remainder_term_le.
   descFactorial_split_two: zero_remainder_choose_le.
   zero_remainder_choose_le, norm_normalized_numerator_le: zero_remainder_term_le.
   zero_remainder_term_le, zero_remainder_sum_le: norm_zero_remainder_sum_le.
   norm_zero_remainder_sum_le: one_add_zero_remainder_sum_ne_zero.

   normalized_ne_zero_of_norm_lt:
   proof_shape: content
   escape_witness: norm_deriv_reciprocalSum_sub_id_le bounds the derivative of the
     reciprocal sum minus the identity by 105 / 118 on the closed reciprocal disk.
   Consumer: NegativeIndexFibonacciAmplitudeBound.root_norm_pow_le.
   one_add_zero_remainder_sum_ne_zero:
   proof_shape: content
   escape_witness: norm_zero_remainder_sum_le bounds the correction by 40 / 59 on
     the closed reciprocal disk after the zero at the origin is factored out.
   Consumer: NegativeIndexFibonacciAmplitudeBound.root_norm_pow_le.
   admission_basis: escape-witness
   Direct frozen dependencies: none.
   Same-delivery dependency:
     D5/S3/Zeros/NegativeIndexFibonacciReciprocal.zeroRemainderTerm
       statement_id: sha256:17d673a8596f811e42a52945633483d7c82db997584d832aacc722cb903fbae8
-/

import D5.S3.Zeros.NegativeIndexFibonacciReciprocal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Zeros.NegativeIndexFibonacciReciprocalDisks

open scoped BigOperators ComplexConjugate
open D5.S3.Zeros.NegativeIndexFibonacciReciprocal
  (activeIndices reciprocalTerm reciprocalSum reciprocalSum_eq_affine_add_tail zeroRemainderTerm)

/-! ## Factorial majorants -/

section

open Nat

/-- The derivative majorant for a positive remainder. -/
private noncomputable def positiveRemainderMajorant (p : ℕ) : ℝ :=
  1 / ((p - 1)! : ℝ) + 2 * (1 / (p ! : ℝ)) + 1 / ((p + 1)! : ℝ)

/-- The majorant for a zero-remainder summand after dividing by the reciprocal variable. -/
private noncomputable def zeroRemainderMajorant (p : ℕ) : ℝ :=
  ((p : ℝ) + 1) / (p ! : ℝ)

/-- Compare the ascending products starting at 2 and at \(r+1\). -/
private theorem factorial_ratio_le {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    (r ! : ℝ) / ((r + d)! : ℝ) ≤ 1 / ((d + 1)! : ℝ) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul]
  exact_mod_cast (calc
    r ! * (d + 1)! = r ! * (2 : ℕ).ascFactorial d := by
      rw [Nat.add_comm d 1, ← Nat.factorial_mul_ascFactorial 1 d, Nat.factorial_one, one_mul]
    _ ≤ r ! * (r + 1).ascFactorial d :=
      Nat.mul_le_mul_left _ (Nat.ascFactorial_le d (by omega))
    _ = (r + d)! := Nat.factorial_mul_ascFactorial r d)

private theorem positive_remainder_factorial_majorant {r p : ℕ} (hr : 1 ≤ r) (hp : 1 ≤ p) :
    (r ! : ℝ) / ((r + p)! : ℝ) *
      (1 + ((p : ℝ) + 1) * ((r : ℝ) + p + 1)) ≤ positiveRemainderMajorant p := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = n + 1 := ⟨p - 1, by omega⟩
  calc
    _ = ((n : ℝ) + 2) * ((r ! : ℝ) / ((r + n)! : ℝ)) +
        ((n : ℝ) + 3) * ((r ! : ℝ) / ((r + (n + 1))! : ℝ)) := by
      rw [show r + (n + 1) = r + n + 1 by omega, Nat.factorial_succ]
      push_cast
      field_simp [show ((r + n)! : ℝ) ≠ 0 by positivity,
        show (r : ℝ) + n + 1 ≠ 0 by positivity]
      ring
    _ ≤ ((n : ℝ) + 2) * (1 / ((n + 1)! : ℝ)) +
        ((n : ℝ) + 3) * (1 / (((n + 1) + 1)! : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (factorial_ratio_le hr n) (by positivity))
        (mul_le_mul_of_nonneg_left (factorial_ratio_le hr (n + 1)) (by positivity))
    _ = positiveRemainderMajorant (n + 1) := by
      rw [positiveRemainderMajorant, show n + 1 - 1 = n by omega]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [show (n ! : ℝ) ≠ 0 by positivity,
        show (n : ℝ) + 1 ≠ 0 by positivity,
        show (n : ℝ) + 1 + 1 ≠ 0 by positivity]
      ring

/-- The first three added factors are at least 3, 4 and 5. -/
private theorem reciprocal_factorial_step {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    (1 : ℝ) / ((n + d)! : ℝ) ≤ (1 / (n ! : ℝ)) / 60 := by
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simp only [one_mul]
  exact_mod_cast (calc
    n ! * 60 = 5 * (4 * (3 * n !)) := by ring
    _ ≤ (n + 3) * ((n + 2) * ((n + 1) * n !)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul_right _ (by omega)))
    _ = (n + 3)! := by
      rw [show n + 3 = n + 1 + 1 + 1 by omega]
      simp only [Nat.factorial_succ]
    _ ≤ (n + d)! := Nat.factorial_le (by omega))

private theorem positive_remainder_step {p d : ℕ} (hp : 3 ≤ p) (hd : 3 ≤ d) :
    positiveRemainderMajorant (p + d) ≤ positiveRemainderMajorant p / 60 := by
  unfold positiveRemainderMajorant
  rw [show p + d - 1 = (p - 1) + d by omega, show p + d + 1 = (p + 1) + d by omega]
  calc
    _ ≤ (1 / ((p - 1)! : ℝ)) / 60 + 2 * ((1 / (p ! : ℝ)) / 60) +
        (1 / ((p + 1)! : ℝ)) / 60 :=
      add_le_add
        (add_le_add (reciprocal_factorial_step (by omega) hd)
          (mul_le_mul_of_nonneg_left (reciprocal_factorial_step (by omega) hd) (by norm_num)))
        (reciprocal_factorial_step (by omega) hd)
    _ = _ := by ring

private theorem zero_remainder_expand {p : ℕ} (hp : 1 ≤ p) :
    zeroRemainderMajorant p = 1 / ((p - 1)! : ℝ) + 1 / (p ! : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = n + 1 := ⟨p - 1, by omega⟩
  rw [zeroRemainderMajorant, show n + 1 - 1 = n by omega, Nat.factorial_succ]
  push_cast
  field_simp [show (n ! : ℝ) ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]

private theorem zero_remainder_step {p d : ℕ} (hp : 3 ≤ p) (hd : 3 ≤ d) :
    zeroRemainderMajorant (p + d) ≤ zeroRemainderMajorant p / 60 := by
  rw [zero_remainder_expand (show 1 ≤ p + d by omega),
    zero_remainder_expand (show 1 ≤ p by omega), show p + d - 1 = (p - 1) + d by omega, add_div]
  exact add_le_add (reciprocal_factorial_step (by omega) hd)
    (reciprocal_factorial_step (by omega) hd)

private theorem positive_remainder_at_three : positiveRemainderMajorant 3 = 7 / 8 := by
  norm_num [positiveRemainderMajorant, Nat.factorial_succ]

private theorem zero_remainder_at_three : zeroRemainderMajorant 3 = 2 / 3 := by
  norm_num [zeroRemainderMajorant, Nat.factorial_succ]

end

/-! ## Summing the majorants -/

section

open Nat

/-- Every partial sum is bounded by the full geometric majorant with ratio `1 / 60`. -/
private theorem sum_range_le_of_geometric_step (N : ℕ) {a : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h₀ : a 0 ≤ M) (hstep : ∀ n, a (n + 1) ≤ a n / 60) :
    (∑ n ∈ Finset.range N, a n) ≤ 60 * M / 59 := by
  induction N generalizing a M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have htail : (∑ n ∈ Finset.range N, a (n + 1)) ≤ 60 * (M / 60) / 59 :=
      ih (a := fun n => a (n + 1)) (M := M / 60) (by positivity)
        ((hstep 0).trans (div_le_div_of_nonneg_right h₀ (by norm_num)))
        (fun n => hstep (n + 1))
    calc
      _ ≤ 60 * (M / 60) / 59 + M := add_le_add htail h₀
      _ = _ := by ring

private theorem reciprocal_factorial_antitone :
    Antitone (fun n : ℕ => (1 : ℝ) / (n ! : ℝ)) := by
  intro m n hmn
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (Nat.monotone_factorial hmn)

private theorem positive_remainder_antitone : Antitone positiveRemainderMajorant := by
  intro p q hpq
  unfold positiveRemainderMajorant
  exact add_le_add
    (add_le_add (reciprocal_factorial_antitone (Nat.sub_le_sub_right hpq 1))
      (mul_le_mul_of_nonneg_left (reciprocal_factorial_antitone hpq) (by norm_num)))
    (reciprocal_factorial_antitone (Nat.add_le_add_right hpq 1))

private theorem zero_remainder_antitoneOn :
    AntitoneOn zeroRemainderMajorant (Set.Ici (1 : ℕ)) := by
  intro p hp q hq hpq
  rw [zero_remainder_expand hq, zero_remainder_expand hp]
  exact add_le_add (reciprocal_factorial_antitone (Nat.sub_le_sub_right hpq 1))
    (reciprocal_factorial_antitone hpq)

/-- A finite set of positive indices fits inside the interval up to its maximum. -/
private theorem sum_active_le_of_geometric_step (s : Finset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i) {k : ℕ} (hk : 3 ≤ k) {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ p, 0 ≤ f p) (hM : 0 ≤ M) (h₀ : f k ≤ M)
    (hstep : ∀ ⦃p d⦄, 3 ≤ p → 3 ≤ d → f (p + d) ≤ f p / 60) :
    (∑ i ∈ s, f (k * i)) ≤ 60 * M / 59 := by
  have hsubset : s ⊆ Finset.Ico 1 (s.sup id + 1) := by
    intro i hi
    exact Finset.mem_Ico.mpr ⟨hs i hi, Finset.mem_range.mp (Finset.subset_range_sup_succ s hi)⟩
  calc
    _ ≤ ∑ i ∈ Finset.Ico 1 (s.sup id + 1), f (k * i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun i _ _ => hf (k * i))
    _ = ∑ n ∈ Finset.range (s.sup id), f (k * (n + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    _ ≤ 60 * M / 59 := by
      apply sum_range_le_of_geometric_step (a := fun n => f (k * (n + 1))) _ hM
      · simpa only [Nat.zero_add, Nat.mul_one] using h₀
      · intro n
        rw [Nat.mul_add k (n + 1) 1, Nat.mul_one]
        have hle : k ≤ k * (n + 1) := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1 ≤ n + 1 by omega)
        exact hstep (hk.trans hle) hk

private theorem positive_remainder_sum_le {k : ℕ} (hk : 3 ≤ k) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i) :
    (∑ i ∈ s, positiveRemainderMajorant (k * i)) ≤ 105 / 118 := by
  have h₀ : positiveRemainderMajorant k ≤ 7 / 8 :=
    (positive_remainder_antitone hk).trans_eq positive_remainder_at_three
  calc
    _ ≤ 60 * (7 / 8 : ℝ) / 59 :=
      sum_active_le_of_geometric_step s hs hk
        (fun p => by unfold positiveRemainderMajorant; positivity)
        (by norm_num) h₀ (fun {_ _} hp hd => positive_remainder_step hp hd)
    _ = _ := by norm_num

private theorem zero_remainder_sum_le {k : ℕ} (hk : 3 ≤ k) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i) :
    (∑ i ∈ s, zeroRemainderMajorant (k * i)) ≤ 40 / 59 := by
  have h₀ : zeroRemainderMajorant k ≤ 2 / 3 :=
    (zero_remainder_antitoneOn (show 1 ≤ 3 by decide) (show 1 ≤ k by omega) hk).trans_eq
      zero_remainder_at_three
  calc
    _ ≤ 60 * (2 / 3 : ℝ) / 59 :=
      sum_active_le_of_geometric_step s hs hk
        (fun p => by unfold zeroRemainderMajorant; positivity)
        (by norm_num) h₀ (fun {_ _} hp hd => zero_remainder_step hp hd)
    _ = _ := by norm_num

end

/-! ## Positive-remainder binomial estimates -/

/-- Compare the first `r` descending factors, keeping the leading factor `N / h`.
The tail has `p` factors, each at most `h - 2`. -/
private theorem positive_remainder_choose_ratio_le {h N r p : ℕ}
    (hN : N < h) (hr : 1 ≤ r) (hj : r + p ≤ N) :
    (N.choose (r + p) : ℝ) / (h.choose r : ℝ) ≤
      (N : ℝ) / (h : ℝ) * ((r.factorial : ℝ) / ((r + p).factorial : ℝ)) *
        ((h : ℝ) - 2) ^ p := by
  have hfirst (n : ℕ) (hn : 1 ≤ n) (s : ℕ) :
      n.descFactorial (s + 1) = n * (n - 1).descFactorial s := by
    simpa only [Nat.sub_add_cancel hn] using Nat.succ_descFactorial_succ (n - 1) s
  have hhead : N.descFactorial r * h ≤ N * h.descFactorial r := by
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 1 := ⟨r - 1, by omega⟩
    rw [hfirst N (by omega), hfirst h (by omega)]
    calc
      _ = N * h * (N - 1).descFactorial s := by ac_rfl
      _ ≤ N * h * (h - 1).descFactorial s :=
        Nat.mul_le_mul_left _ (Nat.descFactorial_le _ (Nat.sub_le_sub_right hN.le 1))
      _ = _ := by ac_rfl
  have htail : (N - r).descFactorial p ≤ (h - 2) ^ p :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) p)
  have hsplit : N.descFactorial (r + p) = (N - r).descFactorial p * N.descFactorial r := by
    simpa only [Nat.add_sub_cancel_left] using
      (Nat.descFactorial_mul_descFactorial (n := N) (k := r) (m := r + p) (by omega)).symm
  have hproduct : N.descFactorial (r + p) * h ≤ N * (h - 2) ^ p * h.descFactorial r := by
    calc
      _ = (N - r).descFactorial p * (N.descFactorial r * h) := by rw [hsplit, Nat.mul_assoc]
      _ ≤ (h - 2) ^ p * (N * h.descFactorial r) := Nat.mul_le_mul htail hhead
      _ = _ := by ac_rfl
  have hratio : (N.descFactorial (r + p) : ℝ) / (h.descFactorial r : ℝ) ≤
      (N : ℝ) / (h : ℝ) * ((h : ℝ) - 2) ^ p := by
    have hh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hdesc : (0 : ℝ) < (h.descFactorial r : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (show r ≤ h by omega)
    rw [div_mul_eq_mul_div₀]
    apply (div_le_div_iff₀ hdesc hh).2
    have hcast : ((h - 2 : ℕ) : ℝ) = (h : ℝ) - 2 := by
      simp only [Nat.cast_sub (show 2 ≤ h by omega), Nat.cast_ofNat]
    rw [← hcast]
    exact_mod_cast hproduct
  have hchoose (n m : ℕ) : (n.choose m : ℝ) = (n.descFactorial m : ℝ) / (m.factorial : ℝ) := by
    apply (eq_div_iff (by positivity)).2
    exact_mod_cast ((Nat.mul_comm (n.choose m) m.factorial).trans
      (Nat.descFactorial_eq_factorial_mul_choose n m).symm)
  calc
    _ = (N.descFactorial (r + p) : ℝ) / (h.descFactorial r : ℝ) *
        ((r.factorial : ℝ) / ((r + p).factorial : ℝ)) := by
      rw [hchoose N, hchoose h, div_div_eq_mul_div, div_mul_div_comm,
        div_mul_eq_mul_div₀, div_div, mul_comm (↑(r + p).factorial : ℝ)]
    _ ≤ ((N : ℝ) / (h : ℝ) * ((h : ℝ) - 2) ^ p) *
        ((r.factorial : ℝ) / ((r + p).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := mul_right_comm _ _ _

/-- On the positive-remainder disk, the radius factor absorbs the tail bound. -/
private theorem positive_remainder_rescaled_choose_ratio_le {h i r k : ℕ}
    (hi : 1 ≤ i) (hr : 1 ≤ r) (hk : 1 ≤ k) (hj : r + k * i ≤ h - i) :
    let N := h - i
    let p := k * i
    let q := p + i
    let j := r + p
    let R : ℝ := 1 / (h : ℝ)
    (N.choose j : ℝ) / (h.choose r : ℝ) * R ^ p / (1 - R) ^ q ≤
      (N : ℝ) / (h : ℝ) * ((r.factorial : ℝ) / (j.factorial : ℝ)) := by
  intro N p q j R
  have hjN : r + p ≤ N := hj
  have hNh : N < h := by dsimp only [N]; omega
  have hh : (1 : ℝ) < (h : ℝ) := by exact_mod_cast (show 1 < h by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := zero_lt_one.trans hh
  have hR_nonneg : 0 ≤ R := one_div_nonneg.mpr hh_pos.le
  have hR_lt_one : R < 1 :=
    (div_lt_iff₀ hh_pos).2 (by simpa only [one_mul] using hh)
  have hgap : 0 < 1 - R := sub_pos.mpr hR_lt_one
  have hRmul : (h : ℝ) * R = 1 := mul_div_cancel₀ _ hh_pos.ne'
  have hqp : q ≤ 2 * p := by
    have hip : i ≤ p := by
      simpa only [p, one_mul] using Nat.mul_le_mul_right i hk
    dsimp only [q]
    omega
  have hh_sub : 0 ≤ (h : ℝ) - 2 := by
    exact sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ h by omega))
  have hbase : (h : ℝ) - 2 ≤ (h : ℝ) * (1 - R) ^ 2 := by
    calc
      (h : ℝ) - 2 ≤ (h : ℝ) - 2 + (h : ℝ) * R ^ 2 :=
        le_add_of_nonneg_right (by positivity)
      _ = (h : ℝ) - 2 * ((h : ℝ) * R) + (h : ℝ) * R ^ 2 := by rw [hRmul, mul_one]
      _ = _ := by ring
  have hpower : ((h : ℝ) - 2) ^ p * R ^ p ≤ (1 - R) ^ q := by
    calc
      _ = (((h : ℝ) - 2) * R) ^ p := (mul_pow _ _ _).symm
      _ ≤ ((h : ℝ) * (1 - R) ^ 2 * R) ^ p :=
        pow_le_pow_left₀ (mul_nonneg hh_sub hR_nonneg)
          (mul_le_mul_of_nonneg_right hbase hR_nonneg) p
      _ = (1 - R) ^ (2 * p) := by
        rw [mul_right_comm (h : ℝ) _ R, hRmul, one_mul, ← pow_mul]
      _ ≤ _ := pow_le_pow_of_le_one hgap.le (sub_le_self _ hR_nonneg) hqp
  have hchoose := positive_remainder_choose_ratio_le hNh hr hjN
  apply (div_le_iff₀ (pow_pos hgap q)).2
  calc
    _ ≤ (N : ℝ) / (h : ℝ) * ((r.factorial : ℝ) / (j.factorial : ℝ)) *
        ((h : ℝ) - 2) ^ p * R ^ p :=
      mul_le_mul_of_nonneg_right hchoose (pow_nonneg hR_nonneg p)
    _ = (N : ℝ) / (h : ℝ) * ((r.factorial : ℝ) / (j.factorial : ℝ)) *
        (((h : ℝ) - 2) ^ p * R ^ p) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpower (by positivity)

/-! ## Derivatives of reciprocal summands -/

/-- The three product-rule terms for the derivative away from `z = 1`. -/
private theorem hasDerivAt_pow_mul_sub_div_one_sub_pow (p q : ℕ) (a : ℝ) {z : ℂ}
    (hz : z ≠ 1) :
    HasDerivAt (fun w : ℂ => w ^ p * (w - (a : ℂ)) / (1 - w) ^ q)
      ((p : ℂ) * z ^ (p - 1) * (z - (a : ℂ)) / (1 - z) ^ q +
        z ^ p / (1 - z) ^ q +
        (q : ℂ) * z ^ p * (z - (a : ℂ)) / (1 - z) ^ (q + 1)) z := by
  have hshift : HasDerivAt (fun w : ℂ => w - (a : ℂ)) 1 z :=
    (hasDerivAt_id' z).sub_const (a : ℂ)
  have hexponent : -(q : ℤ) - 1 = -((q + 1 : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_one, neg_add, sub_eq_add_neg]
  have hreciprocal : HasDerivAt (fun w : ℂ => ((1 - w) ^ q)⁻¹)
      ((q : ℂ) * ((1 - z) ^ (q + 1))⁻¹) z := by
    have hbase : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
    simpa only [Function.comp_def, hexponent, zpow_neg, zpow_natCast, Int.cast_neg,
      Int.cast_natCast, neg_mul, mul_neg_one, neg_neg] using
      (hasDerivAt_zpow (-(q : ℤ)) (1 - z) (Or.inl hbase)).comp z
        ((hasDerivAt_id' z).const_sub 1)
  have hthird :
      z ^ p * (z - (a : ℂ)) * ((q : ℂ) * ((1 - z) ^ (q + 1))⁻¹) =
        (q : ℂ) * z ^ p * (z - (a : ℂ)) * ((1 - z) ^ (q + 1))⁻¹ := by
    ac_rfl
  simpa only [div_eq_mul_inv, mul_one, add_mul, hthird] using
    ((hasDerivAt_pow p z).fun_mul hshift).fun_mul hreciprocal

/-- A uniform bound for the derivative on the closed disk of radius `R < 1`. -/
private theorem norm_deriv_pow_mul_sub_div_one_sub_pow_le (p q : ℕ) {a R : ℝ} {z : ℂ}
    (ha : 0 ≤ a) (hz : ‖z‖ ≤ R) (hR : R < 1) :
    ‖deriv (fun w : ℂ => w ^ p * (w - (a : ℂ)) / (1 - w) ^ q) z‖ ≤
      (p : ℝ) * R ^ (p - 1) * (R + a) / (1 - R) ^ q +
        R ^ p / (1 - R) ^ q +
        (q : ℝ) * R ^ p * (R + a) / (1 - R) ^ (q + 1) := by
  have hR_nonneg : 0 ≤ R := (norm_nonneg z).trans hz
  have hgap : 0 < 1 - R := sub_pos.mpr hR
  have hden : 1 - R ≤ ‖(1 : ℂ) - z‖ := by
    calc
      1 - R ≤ ‖(1 : ℂ)‖ - ‖z‖ := by
        rw [norm_one]
        exact sub_le_sub_left hz 1
      _ ≤ ‖(1 : ℂ) - z‖ := norm_sub_norm_le _ _
  have hshift : ‖z - (a : ℂ)‖ ≤ R + a := by
    calc
      ‖z - (a : ℂ)‖ ≤ ‖z‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
      _ ≤ R + a := by
        rw [Complex.norm_of_nonneg ha]
        exact add_le_add hz le_rfl
  have hpow (n : ℕ) : ‖z‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg z) hz n
  have hden_pow (n : ℕ) : (1 - R) ^ n ≤ ‖(1 : ℂ) - z‖ ^ n :=
    pow_le_pow_left₀ hgap.le hden n
  have hterm (n k m : ℕ) :
      ‖(n : ℂ) * z ^ k * (z - (a : ℂ)) / (1 - z) ^ m‖ ≤
        (n : ℝ) * R ^ k * (R + a) / (1 - R) ^ m := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    have hcoefficient : 0 ≤ (n : ℝ) * R ^ k :=
      mul_nonneg n.cast_nonneg (pow_nonneg hR_nonneg k)
    exact div_le_div₀ (mul_nonneg hcoefficient (add_nonneg hR_nonneg ha))
      (mul_le_mul (mul_le_mul_of_nonneg_left (hpow k) n.cast_nonneg)
        hshift (norm_nonneg _) hcoefficient) (pow_pos hgap m) (hden_pow m)
  have hmiddle : ‖z ^ p / (1 - z) ^ q‖ ≤ R ^ p / (1 - R) ^ q := by
    rw [norm_div, norm_pow, norm_pow]
    exact div_le_div₀ (pow_nonneg hR_nonneg p) (hpow p) (pow_pos hgap q) (hden_pow q)
  have hz_ne_one : z ≠ 1 := by
    rintro rfl
    exact hR.not_ge (by simpa only [norm_one] using hz)
  rw [(hasDerivAt_pow_mul_sub_div_one_sub_pow p q a hz_ne_one).deriv]
  exact norm_add_le_of_le (norm_add_le_of_le (hterm p (p - 1) q) hmiddle)
    (hterm q p (q + 1))

/-! ## Positive-remainder derivative estimates -/

/-- Factor the three terms of the derivative bound at a positive radius below one. -/
private theorem factor_derivative_bound {p q : ℕ} {R a c : ℝ}
    (hp : 1 ≤ p) (hR : 0 < R) (hR_lt_one : R < 1) :
    c * ((p : ℝ) * R ^ (p - 1) * (R + a) / (1 - R) ^ q +
        R ^ p / (1 - R) ^ q +
        (q : ℝ) * R ^ p * (R + a) / (1 - R) ^ (q + 1)) =
      c * R ^ p / (1 - R) ^ q * (1 + ((p : ℝ) / R + (q : ℝ) / (1 - R)) * (R + a)) := by
  have hpow : R ^ (p - 1) = R ^ p / R := by
    apply (eq_div_iff hR.ne').2
    rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [hpow, pow_succ (1 - R) q]
  field_simp [hR.ne', (sub_pos.mpr hR_lt_one).ne']
  ring

/-- The factor `N / h` from the choose ratio controls the derivative bracket. -/
private theorem derivative_bracket_le {h N p q j : ℕ}
    (hh : 1 < h) (hN : 0 < N) (hNh : N ≤ h) (hq : q ≤ h - 1) :
    let R : ℝ := 1 / (h : ℝ)
    (N : ℝ) / (h : ℝ) *
        (1 + ((p : ℝ) / R + (q : ℝ) / (1 - R)) * (R + (j : ℝ) / (N : ℝ))) ≤
      1 + ((p : ℝ) + 1) * ((j : ℝ) + 1) := by
  intro R
  have hh_real : (1 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := zero_lt_one.trans hh_real
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hR_pos : 0 < R := one_div_pos.mpr hh_pos
  have hR_lt_one : R < 1 :=
    (div_lt_iff₀ hh_pos).2 (by simpa only [one_mul] using hh_real)
  have hgap : 0 < 1 - R := sub_pos.mpr hR_lt_one
  have hR_mul : (h : ℝ) * R = 1 := mul_div_cancel₀ _ hh_pos.ne'
  have hN_div : (N : ℝ) / (h : ℝ) ≤ 1 :=
    (div_le_one hh_pos).2 (by exact_mod_cast hNh)
  have hq_div : (q : ℝ) / (1 - R) ≤ (h : ℝ) := by
    apply (div_le_iff₀ hgap).2
    rw [mul_sub, mul_one, hR_mul]
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show q + 1 ≤ h by omega))
  have hp_div : (p : ℝ) / R = (p : ℝ) * (h : ℝ) := by
    simp only [R, div_div_eq_mul_div, div_one]
  have hrate : ((p : ℝ) / R + (q : ℝ) / (1 - R)) / (h : ℝ) ≤ (p : ℝ) + 1 := by
    apply (div_le_iff₀ hh_pos).2
    rw [hp_div, add_mul, one_mul]
    exact add_le_add le_rfl hq_div
  have hshift : (N : ℝ) * (R + (j : ℝ) / (N : ℝ)) ≤ (j : ℝ) + 1 := by
    rw [mul_add, mul_div_cancel₀ _ hN_pos.ne', add_comm (j : ℝ)]
    simpa only [R, mul_one_div] using add_le_add hN_div (le_refl (j : ℝ))
  calc
    _ = (N : ℝ) / (h : ℝ) +
        (((p : ℝ) / R + (q : ℝ) / (1 - R)) / (h : ℝ)) *
          ((N : ℝ) * (R + (j : ℝ) / (N : ℝ))) := by ring
    _ ≤ _ := add_le_add hN_div (mul_le_mul hrate hshift (by positivity) (by positivity))

/-- Bound the derivative of one active positive-remainder summand on the closed disk. -/
private theorem positive_remainder_derivative_le {h i r k : ℕ} {z : ℂ}
    (hi : 1 ≤ i) (hr : 1 ≤ r) (hk : 1 ≤ k) (hj : r + k * i ≤ h - i)
    (hz : ‖z‖ ≤ 1 / (h : ℝ)) :
    let N := h - i
    let p := k * i
    let q := p + i
    let j := r + p
    let c := (N.choose j : ℝ) / (h.choose r : ℝ)
    ‖deriv (fun w : ℂ => (c : ℂ) * (w ^ p * (w - Complex.ofReal ((j : ℝ) / (N : ℝ))) /
        (1 - w) ^ q)) z‖ ≤ positiveRemainderMajorant p := by
  intro N p q j c
  let R : ℝ := 1 / (h : ℝ)
  let a : ℝ := (j : ℝ) / (N : ℝ)
  have hN : 0 < N := by
    dsimp only [N]
    omega
  have hNh : N ≤ h := Nat.sub_le _ _
  have hh : 1 < h := by omega
  have hq : q ≤ h - 1 := by
    dsimp only [q, p]
    omega
  have hp : 1 ≤ p := Nat.mul_pos hk hi
  have hh_real : (1 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := zero_lt_one.trans hh_real
  have hR_pos : 0 < R := one_div_pos.mpr hh_pos
  have hR_lt_one : R < 1 :=
    (div_lt_iff₀ hh_pos).2 (by simpa only [one_mul] using hh_real)
  have hgap : 0 < 1 - R := sub_pos.mpr hR_lt_one
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hchoose : c * R ^ p / (1 - R) ^ q ≤
      (N : ℝ) / (h : ℝ) * ((r.factorial : ℝ) / (j.factorial : ℝ)) :=
    positive_remainder_rescaled_choose_ratio_le hi hr hk hj
  have hbracket := derivative_bracket_le (p := p) (j := j) hh hN hNh hq
  calc
    _ = c * ‖deriv (fun w : ℂ => w ^ p * (w - (a : ℂ)) / (1 - w) ^ q) z‖ := by
      change ‖deriv (fun w : ℂ => (c : ℂ) * (w ^ p * (w - (a : ℂ)) / (1 - w) ^ q)) z‖ = _
      rw [deriv_const_mul_field, norm_mul, Complex.norm_of_nonneg hc]
    _ ≤ c * ((p : ℝ) * R ^ (p - 1) * (R + a) / (1 - R) ^ q +
        R ^ p / (1 - R) ^ q +
        (q : ℝ) * R ^ p * (R + a) / (1 - R) ^ (q + 1)) :=
      mul_le_mul_of_nonneg_left
        (norm_deriv_pow_mul_sub_div_one_sub_pow_le p q ha hz hR_lt_one) hc
    _ = c * R ^ p / (1 - R) ^ q * (1 + ((p : ℝ) / R + (q : ℝ) / (1 - R)) * (R + a)) :=
      factor_derivative_bound hp hR_pos hR_lt_one
    _ ≤ ((N : ℝ) / (h : ℝ) * ((r.factorial : ℝ) / (j.factorial : ℝ))) *
        (1 + ((p : ℝ) / R + (q : ℝ) / (1 - R)) * (R + a)) :=
      mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ = ((r.factorial : ℝ) / (j.factorial : ℝ)) *
        ((N : ℝ) / (h : ℝ) * (1 + ((p : ℝ) / R + (q : ℝ) / (1 - R)) * (R + a))) := by
      rw [mul_comm ((N : ℝ) / (h : ℝ)), mul_assoc]
    _ ≤ ((r.factorial : ℝ) / (j.factorial : ℝ)) * (1 + ((p : ℝ) + 1) * ((j : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hbracket (by positivity)
    _ ≤ _ := by
      simpa only [j, Nat.cast_add] using positive_remainder_factorial_majorant hr hp

/-! ## Disk exclusion from the derivative bound -/

/-- A conjugation-compatible perturbation of the identity with derivative error bounded by
`c < 1` has no zero inside the disk if its real part at the right endpoint is nonpositive. -/
private theorem ne_zero_of_norm_lt_of_deriv_sub_id_le {f : ℂ → ℂ} {R c : ℝ}
    (hR : 0 < R) (hc : c < 1)
    (hconj : ∀ z ∈ Metric.closedBall (0 : ℂ) R, f (conj z) = conj (f z))
    (hdiff : ∀ z ∈ Metric.closedBall (0 : ℂ) R, DifferentiableAt ℂ f z)
    (hderiv : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖deriv (fun w => f w - w) z‖ ≤ c)
    (hendpoint : (f (R : ℂ)).re ≤ 0) {z : ℂ} (hz : ‖z‖ < R) : f z ≠ 0 := by
  have hperturbation (x y : ℂ)
      (hx : x ∈ Metric.closedBall (0 : ℂ) R) (hy : y ∈ Metric.closedBall (0 : ℂ) R) :
      ‖(f y - y) - (f x - x)‖ ≤ c * ‖y - x‖ :=
    (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hdiff w hw).sub differentiableAt_id) hderiv hx hy
  have hinj : Set.InjOn f (Metric.closedBall (0 : ℂ) R) := by
    intro x hx y hy hxy
    by_contra hne
    have hdist : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun hyx => hne hyx.symm)
    have hbound := hperturbation x y hx hy
    rw [hxy, sub_sub_sub_cancel_left, norm_sub_rev x y] at hbound
    exact (mul_lt_of_lt_one_left hdist hc).not_ge hbound
  have hz_mem : z ∈ Metric.closedBall (0 : ℂ) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz.le
  have hconj_mem : conj z ∈ Metric.closedBall (0 : ℂ) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj] using hz_mem
  intro hzero
  have hz_real : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp <|
    hinj hconj_mem hz_mem (by simp only [hconj z hz_mem, hzero, map_zero])
  have hR_mem : (R : ℂ) ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_of_nonneg hR.le]
  have hgap : 0 < R - z.re := sub_pos.mpr ((Complex.re_le_norm z).trans_lt hz)
  have hdist : ‖(R : ℂ) - z‖ = R - z.re := by
    calc
      ‖(R : ℂ) - z‖ = ‖(R : ℂ) - (z.re : ℂ)‖ := by rw [hz_real]
      _ = R - z.re := by rw [← Complex.ofReal_sub, Complex.norm_of_nonneg hgap.le]
  have hbound := hperturbation z (R : ℂ) hz_mem hR_mem
  rw [hdist] at hbound
  have hproj := (abs_le.mp (Complex.abs_re_le_norm ((f (R : ℂ) - (R : ℂ)) - (f z - z)))).1
  have hzero_re : (f z).re = 0 := by rw [hzero, Complex.zero_re]
  rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, hzero_re] at hproj
  have hpositive : 0 < (f (R : ℂ)).re := by
    linarith only [hproj, hbound, mul_lt_of_lt_one_left hgap hc]
  exact hpositive.not_ge hendpoint

/-! ## Positive-remainder disk exclusion -/

private theorem active_indices_erase_zero_conditions {k h r i : ℕ}
    (hi : i ∈ (activeIndices k h r).erase 0) : 1 ≤ i ∧ r + k * i ≤ h - i := by
  obtain ⟨hi₀, hi'⟩ := Finset.mem_erase.mp hi
  change i ∈ (Finset.range h).filter (fun j => r + k * j ≤ h - j) at hi'
  exact ⟨Nat.pos_of_ne_zero hi₀, (Finset.mem_filter.mp hi').2⟩

private theorem radius_lt_one {h : ℕ} (hh : 1 < h) : 1 / (h : ℝ) < 1 :=
  (div_lt_one (show (0 : ℝ) < h by exact_mod_cast (zero_lt_one.trans hh))).2
    (by exact_mod_cast hh)

private theorem ne_one_of_norm_le_radius {h : ℕ} {z : ℂ} (hh : 1 < h)
    (hz : ‖z‖ ≤ 1 / (h : ℝ)) : z ≠ 1 := by
  rintro rfl
  exact (radius_lt_one hh).not_ge (by simpa only [norm_one] using hz)

private theorem reciprocalTerm_eq_realCast (k h r i : ℕ) :
    reciprocalTerm k h r i = fun w : ℂ =>
      Complex.ofReal (((h - i).choose (r + k * i) : ℝ) / (h.choose r : ℝ)) *
        (w ^ (k * i) * (w - Complex.ofReal ((↑(r + k * i) : ℝ) / (↑(h - i) : ℝ))) /
          (1 - w) ^ (k * i + i)) := by
  funext w
  simp only [reciprocalTerm, Complex.ofReal_div, Complex.ofReal_natCast]

private theorem differentiableAt_reciprocalTerm {k h r i : ℕ} {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ (reciprocalTerm k h r i) z := by
  rw [reciprocalTerm_eq_realCast k h r i]
  exact
    ((hasDerivAt_pow_mul_sub_div_one_sub_pow (k * i) (k * i + i)
      ((↑(r + k * i) : ℝ) / (↑(h - i) : ℝ)) hz).const_mul
      (Complex.ofReal ((↑((h - i).choose (r + k * i)) : ℝ) /
        (h.choose r : ℝ)))).differentiableAt

private theorem differentiableAt_reciprocalSum {k h r : ℕ} {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ (reciprocalSum k h r) z := by
  unfold reciprocalSum
  exact DifferentiableAt.fun_sum fun _ _ => differentiableAt_reciprocalTerm hz

/-- The derivative of the perturbation of the identity on the closed reciprocal disk. -/
private theorem norm_deriv_reciprocalSum_sub_id_le {k h r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hrh : r < h) {z : ℂ} (hz : ‖z‖ ≤ 1 / (h : ℝ)) :
    ‖deriv (fun w => reciprocalSum k h r w - w) z‖ ≤ 105 / 118 := by
  have hz₁ : z ≠ 1 := ne_one_of_norm_le_radius (by omega) hz
  have heq : (fun w => reciprocalSum k h r w - w) =
      fun w => -((r : ℂ) / (h : ℂ)) +
        ∑ i ∈ (activeIndices k h r).erase 0, reciprocalTerm k h r i w := by
    funext w
    rw [reciprocalSum_eq_affine_add_tail (Nat.zero_lt_of_lt hrh) hrh.le]
    abel
  rw [heq, deriv_const_add, deriv_fun_sum (fun _ _ => differentiableAt_reciprocalTerm hz₁)]
  calc
    _ ≤ ∑ i ∈ (activeIndices k h r).erase 0, ‖deriv (reciprocalTerm k h r i) z‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ (activeIndices k h r).erase 0, positiveRemainderMajorant (k * i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hi₁, hij⟩ := active_indices_erase_zero_conditions hi
      rw [reciprocalTerm_eq_realCast k h r i]
      exact positive_remainder_derivative_le (k := k) (h := h) (r := r) (i := i)
        hi₁ hr (by omega) hij hz
    _ ≤ _ := positive_remainder_sum_le hk _ fun _ hi => (active_indices_erase_zero_conditions hi).1

private theorem reciprocalSum_conj (k h r : ℕ) (z : ℂ) :
    reciprocalSum k h r (conj z) = conj (reciprocalSum k h r z) := by
  simp only [reciprocalSum, reciprocalTerm, map_sum, map_mul, map_div₀, map_pow, map_sub,
    map_one, map_natCast]

private theorem reciprocalSum_endpoint_re_nonpos {k h r : ℕ} (hr : 1 ≤ r) (hrh : r < h) :
    (reciprocalSum k h r (Complex.ofReal (1 / (h : ℝ)))).re ≤ 0 := by
  let R : ℝ := 1 / (h : ℝ)
  have hh : 1 < h := lt_of_le_of_lt hr hrh
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (zero_lt_one.trans hh)
  have hR : 0 < R := one_div_pos.mpr hh_pos
  have hgap : 0 < 1 - R := sub_pos.mpr (radius_lt_one hh)
  have hshift_re : ((r : ℂ) / (h : ℂ)).re = (r : ℝ) / (h : ℝ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using
      (Complex.ofReal_re ((r : ℝ) / (h : ℝ)))
  change (reciprocalSum k h r (R : ℂ)).re ≤ 0
  rw [reciprocalSum_eq_affine_add_tail (Nat.zero_lt_of_lt hrh) hrh.le,
    Complex.add_re, Complex.sub_re, Complex.ofReal_re, hshift_re, Complex.re_sum]
  apply add_nonpos
  · exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hr) hh_pos.le)
  · apply Finset.sum_nonpos
    intro i hi
    let N := h - i
    let j := r + k * i
    let c : ℝ := (N.choose j : ℝ) / (h.choose r : ℝ)
    have hjN : j ≤ N := (active_indices_erase_zero_conditions hi).2
    have hj : 1 ≤ j := hr.trans (Nat.le_add_right r (k * i))
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans_le (hj.trans hjN))
    have hshift : R ≤ (j : ℝ) / (N : ℝ) := calc
      _ ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.sub_le h i)
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hj) hN_pos.le
    have hreal : reciprocalTerm k h r i (R : ℂ) =
        Complex.ofReal (c * (R ^ (k * i) * (R - (j : ℝ) / (N : ℝ)) /
          (1 - R) ^ (k * i + i))) := by
      simp only [reciprocalTerm, c, N, j, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hreal, Complex.ofReal_re]
    exact mul_nonpos_of_nonneg_of_nonpos (by dsimp [c]; positivity)
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hR.le _) (sub_nonpos.mpr hshift))
        (pow_nonneg hgap.le _))

/-- For positive remainder, the reciprocal sum has no zero in the open disk of radius `1 / h`. -/
theorem normalized_ne_zero_of_norm_lt {k h r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (hrh : r < h)
    {z : ℂ} (hz : ‖z‖ < 1 / (h : ℝ)) : reciprocalSum k h r z ≠ 0 := by
  have hh : 1 < h := lt_of_le_of_lt hr hrh
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (zero_lt_one.trans hh)
  have norm_le (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) (1 / (h : ℝ))) :
      ‖w‖ ≤ 1 / (h : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  exact ne_zero_of_norm_lt_of_deriv_sub_id_le
    (one_div_pos.mpr hh_pos) (show (105 : ℝ) / 118 < 1 by norm_num)
    (fun w _ => reciprocalSum_conj k h r w)
    (fun w hw => differentiableAt_reciprocalSum (ne_one_of_norm_le_radius hh (norm_le w hw)))
    (fun w hw => norm_deriv_reciprocalSum_sub_id_le hk hr hrh (norm_le w hw))
    (reciprocalSum_endpoint_re_nonpos hr hrh) hz

/-! ## Zero-remainder summand estimates -/

private theorem one_sub_reciprocal_pos {H : ℕ} (hH : 1 < H) :
    0 < 1 - 1 / (H : ℝ) := by
  have hH_real : (1 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  apply sub_pos.mpr
  apply (div_lt_iff₀ (zero_lt_one.trans hH_real)).2
  simpa only [one_mul] using hH_real

private theorem one_sub_radius_le_norm {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    1 - R ≤ ‖(1 : ℂ) - z‖ := by
  calc
    1 - R ≤ ‖(1 : ℂ)‖ - ‖z‖ := by
      rw [norm_one]
      exact sub_le_sub_left hz 1
    _ ≤ _ := norm_sub_norm_le _ _

private theorem descFactorial_split_two {N p : ℕ} (hN : 2 ≤ N) (hp : 2 ≤ p) :
    N.descFactorial p = N * ((N - 1) * (N - 2).descFactorial (p - 2)) := by
  have hfirst (n m : ℕ) (hn : 1 ≤ n) :
      n.descFactorial (m + 1) = n * (n - 1).descFactorial m := by
    simpa only [Nat.sub_add_cancel hn] using Nat.succ_descFactorial_succ (n - 1) m
  calc
    _ = N * (N - 1).descFactorial (p - 1) := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using
        hfirst N (p - 1) (by omega)
    _ = _ := by
      have htail := hfirst (N - 1) (p - 2) (by omega)
      rw [show p - 2 + 1 = p - 1 by omega, show N - 1 - 1 = N - 2 by omega] at htail
      rw [htail]

/-- After removing the leading factor `N`, the first normalized factor is at most `1 - R`
and each of the remaining `p - 2` factors is at most `(1 - R)^2`. -/
private theorem zero_remainder_choose_le {H N p q : ℕ}
    (hp : 3 ≤ p) (hpN : p ≤ N) (hNH : N ≤ H) (hq : q - 1 ≤ 2 * p - 3) :
    let R : ℝ := 1 / (H : ℝ)
    (N.choose p : ℝ) * R ^ (p - 1) / (1 - R) ^ (q - 1) / (N : ℝ) ≤
      1 / (p.factorial : ℝ) := by
  intro R
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNH_real : (N : ℝ) ≤ (H : ℝ) := by exact_mod_cast hNH
  have hN_two : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hR : 0 < R := one_div_pos.mpr hH_pos
  have hHR : (H : ℝ) * R = 1 := mul_div_cancel₀ 1 hH_pos.ne'
  have ha : 0 < 1 - R := one_sub_reciprocal_pos (show 1 < H by omega)
  have hfirst : ((N : ℝ) - 1) * R ≤ 1 - R := by
    calc
      _ ≤ ((H : ℝ) - 1) * R := mul_le_mul_of_nonneg_right (sub_le_sub_right hNH_real 1) hR.le
      _ = _ := by rw [sub_mul, one_mul, hHR]
  have htail : ((N : ℝ) - 2) * R ≤ (1 - R) ^ 2 := by
    calc
      _ ≤ ((H : ℝ) - 2) * R := mul_le_mul_of_nonneg_right (sub_le_sub_right hNH_real 2) hR.le
      _ = 1 - 2 * R := by rw [sub_mul, hHR]
      _ ≤ (1 - 2 * R) + R ^ 2 := le_add_of_nonneg_right (sq_nonneg R)
      _ = _ := by ring
  have htail_nonneg : 0 ≤ ((N : ℝ) - 2) * R := mul_nonneg (sub_nonneg.mpr hN_two) hR.le
  have hprod : (((N : ℝ) - 1) * R) * (((N : ℝ) - 2) * R) ^ (p - 2) ≤
      (1 - R) ^ (q - 1) := by
    calc
      _ ≤ (1 - R) * ((1 - R) ^ 2) ^ (p - 2) :=
        mul_le_mul hfirst (pow_le_pow_left₀ htail_nonneg htail _) (pow_nonneg htail_nonneg _) ha.le
      _ = (1 - R) ^ (2 * p - 3) := by
        rw [← pow_mul, ← pow_succ', show 2 * (p - 2) + 1 = 2 * p - 3 by omega]
      _ ≤ _ := pow_le_pow_of_le_one ha.le (sub_le_self 1 hR.le) hq
  have hdesc_nat : p.factorial * N.choose p ≤ N * ((N - 1) * (N - 2) ^ (p - 2)) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose N p,
      descFactorial_split_two (N := N) (p := p) (by omega) (by omega)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow (N - 2) (p - 2)))
  have hdesc : (p.factorial : ℝ) * (N.choose p : ℝ) ≤
      (N : ℝ) * (((N : ℝ) - 1) * ((N : ℝ) - 2) ^ (p - 2)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (show 1 ≤ N by omega),
      Nat.cast_sub (show 2 ≤ N by omega), Nat.cast_one, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).2 hdesc_nat
  have hscaled : ((N.choose p : ℝ) * R ^ (p - 1)) * (p.factorial : ℝ) ≤
      (N : ℝ) * (1 - R) ^ (q - 1) := by
    calc
      _ = ((p.factorial : ℝ) * (N.choose p : ℝ)) * R ^ (p - 1) := by ac_rfl
      _ ≤ (N : ℝ) * (((N : ℝ) - 1) * ((N : ℝ) - 2) ^ (p - 2)) * R ^ (p - 1) :=
        mul_le_mul_of_nonneg_right hdesc (pow_nonneg hR.le _)
      _ = (N : ℝ) * ((((N : ℝ) - 1) * R) * (((N : ℝ) - 2) * R) ^ (p - 2)) := by
        rw [show p - 1 = p - 2 + 1 by omega, pow_succ R, mul_pow]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod hN_pos.le
  have hfac : (0 : ℝ) < (p.factorial : ℝ) := by positivity
  apply (div_le_iff₀ hN_pos).2
  apply (div_le_iff₀ (pow_pos ha (q - 1))).2
  calc
    _ ≤ (N : ℝ) * (1 - R) ^ (q - 1) / (p.factorial : ℝ) := (le_div_iff₀ hfac).2 hscaled
    _ = _ := by ring

/-- Isolate the constant `-p`, then bound the remaining fraction in norm by one. -/
private theorem norm_normalized_numerator_le {H N p : ℕ} {z : ℂ}
    (hH : 1 < H) (hp : 1 ≤ p) (hpN : p ≤ N) (hNH : N ≤ H)
    (hz : ‖z‖ ≤ 1 / (H : ℝ)) :
    ‖((N : ℂ) * z - (p : ℂ)) / (1 - z)‖ ≤ (p : ℝ) + 1 := by
  let R : ℝ := 1 / (H : ℝ)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hR : 0 < R := one_div_pos.mpr hH_pos
  have hHR : (H : ℝ) * R = 1 := mul_div_cancel₀ 1 hH_pos.ne'
  have ha : 0 < 1 - R := one_sub_reciprocal_pos hH
  have hden : 1 - R ≤ ‖(1 : ℂ) - z‖ := one_sub_radius_le_norm hz
  have hden_pos : 0 < ‖(1 : ℂ) - z‖ := ha.trans_le hden
  have hbase : (1 : ℂ) - z ≠ 0 := norm_pos_iff.mp hden_pos
  have hNH_real : (N : ℝ) ≤ (H : ℝ) := by exact_mod_cast hNH
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hdiff_nonneg : 0 ≤ (N : ℝ) - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hpN)
  have hdiff : (N : ℂ) - (p : ℂ) = ((N - p : ℕ) : ℂ) := (Nat.cast_sub hpN).symm
  have hnum : ((N : ℝ) - (p : ℝ)) * R ≤ 1 - R := by
    calc
      _ ≤ ((H : ℝ) - 1) * R := mul_le_mul_of_nonneg_right (sub_le_sub hNH_real hp_real) hR.le
      _ = _ := by rw [sub_mul, one_mul, hHR]
  have hfrac : ‖((N : ℂ) - (p : ℂ)) * z / (1 - z)‖ ≤ 1 := by
    rw [norm_div, norm_mul, hdiff, Complex.norm_natCast, Nat.cast_sub hpN]
    apply (div_le_iff₀ hden_pos).2
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left hz hdiff_nonneg).trans (hnum.trans hden)
  have hsplit : ((N : ℂ) * z - (p : ℂ)) / (1 - z) =
      -(p : ℂ) + ((N : ℂ) - (p : ℂ)) * z / (1 - z) := by
    calc
      _ = (-(p : ℂ) * (1 - z) + ((N : ℂ) - (p : ℂ)) * z) / (1 - z) := by
        congr 1
        ring
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hbase]
  rw [hsplit]
  exact norm_add_le_of_le (by rw [norm_neg, Complex.norm_natCast]) hfrac

/-- Bound one active zero-remainder correction term after removing the factor `z`. -/
private theorem zero_remainder_term_le {h i k : ℕ} {z : ℂ}
    (hi : 1 ≤ i) (hk : 3 ≤ k) (hj : k * i ≤ h - i)
    (hz : ‖z‖ ≤ 1 / ((h - 1 : ℕ) : ℝ)) :
    let N := h - i
    let p := k * i
    let q := p + i
    ‖(N.choose p : ℂ) * (z ^ (p - 1) * (z - (p : ℂ) / (N : ℂ)) / (1 - z) ^ q)‖ ≤
      zeroRemainderMajorant p := by
  intro N p q
  let H := h - 1
  let R : ℝ := 1 / (H : ℝ)
  have hp_mul : 3 * i ≤ p := Nat.mul_le_mul_right i hk
  have hp : 3 ≤ p := by omega
  have hpN : p ≤ N := hj
  have hNH : N ≤ H := by
    dsimp only [N, H]
    omega
  have hH : 1 < H := by omega
  have hq : 1 ≤ q := by
    dsimp only [q]
    omega
  have hexponents : q - 1 ≤ 2 * p - 3 := by
    dsimp only [q]
    omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hN_nat_pos : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_nat_pos
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_nat_pos.ne'
  have hR : 0 < R := one_div_pos.mpr hH_pos
  have ha : 0 < 1 - R := one_sub_reciprocal_pos hH
  have hden : 1 - R ≤ ‖(1 : ℂ) - z‖ := one_sub_radius_le_norm hz
  have hshift : z - (p : ℂ) / (N : ℂ) = ((N : ℂ) * z - (p : ℂ)) / (N : ℂ) := by
    apply (eq_div_iff hN_ne).2
    rw [sub_mul, div_mul_cancel₀ _ hN_ne, mul_comm z]
  have hden_pow : (1 - z) ^ q = (1 - z) ^ (q - 1) * (1 - z) := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  have hfactor : (N.choose p : ℂ) * (z ^ (p - 1) * (z - (p : ℂ) / (N : ℂ)) / (1 - z) ^ q) =
      ((N.choose p : ℂ) * z ^ (p - 1) / (1 - z) ^ (q - 1) / (N : ℂ)) *
        (((N : ℂ) * z - (p : ℂ)) / (1 - z)) := by
    rw [hshift, hden_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  have hcoeff : ‖(N.choose p : ℂ) * z ^ (p - 1) / (1 - z) ^ (q - 1) / (N : ℂ)‖ ≤
      1 / (p.factorial : ℝ) := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    have hchoose_nonneg : 0 ≤ (N.choose p : ℝ) := Nat.cast_nonneg _
    calc
      _ ≤ (N.choose p : ℝ) * R ^ (p - 1) / (1 - R) ^ (q - 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right
          (div_le_div₀ (mul_nonneg hchoose_nonneg (pow_nonneg hR.le _))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) hchoose_nonneg)
            (pow_pos ha _) (pow_le_pow_left₀ ha.le hden _)) hN_pos.le
      _ ≤ _ := zero_remainder_choose_le hp hpN hNH hexponents
  rw [hfactor, norm_mul]
  calc
    _ ≤ (1 / (p.factorial : ℝ)) * ((p : ℝ) + 1) :=
      mul_le_mul hcoeff (norm_normalized_numerator_le hH (show 1 ≤ p by omega) hpN hNH hz)
        (norm_nonneg _) (by positivity)
    _ = zeroRemainderMajorant p := by
      unfold zeroRemainderMajorant
      ring

/-! ## Zero-remainder disk exclusion -/

/-- The zero-remainder correction is bounded on the closed reciprocal disk. -/
private theorem norm_zero_remainder_sum_le {k h : ℕ} {z : ℂ} (hk : 3 ≤ k) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i ∧ k * i ≤ h - i)
    (hz : ‖z‖ ≤ 1 / ((h - 1 : ℕ) : ℝ)) :
    ‖∑ i ∈ s, zeroRemainderTerm k h i z‖ ≤ 40 / 59 := by
  calc
    _ ≤ ∑ i ∈ s, ‖zeroRemainderTerm k h i z‖ := norm_sum_le s _
    _ ≤ ∑ i ∈ s, zeroRemainderMajorant (k * i) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [zeroRemainderTerm] using zero_remainder_term_le (hs i hi).1 hk (hs i hi).2 hz
    _ ≤ _ := zero_remainder_sum_le hk s (fun i hi => (hs i hi).1)

/-- The factor left after removing `z` has no zero on the closed reciprocal disk. -/
theorem one_add_zero_remainder_sum_ne_zero {k h : ℕ} {z : ℂ} (hk : 3 ≤ k) (s : Finset ℕ)
    (hs : ∀ i ∈ s, 1 ≤ i ∧ k * i ≤ h - i)
    (hz : ‖z‖ ≤ 1 / ((h - 1 : ℕ) : ℝ)) :
    (1 : ℂ) + (∑ i ∈ s, zeroRemainderTerm k h i z) ≠ 0 := by
  let remainder : ℂ := ∑ i ∈ s, zeroRemainderTerm k h i z
  have hbound : ‖remainder‖ ≤ (40 : ℝ) / 59 := norm_zero_remainder_sum_le hk s hs hz
  intro hzero
  change 1 + remainder = 0 at hzero
  have hneg : remainder = -(1 : ℂ) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hzero)
  rw [hneg, norm_neg, norm_one] at hbound
  exact (by norm_num : (40 : ℝ) / 59 < 1).not_ge hbound

end D5.S3.Zeros.NegativeIndexFibonacciReciprocalDisks
