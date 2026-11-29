/- GID: D5/S3/Zeros/Symmetry/RolleCriticalDefect
   generality: G
   mirror-B: D5/B/S3/Zeros/Symmetry/RolleCriticalDefect
   mirror-E: none(waiver:polynomial-critical-root-count)
   anchors: []
   utility: none
   digest: An exact nonnegative critical defect refines Rolle's root count at every multiplicity. -/

import D5.S3.Geometry.AlgebraicBoundary.TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Sequence
import D5.S3.Geometry.AlgebraicBoundary.TauCeti.FieldTheory.IsRealClosed.Real
import Mathlib.Tactic

/-! Multiplicity-resolved critical defects for real polynomials. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Zeros.Symmetry.RolleCriticalDefect

open Polynomial SignType
open scoped BigOperators

/-- The even nonnegative root-count defect at a real critical point. Common
roots contribute zero; elsewhere multiplicity and the first nonzero derivative
determine the defect. The value is also zero at noncritical points. -/
def criticalDefect (p : ℝ[X]) (r : ℝ) : ℕ := by
  classical
  let k := p.derivative.rootMultiplicity r
  let h := (derivative^[k] p.derivative).eval r
  exact if p.eval r = 0 then 0 else
    2 * (k / 2) + if Odd k ∧ 0 < p.eval r * h then 2 else 0

private theorem defect_nonroot (p : ℝ[X]) (hp : p.derivative ≠ 0) (r : ℝ)
    (hr : p.eval r ≠ 0) :
    (criticalDefect p r : ℤ) = (p.derivative.rootMultiplicity r : ℤ) +
      cauchyJump p.derivative p r := by
  classical
  let k := p.derivative.rootMultiplicity r
  let h := (derivative^[k] p.derivative).eval r
  let a := p.eval r * h
  have hh : h ≠ 0 := by
    intro hz
    apply hp
    apply (signRight_eq_zero_iff p.derivative r).mp
    change sign h = 0
    rw [hz, sign_zero]
  have ha : a ≠ 0 := mul_ne_zero hr hh
  have hs : (p.derivative * p).signRight r = sign a := by
    rw [signRight_mul, signRight_eq_sign_eval p hr, signRight_def]
    dsimp only [a, h, k]
    rw [sign_mul, mul_comm]
  have hj : cauchyJump p.derivative p r =
      if Odd k then (sign a : ℤ) else 0 := by
    rw [cauchyJump_def, rootMultiplicity_eq_zero hr, Nat.sub_zero, hs]
    by_cases hk : Odd k
    · have hk0 : 0 < k := by obtain ⟨n, hn⟩ := hk; omega
      simp only [hk, hk0, and_self, ite_true]
    · simp only [hk, and_false, ite_false]
  rw [hj]
  change ((if p.eval r = 0 then 0 else
      2 * (k / 2) + if Odd k ∧ 0 < a then 2 else 0 : ℕ) : ℤ) =
    (k : ℤ) + if Odd k then (sign a : ℤ) else 0
  rw [if_neg hr]
  rcases Nat.even_or_odd k with he | ho
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
    have hmod : k % 2 = 0 := Nat.even_iff.mp he
    simp only [hno, false_and, ite_false, add_zero]
    omega
  · have hmod : k % 2 = 1 := Nat.odd_iff.mp ho
    simp only [ho, true_and, ite_true]
    split_ifs with hpos
    · rw [sign_pos hpos]
      norm_num
      omega
    · have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
      rw [sign_neg hneg]
      norm_num
      omega

private theorem defect_balance (p : ℝ[X]) (hp : p.derivative ≠ 0) (r : ℝ) :
    (p.rootMultiplicity r : ℤ) + criticalDefect p r =
      (p.derivative.rootMultiplicity r : ℤ) + (if p.eval r = 0 then 1 else 0) +
        cauchyJump p.derivative p r := by
  classical
  by_cases hr : p.eval r = 0
  · have hp0 : p ≠ 0 := by intro h; exact hp (by simp [h])
    have hm : 0 < p.rootMultiplicity r := (rootMultiplicity_pos hp0).mpr hr
    have hd := derivative_rootMultiplicity_of_root hr
    have hj : cauchyJump p.derivative p r = 0 :=
      cauchyJump_of_rootMultiplicity_le (by rw [hd]; omega)
    simp only [criticalDefect, hr, ite_true, Nat.cast_zero, add_zero, hj]
    omega
  · rw [rootMultiplicity_eq_zero hr, Nat.cast_zero, zero_add, if_neg hr,
      add_zero, defect_nonroot p hp r hr]

private theorem signed_critical_count (p : ℝ[X]) (hp : p.derivative ≠ 0) :
    (p.roots.toFinset.card : ℤ) + cauchyIndex p.derivative p Set.univ = 1 := by
  classical
  have hp0 : p ≠ 0 := by intro h; exact hp (by simp [h])
  have hn : 0 < p.natDegree := Nat.pos_of_ne_zero (derivative_ne_zero.mp hp)
  have hodd : Odd (p.natDegree + p.derivative.natDegree) := by
    rw [natDegree_derivative]
    exact ⟨p.natDegree - 1, by omega⟩
  have hs : (sign p.leadingCoeff : ℤ) * sign p.derivative.leadingCoeff = 1 := by
    rw [leadingCoeff_derivative, sign_mul, sign_pos (Nat.cast_pos.mpr hn), mul_one]
    have hz : sign p.leadingCoeff ≠ 0 := sign_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0)
    generalize sign p.leadingCoeff = s at *
    cases s <;> simp_all
  have hi := cauchyIndex_univ_eq_add_cauchyIndex_neg_mod hp0 hp
  rw [if_pos hodd, hs, cauchyIndex_neg_right, cauchyIndex_mod] at hi
  have hc := cauchyIndex_derivative p Set.univ
  simp only [Set.mem_univ, Finset.filter_true] at hc
  omega

private theorem sum_rootMultiplicity (p : ℝ[X]) (s : Finset ℝ)
    (hs : p.roots.toFinset ⊆ s) :
    ∑ r ∈ s, p.rootMultiplicity r = p.roots.card := by
  classical
  calc
    ∑ r ∈ s, p.rootMultiplicity r =
        ∑ r ∈ p.roots.toFinset, p.rootMultiplicity r := by
      symm
      apply Finset.sum_subset hs
      intro r _ hr
      rw [← count_roots]
      exact Multiset.count_eq_zero.mpr (by simpa only [Multiset.mem_toFinset] using hr)
    _ = p.roots.card := by
      simp_rw [← count_roots]
      exact Multiset.toFinset_sum_count_eq p.roots

/-- Exact Rolle accounting with algebraic multiplicities. No real-rootedness
or simple-critical-point hypothesis is required. Every summand is an explicit
even natural number, including at common roots and flat critical points. -/
theorem roots_card_add_critical_defect (p : ℝ[X]) (hp : p.derivative ≠ 0) :
    p.roots.card + ∑ r ∈ p.derivative.roots.toFinset, criticalDefect p r =
      p.derivative.roots.card + 1 := by
  classical
  have hp0 : p ≠ 0 := by intro h; exact hp (by simp [h])
  let s := p.roots.toFinset ∪ p.derivative.roots.toFinset
  have hps : p.roots.toFinset ⊆ s := Finset.subset_union_left
  have hds : p.derivative.roots.toFinset ⊆ s := Finset.subset_union_right
  have hm : (∑ r ∈ s, (p.rootMultiplicity r : ℤ)) = (p.roots.card : ℤ) := by
    exact_mod_cast sum_rootMultiplicity p s hps
  have hd : (∑ r ∈ s, (p.derivative.rootMultiplicity r : ℤ)) =
      (p.derivative.roots.card : ℤ) := by
    exact_mod_cast sum_rootMultiplicity p.derivative s hds
  have hdef : (∑ r ∈ s, (criticalDefect p r : ℤ)) =
      ∑ r ∈ p.derivative.roots.toFinset, (criticalDefect p r : ℤ) := by
    symm
    apply Finset.sum_subset hds
    intro r _ hr
    have hr' : p.derivative.eval r ≠ 0 := by
      simpa only [Multiset.mem_toFinset, mem_roots hp, IsRoot] using hr
    simp [criticalDefect, rootMultiplicity_eq_zero hr']
  have hj : (∑ r ∈ s, cauchyJump p.derivative p r) =
      cauchyIndex p.derivative p Set.univ := by
    simp only [cauchyIndex_eq_sum, Set.mem_univ, Finset.filter_true]
    symm
    apply Finset.sum_subset hds
    intro r _ hr
    exact cauchyJump_of_eval_ne_zero p (by
      simpa only [Multiset.mem_toFinset, mem_roots hp, IsRoot] using hr)
  have hfilter : s.filter (fun r => p.eval r = 0) = p.roots.toFinset := by
    ext r
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp0, IsRoot, s,
      Finset.mem_union, Multiset.mem_toFinset, mem_roots hp, IsRoot]
    tauto
  have hc : (∑ r ∈ s, (if p.eval r = 0 then (1 : ℤ) else 0)) =
      (p.roots.toFinset.card : ℤ) := by
    rw [← Finset.sum_filter, hfilter]
    simp
  have hs : (∑ r ∈ s, (p.rootMultiplicity r : ℤ) + criticalDefect p r) =
      ∑ r ∈ s, (p.derivative.rootMultiplicity r : ℤ) +
        (if p.eval r = 0 then 1 else 0) + cauchyJump p.derivative p r :=
    Finset.sum_congr rfl (fun r _ => defect_balance p hp r)
  simp only [Finset.sum_add_distrib] at hs
  rw [hm, hd, hdef, hc, hj] at hs
  have hi := signed_critical_count p hp
  have hz : (p.roots.card : ℤ) +
      ∑ r ∈ p.derivative.roots.toFinset, (criticalDefect p r : ℤ) =
        (p.derivative.roots.card : ℤ) + 1 := by omega
  exact_mod_cast hz

private theorem monomial_laguerre (n : ℕ) (a x : ℝ) :
    0 ≤ ((monomial n a : ℝ[X]).derivative.eval x) ^ 2 -
      (monomial n a).eval x * (monomial n a : ℝ[X]).derivative.derivative.eval x := by
  rcases n with _ | _ | n
  · simp [derivative_monomial]
  · simpa [derivative_monomial] using sq_nonneg a
  · have h₁ : n + 2 - 1 = n + 1 := by omega
    have h₂ : n + 1 - 1 = n := by omega
    simp only [derivative_monomial, h₁, h₂, eval_monomial, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one, pow_succ]
    convert mul_nonneg (by positivity : (0 : ℝ) ≤ n + 2)
      (sq_nonneg (a * x ^ n * x)) using 1 <;> ring

private theorem shifted_even_power_laguerre (k : ℕ) (b x : ℝ) (hb : 0 ≤ b) :
    let p : ℝ[X] := X ^ (2 * k + 2) - C b
    0 ≤ p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x := by
  dsimp only
  have h₁ : 2 * k + 2 - 1 = 2 * k + 1 := by omega
  have h₂ : 2 * k + 1 - 1 = 2 * k := by omega
  simp only [derivative_sub, derivative_C, sub_zero, derivative_X_pow,
    derivative_C_mul, h₁, h₂, eval_sub, eval_mul, eval_C, eval_pow, eval_X,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hpow : x ^ (2 * k) = (x ^ k) ^ 2 := by
    rw [show 2 * k = k * 2 by omega, pow_mul]
  simp only [pow_add, pow_one, hpow]
  convert mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * k + 2)
    (sq_nonneg (x ^ k)))
    (add_nonneg (sq_nonneg (x ^ k * x))
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * k + 1) hb)) using 1 <;> ring

private theorem derivative_monomial_form (n j : ℕ) (a : ℝ) :
    ∃ d c, derivative^[j] (monomial n a : ℝ[X]) = monomial d c := by
  induction j with
  | zero => exact ⟨n, a, rfl⟩
  | succ j ih =>
    obtain ⟨d, c, hc⟩ := ih
    refine ⟨d - 1, c * (d : ℝ), ?_⟩
    rw [Function.iterate_succ_apply', hc, derivative_monomial]

/-- First Laguerre inequalities, even for the whole derivative tower, do not
force real-rootedness. The degree and real-root deficit are unbounded. -/
theorem laguerre_tower_unbounded_root_defect (m : ℕ) (hm : 1 ≤ m) (b : ℝ)
    (hb : 0 < b) :
    let p : ℝ[X] := X ^ (2 * m) - C b
    p.natDegree = 2 * m ∧ p.roots.card = 2 ∧
      ∀ (j : ℕ) (x : ℝ),
        ((derivative^[j] p).derivative.eval x) ^ 2 -
          (derivative^[j] p).eval x * (derivative^[j] p).derivative.derivative.eval x ≥ 0 := by
  classical
  let p : ℝ[X] := X ^ (2 * m) - C b
  have hn : 0 < 2 * m := by omega
  have hk : 0 < 2 * m - 1 := by omega
  have hdp : p.derivative = C (2 * m : ℝ) * X ^ (2 * m - 1) := by
    simp [p, derivative_X_pow]
  have hc : (2 * m : ℝ) ≠ 0 := by positivity
  have hp : p.derivative ≠ 0 := by
    rw [hdp]
    exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
  have hroots : p.derivative.roots = (2 * m - 1) • ({0} : Multiset ℝ) := by
    rw [hdp, roots_C_mul_X_pow hc]
  have hmult : p.derivative.rootMultiplicity 0 = 2 * m - 1 := by
    rw [← count_roots, hroots]
    simp
  have hjet : 0 < (derivative^[2 * m - 1] p.derivative).eval 0 := by
    rw [hdp, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.sub_self, pow_zero, mul_one,
      Nat.descFactorial_self]
    positivity
  have hpzero : p.eval 0 = -b := by simp [p, hn.ne']
  have hz : p.eval 0 ≠ 0 := by rw [hpzero]; exact neg_ne_zero.mpr hb.ne'
  have hbad : ¬ 0 < p.eval 0 * (derivative^[p.derivative.rootMultiplicity 0]
      p.derivative).eval 0 := by
    rw [hpzero, hmult]
    exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hjet.le)
  have hdef : criticalDefect p 0 = 2 * m - 2 := by
    simp only [criticalDefect, if_neg hz, hbad, and_false, ite_false, add_zero]
    rw [hmult]
    omega
  have hs : p.derivative.roots.toFinset = {0} := by
    ext x
    simp [hroots, Multiset.mem_nsmul, hk.ne']
  have hcount := roots_card_add_critical_defect p hp
  rw [hs, Finset.sum_singleton, hdef, hroots] at hcount
  simp only [Multiset.card_nsmul, Multiset.card_singleton, mul_one] at hcount
  have hreal : p.roots.card = 2 := by omega
  refine ⟨natDegree_X_pow_sub_C, hreal, ?_⟩
  intro j x
  cases j with
  | zero =>
    have he : 2 * m = 2 * (m - 1) + 2 := by omega
    change 0 ≤ p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x
    simpa only [p, he] using shifted_even_power_laguerre (m - 1) b x hb.le
  | succ j =>
    have hd : p.derivative = monomial (2 * m - 1) (2 * m : ℝ) := by
      rw [hdp, C_mul_X_pow_eq_monomial]
    obtain ⟨d, a, ha⟩ := derivative_monomial_form (2 * m - 1) j (2 * m : ℝ)
    simpa only [Function.iterate_succ_apply, hd, ha] using monomial_laguerre d a x

end D5.S3.Zeros.Symmetry.RolleCriticalDefect
