/- GID: D5/S3/Zeros/Symmetry/RolleCriticalDefect
   generality: G
   mirror-B: D5/B/S3/Zeros/Symmetry/RolleCriticalDefect
   mirror-E: none(waiver:polynomial-critical-root-count)
   anchors: []
   utility: none
   digest: Two weak Laguerre tests along the finite derivative tower force real splitting. -/

module

public import D5.S3.Geometry.AlgebraicBoundary.TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Sequence
public import D5.S3.Geometry.AlgebraicBoundary.TauCeti.FieldTheory.IsRealClosed.Real
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

public section

/-! Multiplicity-resolved critical defects for real polynomials. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Zeros.Symmetry.RolleCriticalDefect

open Polynomial SignType Filter Set
open scoped Topology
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
    change (if 0 < k ∧ Odd k then (sign a : ℤ) else 0) =
      if Odd k then (sign a : ℤ) else 0
    by_cases hk : Odd k
    · have hk0 : 0 < k := by obtain ⟨n, hn⟩ := hk; omega
      simp only [hk, hk0, and_self, ite_true]
    · simp only [hk, and_false, ite_false]
  rw [hj]
  change ((if p.eval r = 0 then 0 else
      2 * (k / 2) + if Odd k ∧ 0 < a then 2 else 0 : ℕ) : ℤ) =
    (k : ℤ) + if Odd k then (sign a : ℤ) else 0
  rw [ite_eq_right hr]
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
  · rw [rootMultiplicity_eq_zero hr, Nat.cast_zero, zero_add, ite_eq_right hr,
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
  rw [ite_eq_left hodd, hs, cauchyIndex_neg_right, cauchyIndex_mod] at hi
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
  have hs : (∑ r ∈ s, ((p.rootMultiplicity r : ℤ) + criticalDefect p r)) =
      ∑ r ∈ s, ((p.derivative.rootMultiplicity r : ℤ) +
        (if p.eval r = 0 then 1 else 0) + cauchyJump p.derivative p r) :=
    Finset.sum_congr rfl (fun r _ => defect_balance p hp r)
  simp only [Finset.sum_add_distrib] at hs
  rw [hm, hd, hdef, hc, hj] at hs
  have hi := signed_critical_count p hp
  have hz : (p.roots.card : ℤ) +
      ∑ r ∈ p.derivative.roots.toFinset, (criticalDefect p r : ℤ) =
        (p.derivative.roots.card : ℤ) + 1 := by omega
  exact_mod_cast hz

/-- The numerator of the first generalized Laguerre expression. -/
def firstLaguerre (p : ℝ[X]) : ℝ[X] :=
  p.derivative ^ 2 - p * p.derivative.derivative

/-- Twelve times the second generalized Laguerre expression. -/
def secondLaguerreNumerator (p : ℝ[X]) : ℝ[X] :=
  C 3 * p.derivative.derivative ^ 2 -
    C 4 * p.derivative * p.derivative.derivative.derivative +
    p * p.derivative.derivative.derivative.derivative

private theorem derivative_factor (n : ℕ) (r : ℝ) (u : ℝ[X]) :
    ((X - C r) ^ (n + 1) * u).derivative =
      (X - C r) ^ n * (C ((n + 1 : ℕ) : ℝ) * u + (X - C r) * u.derivative) := by
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X,
    derivative_C, sub_zero, mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

private theorem residual_nonneg (v : ℝ[X]) (r : ℝ) (n : ℕ)
    (h : ∀ x : ℝ, 0 ≤ (((X - C r) ^ n * v).eval x)) : 0 ≤ v.eval r := by
  have ht : Tendsto (fun x : ℝ => v.eval x) (𝓝[>] r) (𝓝 (v.eval r)) :=
    v.continuousAt.tendsto.mono_left inf_le_left
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < (x - r) ^ n := pow_pos (sub_pos.mpr hx) n
  exact (mul_nonneg_iff_of_pos_left hp).mp (by simpa using h x)

private theorem double_critical_common (p u : ℝ[X]) (r : ℝ)
    (hd : p.derivative = (X - C r) ^ 2 * u)
    (hu : u.eval r ≠ 0)
    (hA : ∀ x : ℝ, 0 ≤ (firstLaguerre p).eval x) : p.eval r = 0 := by
  have hd2 : p.derivative.derivative =
      (X - C r) * (C 2 * u + (X - C r) * u.derivative) := by
    rw [hd]
    simpa using derivative_factor 1 r u
  have h1 : p.derivative.eval r = 0 := by simp [hd]
  have h2 : p.derivative.derivative.eval r = 0 := by simp [hd2]
  have h3 : p.derivative.derivative.derivative.eval r = 2 * u.eval r := by
    rw [hd2]
    simp [derivative_mul, derivative_add, derivative_sub]
  have hzero : (firstLaguerre p).eval r = 0 := by simp [firstLaguerre, h1, h2]
  have hmin : IsLocalMin (fun x : ℝ => (firstLaguerre p).eval x) r := by
    filter_upwards [] with x
    rw [hzero]
    exact hA x
  have he := hmin.hasDerivAt_eq_zero ((firstLaguerre p).hasDerivAt r)
  have hae : (firstLaguerre p).derivative.eval r =
      -p.eval r * (2 * u.eval r) := by
    simp [firstLaguerre, derivative_sub, derivative_pow, derivative_mul, h1, h2, h3]
  rw [hae] at he
  rcases mul_eq_zero.mp he with hp | hu'
  · exact neg_eq_zero.mp hp
  · exact False.elim (hu (by linarith))

private theorem higher_critical_common (p u : ℝ[X]) (r : ℝ) (n : ℕ)
    (hd : p.derivative = (X - C r) ^ (n + 3) * u)
    (hu : u.eval r ≠ 0)
    (hA : ∀ x : ℝ, 0 ≤ (firstLaguerre p).eval x)
    (hB : ∀ x : ℝ, 0 ≤ (secondLaguerreNumerator p).eval x) : p.eval r = 0 := by
  let Y : ℝ[X] := X - C r
  let u1 := C ((n + 3 : ℕ) : ℝ) * u + Y * u.derivative
  let u2 := C ((n + 2 : ℕ) : ℝ) * u1 + Y * u1.derivative
  let u3 := C ((n + 1 : ℕ) : ℝ) * u2 + Y * u2.derivative
  have h2 : p.derivative.derivative = Y ^ (n + 2) * u1 := by
    rw [hd, show n + 3 = (n + 2) + 1 by omega, derivative_factor] <;> rfl
  have h3 : p.derivative.derivative.derivative = Y ^ (n + 1) * u2 := by
    rw [h2, show n + 2 = (n + 1) + 1 by omega]
    exact derivative_factor (n + 1) r u1
  have h4 : p.derivative.derivative.derivative.derivative = Y ^ n * u3 := by
    rw [h3]
    exact derivative_factor n r u2
  let v := Y ^ (n + 4) * u ^ 2 - p * u1
  let w := Y ^ (n + 4) * (C 3 * u1 ^ 2 - C 4 * u * u2) + p * u3
  have hAf : firstLaguerre p = Y ^ (n + 2) * v := by
    unfold firstLaguerre
    rw [h2, hd]
    change (Y ^ (n + 3) * u) ^ 2 - p * (Y ^ (n + 2) * u1) = _
    dsimp only [v]
    simp only [pow_succ]
    ring
  have hBf : secondLaguerreNumerator p = Y ^ n * w := by
    unfold secondLaguerreNumerator
    rw [h4, h3, h2, hd]
    change C 3 * (Y ^ (n + 2) * u1) ^ 2 -
      C 4 * (Y ^ (n + 3) * u) * (Y ^ (n + 1) * u2) + p * (Y ^ n * u3) = _
    dsimp only [w]
    simp only [pow_succ]
    ring
  have hv : 0 ≤ v.eval r := by
    apply residual_nonneg v r (n + 2)
    intro x
    change 0 ≤ (Y ^ (n + 2) * v).eval x
    rw [← hAf]
    exact hA x
  have hw : 0 ≤ w.eval r := by
    apply residual_nonneg w r n
    intro x
    change 0 ≤ (Y ^ n * w).eval x
    rw [← hBf]
    exact hB x
  have hvv : v.eval r = -p.eval r * ((n + 3) * u.eval r) := by
    simp [v, u1, Y] <;> ring
  have hww : w.eval r = p.eval r * ((n + 1) * ((n + 2) * ((n + 3) * u.eval r))) := by
    simp [w, u3, u2, u1, Y] <;> ring
  rw [hvv] at hv
  rw [hww] at hw
  have hc : (0 : ℝ) < (n + 1) * (n + 2) := by positivity
  have hw' : 0 ≤ ((n + 1 : ℝ) * (n + 2)) *
      (p.eval r * ((n + 3) * u.eval r)) := by
    convert hw using 1 <;> ring
  have hnonneg := (mul_nonneg_iff_of_pos_left hc).mp hw'
  have hz : p.eval r * ((n + 3) * u.eval r) = 0 := by nlinarith
  exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero (by positivity) hu)

private theorem repeated_critical_common (p : ℝ[X]) (r : ℝ)
    (hA : ∀ x : ℝ, 0 ≤ (firstLaguerre p).eval x)
    (hB : 3 ≤ p.derivative.rootMultiplicity r →
      ∀ x : ℝ, 0 ≤ (secondLaguerreNumerator p).eval x)
    (hk : 2 ≤ p.derivative.rootMultiplicity r) : p.eval r = 0 := by
  have hp : p.derivative ≠ 0 := by intro hz; simp [hz] at hk
  let k := p.derivative.rootMultiplicity r
  let u := p.derivative /ₘ (X - C r) ^ k
  have hd : p.derivative = (X - C r) ^ k * u :=
    (p.derivative.pow_mul_divByMonic_rootMultiplicity_eq r).symm
  have hu : u.eval r ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero r hp
  by_cases hk2 : k = 2
  · apply double_critical_common p u r (by simpa only [hk2] using hd) hu hA
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk3
    apply higher_critical_common p u r n (by simpa only [hn, Nat.add_comm] using hd) hu hA
    exact hB hk3

/-- Two weak Laguerre tests along the finite derivative tower force
splitting over the real numbers. The bounds use the actual degree and include multiple roots. -/
theorem splits_of_two_laguerre_tower (p : ℝ[X])
    (hA : ∀ j : ℕ, j + 2 ≤ p.natDegree →
      ∀ x : ℝ, 0 ≤ (firstLaguerre (derivative^[j] p)).eval x)
    (hB : ∀ j : ℕ, j + 4 ≤ p.natDegree →
      ∀ x : ℝ, 0 ≤ (secondLaguerreNumerator (derivative^[j] p)).eval x) :
    p.Splits := by
  classical
  suffices hall : ∀ n : ℕ, ∀ q : ℝ[X], q.natDegree = n →
      (∀ j : ℕ, j + 2 ≤ q.natDegree →
        ∀ x : ℝ, 0 ≤ (firstLaguerre (derivative^[j] q)).eval x) →
      (∀ j : ℕ, j + 4 ≤ q.natDegree →
        ∀ x : ℝ, 0 ≤ (secondLaguerreNumerator (derivative^[j] q)).eval x) →
      q.Splits by exact hall p.natDegree p rfl hA hB
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hn hA hB
    by_cases hn1 : p.natDegree ≤ 1
    · exact Splits.of_natDegree_le_one hn1
    have hn0 : p.natDegree ≠ 0 := by omega
    have hp : p.derivative ≠ 0 := derivative_ne_zero.mpr hn0
    have hd : p.derivative.natDegree = p.natDegree - 1 := natDegree_derivative p
    have hs : p.derivative.Splits := by
      apply ih p.derivative.natDegree (by rw [← hn]; exact natDegree_derivative_lt hn0)
        p.derivative rfl
      · intro j hj x
        simpa only [← Function.iterate_succ_apply] using hA (j + 1) (by omega) x
      · intro j hj x
        simpa only [← Function.iterate_succ_apply] using hB (j + 1) (by omega) x
    have hdef : ∀ r ∈ p.derivative.roots.toFinset, criticalDefect p r = 0 := by
      intro r hr
      have hr0 : p.derivative.eval r = 0 := by
        simpa only [Multiset.mem_toFinset, mem_roots hp, IsRoot] using hr
      have hkpos : 0 < p.derivative.rootMultiplicity r :=
        (rootMultiplicity_pos hp).mpr hr0
      have hkbound : p.derivative.rootMultiplicity r ≤ p.derivative.natDegree := by
        rw [← count_roots]
        exact (Multiset.count_le_card _ _).trans (card_roots' _)
      by_cases hk2 : 2 ≤ p.derivative.rootMultiplicity r
      · have he : p.eval r = 0 := repeated_critical_common p r (hA 0 (by omega))
          (fun hk3 => hB 0 (by omega)) hk2
        simp [criticalDefect, he]
      · have hk1 : p.derivative.rootMultiplicity r = 1 := by omega
        have ha := hA 0 (by omega) r
        have hprod : p.eval r * p.derivative.derivative.eval r ≤ 0 := by
          simpa [firstLaguerre, hr0] using ha
        simp [criticalDefect, hk1, not_lt.mpr hprod]
    have hc := roots_card_add_critical_defect p hp
    have hz : ∑ r ∈ p.derivative.roots.toFinset, criticalDefect p r = 0 :=
      Finset.sum_eq_zero hdef
    rw [hz, add_zero, (splits_iff_card_roots.mp hs)] at hc
    exact splits_iff_card_roots.mpr (by omega)

end D5.S3.Zeros.Symmetry.RolleCriticalDefect
