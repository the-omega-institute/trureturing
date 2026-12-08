/- GID: D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation
   generality: I
   mirror-B: D5/B/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.claim; result=D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.result; claim=D5/S1/Dynamics/PeriodicOrbits/AsgarliGhiocaCommonTargetRefutation.claim
   digest: A degree-12 polynomial in char. 2 refutes Asgarli–Ghioca Question 9.9 (#41668). -/

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Asgarli–Ghioca Question 9.9

The common-target parameter set for `X + (X ^ 4 + X) ^ 3` and the points
`0, 1, ω` is empty over the algebraic closure of `ZMod 2`, where
`ω ^ 2 + ω + 1 = 0`.

See Question 9.9 and §1.1 of the paper. <https://arxiv.org/pdf/2508.06279v2#page=34>
-/

namespace AsgarliGhiocaCommonTargetRefutation

open Function Polynomial

noncomputable section

/-- The universal positive answer to Question 9.9. -/
def claim : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∀ (g : (AlgebraicClosure (ZMod p))[X]),
      2 ≤ g.natDegree →
      (¬ ∀ x y : AlgebraicClosure (ZMod p), g.eval (x + y) = g.eval x + g.eval y) →
      ∀ α₁ α₂ β : AlgebraicClosure (ZMod p),
        Set.Infinite {parameter : AlgebraicClosure (ZMod p) |
          ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
            (fun z => g.eval z + parameter)^[m] α₁ = β ∧
            (fun z => g.eval z + parameter)^[n] α₂ = β}

private abbrev K := AlgebraicClosure (ZMod 2)

private def g : K[X] :=
  X + (X ^ 4 + X) ^ 3

private theorem natDegree_X_pow_add_X {F : Type*} [Field F] (n : ℕ) (hn : 1 < n) :
    ((X : F[X]) ^ n + X).natDegree = n := by
  have hlt : (X : F[X]).natDegree < ((X : F[X]) ^ n).natDegree := by
    simpa only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] using hn
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private theorem degree_g : g.natDegree = 12 := by
  have hpow : (((X : K[X]) ^ 4 + X) ^ 3).natDegree = 12 := by
    rw [Polynomial.natDegree_pow, natDegree_X_pow_add_X (F := K) 4 (by decide)]
  have hlt : (X : K[X]).natDegree < (((X : K[X]) ^ 4 + X) ^ 3).natDegree := by
    rw [Polynomial.natDegree_X, hpow]
    decide
  unfold g
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hpow]

private theorem exists_power_add_eq_one (n : ℕ) (hn : 1 < n) :
    ∃ x : K, x ^ n + x = 1 := by
  let q : K[X] := X ^ n + X + C 1
  have hdegree : q.natDegree = n := by
    change (X ^ n + X + C (1 : K)).natDegree = n
    rw [Polynomial.natDegree_add_C, natDegree_X_pow_add_X (F := K) n hn]
  have hnonconstant : q.natDegree ≠ 0 := by
    rw [hdegree]
    exact (lt_trans Nat.zero_lt_one hn).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q (Polynomial.degree_ne_of_natDegree_ne hnonconstant)
  have hx' : x ^ n + x + 1 = 0 := by
    simpa only [Polynomial.IsRoot.def, q, Polynomial.eval_add, Polynomial.eval_X_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hx
  exact ⟨x, CharTwo.add_eq_zero.mp hx'⟩

private theorem cube_values {ω : K} (hω : ω ^ 2 + ω = 1) :
    ω ^ 3 = 1 ∧ (ω + 1) ^ 3 = 1 := by
  have hsq : ω ^ 2 = ω + 1 :=
    (CharTwo.add_eq_iff_eq_add.mp hω).trans (add_comm 1 ω)
  have hsq' : (ω + 1) ^ 2 = ω := by
    rw [CharTwo.add_sq, one_pow, hsq, CharTwo.add_cancel_right]
  constructor
  · calc
      ω ^ 3 = ω ^ 2 * ω := pow_succ ω 2
      _ = (ω + 1) * ω := by rw [hsq]
      _ = ω ^ 2 + ω := by rw [add_mul, one_mul, pow_two]
      _ = 1 := hω
  · calc
      (ω + 1) ^ 3 = (ω + 1) ^ 2 * (ω + 1) := pow_succ (ω + 1) 2
      _ = ω * (ω + 1) := by rw [hsq']
      _ = ω ^ 2 + ω := by rw [mul_add, mul_one, pow_two]
      _ = 1 := hω

private theorem fourth_eq_self {c : K} (hc : c ^ 3 = 1) : c ^ 4 = c := by
  calc
    c ^ 4 = c ^ 3 * c := pow_succ c 3
    _ = c := by rw [hc, one_mul]

private theorem ne_zero_of_cube_eq_one {c : K} (hc : c ^ 3 = 1) : c ≠ 0 := by
  intro hz
  rw [hz, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hc
  exact zero_ne_one hc

private def fourthPlus (x : K) : K := x ^ 4 + x

private theorem fourthPlus_add (x y : K) :
    fourthPlus (x + y) = fourthPlus x + fourthPlus y := by
  have hfourth : (x + y) ^ 4 = x ^ 4 + y ^ 4 := add_pow_char_pow x y 2 2
  simp only [fourthPlus, hfourth]
  ac_rfl

private theorem eval_g (x : K) : g.eval x = x + fourthPlus x ^ 3 := by
  simp only [g, fourthPlus, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]

private theorem g_not_additive {ω : K} (hc : ω ^ 3 = 1) (hc' : (ω + 1) ^ 3 = 1) :
    ¬ ∀ x y : K, g.eval (x + y) = g.eval x + g.eval y := by
  obtain ⟨t, htRoot⟩ := exists_power_add_eq_one 4 (by decide)
  have ht : fourthPlus t = 1 := htRoot
  have hmul : fourthPlus (ω * t) = ω := by
    calc
      fourthPlus (ω * t) = ω * fourthPlus t := by
        simp only [fourthPlus, mul_pow, fourth_eq_self hc, mul_add]
      _ = ω := by rw [ht, mul_one]
  have hsum : fourthPlus (t + ω * t) = ω + 1 := by
    rw [fourthPlus_add, ht, hmul, add_comm 1 ω]
  intro hadd
  have h := hadd t (ω * t)
  simp only [eval_g, hsum, ht, hmul, hc, hc', one_pow] at h
  have hone : (1 : K) = 0 := add_left_cancel (calc
    (t + ω * t) + 1 = (t + 1) + (ω * t + 1) := h
    _ = (t + ω * t) + (1 + 1) := by ac_rfl
    _ = (t + ω * t) + 0 := by rw [CharTwo.add_self_eq_zero])
  exact one_ne_zero hone

private def shifted (parameter : K) (x : K) : K := g.eval x + parameter

private theorem iterate_add_shift (parameter c : K) (hc : c ^ 4 = c) (n : ℕ) (x : K) :
    (shifted parameter)^[n] (x + c) = (shifted parameter)^[n] x + c := by
  have hzero : fourthPlus c = 0 := by
    simp only [fourthPlus, hc, CharTwo.add_self_eq_zero]
  have hcommute : Function.Commute (shifted parameter) (fun z => z + c) := by
    intro z
    change g.eval (z + c) + parameter = (g.eval z + parameter) + c
    simp only [eval_g, fourthPlus_add, hzero, add_zero]
    ac_rfl
  exact (hcommute.iterate_left n) x

/-- A nonzero translation hit occurs halfway around the least-period orbit of zero. -/
private theorem hit_index_is_half (f : K → K)
    (hperiod : 0 < Function.minimalPeriod f 0) {c : K} (hc : c ≠ 0)
    (htranslate : ∀ (n : ℕ) (x : K), f^[n] (x + c) = f^[n] x + c)
    {n : ℕ} (hhit : f^[n] 0 = c) :
    n % Function.minimalPeriod f 0 + n % Function.minimalPeriod f 0 =
      Function.minimalPeriod f 0 := by
  let period := Function.minimalPeriod f (0 : K)
  let index := n % period
  change index + index = period
  have hindexHit : f^[index] 0 = c :=
    (Function.iterate_mod_minimalPeriod_eq (n := n)).trans hhit
  have hindex_lt : index < period := Nat.mod_lt n hperiod
  have hindex_pos : 0 < index := by
    apply Nat.pos_of_ne_zero
    intro hzero
    apply hc
    simpa only [hzero, Function.iterate_zero_apply] using hindexHit.symm
  have hcomplement_lt : period - index < period := Nat.sub_lt hperiod hindex_pos
  have hsum : period - index + index = period := Nat.sub_add_cancel hindex_lt.le
  have hreturn : f^[period - index] c = 0 := calc
    f^[period - index] c = f^[period - index] (f^[index] 0) :=
      congrArg (f^[period - index]) hindexHit.symm
    _ = f^[period - index + index] 0 := (Function.iterate_add_apply f _ _ _).symm
    _ = 0 := by
      rw [hsum]
      exact Function.iterate_minimalPeriod
  have hcomplementHit : f^[period - index] 0 = c := by
    apply CharTwo.add_eq_zero.mp
    calc
      f^[period - index] 0 + c = f^[period - index] (0 + c) :=
        (htranslate (period - index) 0).symm
      _ = 0 := by simpa only [zero_add] using hreturn
  have hsame : period - index = index :=
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hcomplement_lt hindex_lt).mp
      (hcomplementHit.trans hindexHit.symm)
  rw [hsame] at hsum
  exact hsum

private theorem no_common_target {ω : K} (hc : ω ^ 3 = 1) (hc' : (ω + 1) ^ 3 = 1)
    (parameter : K) (m n : ℕ) (hm : 0 < m)
    (hfirst : (shifted parameter)^[m] 0 = ω) (hsecond : (shifted parameter)^[n] 1 = ω) :
    False := by
  let f := shifted parameter
  change f^[m] 0 = ω at hfirst
  change f^[n] 1 = ω at hsecond
  have htranslateOmega := iterate_add_shift parameter ω (fourth_eq_self hc)
  have htranslateOne := iterate_add_shift parameter 1 (one_pow 4)
  have htranslateOmegaOne := iterate_add_shift parameter (ω + 1) (fourth_eq_self hc')
  have htranslated : f^[n] 0 = ω + 1 := by
    apply CharTwo.eq_add_iff_add_eq.mpr
    calc
      f^[n] 0 + 1 = f^[n] (0 + 1) := (htranslateOne n 0).symm
      _ = ω := by simpa only [zero_add] using hsecond
  have hperiodic : Function.IsPeriodicPt f (m + m) 0 := by
    change f^[m + m] 0 = 0
    rw [Function.iterate_add_apply, hfirst]
    calc
      f^[m] ω = f^[m] (0 + ω) := by rw [zero_add]
      _ = f^[m] 0 + ω := htranslateOmega m 0
      _ = 0 := by rw [hfirst, CharTwo.add_self_eq_zero]
  have hperiod : 0 < Function.minimalPeriod f 0 :=
    Function.IsPeriodicPt.minimalPeriod_pos (Nat.add_pos_left hm m) hperiodic
  have hmHalf := hit_index_is_half f hperiod (ne_zero_of_cube_eq_one hc) htranslateOmega hfirst
  have hnHalf := hit_index_is_half f hperiod (ne_zero_of_cube_eq_one hc') htranslateOmegaOne
    htranslated
  have hsame : m % Function.minimalPeriod f 0 = n % Function.minimalPeriod f 0 := by
    apply Nat.mul_left_cancel (by decide : 0 < (2 : ℕ))
    simpa only [two_mul] using hmHalf.trans hnHalf.symm
  have hdistinct : ω ≠ ω + 1 := by
    intro h
    have hone : (0 : K) = 1 := add_left_cancel ((add_zero ω).trans h)
    exact zero_ne_one hone
  apply hdistinct
  calc
    ω = f^[m % Function.minimalPeriod f 0] 0 :=
      ((Function.iterate_mod_minimalPeriod_eq (n := m)).trans hfirst).symm
    _ = f^[n % Function.minimalPeriod f 0] 0 := congrArg (fun k => f^[k] 0) hsame
    _ = ω + 1 := (Function.iterate_mod_minimalPeriod_eq (n := n)).trans htranslated

/-- The degree-twelve counterexample refutes the universal positive answer. -/
theorem result : ¬ claim := by
  intro hclaim
  obtain ⟨ω, hω⟩ := exists_power_add_eq_one 2 (by decide)
  obtain ⟨hc, hc'⟩ := cube_values hω
  have hdegree : 2 ≤ g.natDegree := by
    rw [degree_g]
    decide
  have hinfinite := hclaim 2 g hdegree (g_not_additive hc hc') 0 1 ω
  obtain ⟨parameter, hparameter⟩ := hinfinite.nonempty
  change ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
    (shifted parameter)^[m] 0 = ω ∧ (shifted parameter)^[n] 1 = ω at hparameter
  obtain ⟨m, n, hm, _, hfirst, hsecond⟩ := hparameter
  exact no_common_target hc hc' parameter m n hm hfirst hsecond

end

end AsgarliGhiocaCommonTargetRefutation
