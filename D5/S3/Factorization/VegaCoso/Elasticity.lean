/- GID: D5/S3/Factorization/VegaCoso/Elasticity
   generality: G
   mirror-B: D5/B/S3/Factorization/VegaCoso/Elasticity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construct two factorizations into atoms with unbounded length ratio in the fixed-one monoid. -/

import D5.S3.Factorization.VegaCoso.Monoid
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace VegaCoso

open Polynomial
open LaurentPolynomial (T)

noncomputable section

private def shortTip : ℤ[X] := X + 1

private def longTip : ℤ[X] := X ^ 2 - 1

private theorem tip_identity : linearFactor * shortTip = longTip := by
  unfold linearFactor shortTip longTip
  ring

private theorem nonneg_T (j : ℤ) : LaurentNonneg (T j) :=
  fun a => by rw [LaurentPolynomial.T_apply]; split <;> omega

private theorem laurentNonneg_add {p q : IntegralLaurent} (hp : LaurentNonneg p)
    (hq : LaurentNonneg q) : LaurentNonneg (p + q) :=
  fun a => add_nonneg (hp a) (hq a)

private theorem shortTip_nonneg : LaurentNonneg (symmetricEval shortTip) := by
  rw [shortTip, map_add, symmetricEval_X, map_one, pairSum, ← LaurentPolynomial.T_zero]
  exact laurentNonneg_add (laurentNonneg_add (nonneg_T _) (nonneg_T _)) (nonneg_T _)

private theorem longTip_nonneg : LaurentNonneg (symmetricEval longTip) := by
  have hs : pairSum 1 * pairSum 1 = pairSum 2 + (1 + 1) := by
    rw [pairSum_mul]
    rw [show (1 : ℤ) + 1 = 2 by decide, sub_self, show pairSum 0 = (T 0 : IntegralLaurent) + T (-0) by rfl, neg_zero,
      LaurentPolynomial.T_zero]
  rw [longTip, map_sub, map_pow, map_one, symmetricEval_X, pow_two, hs,
    ← add_assoc, add_sub_cancel_right, pairSum, ← LaurentPolynomial.T_zero]
  exact laurentNonneg_add (laurentNonneg_add (nonneg_T _) (nonneg_T _)) (nonneg_T _)

private theorem linearBase_pow_nonneg (n k : ℕ) :
    LaurentNonneg (symmetricEval (linearBase n ^ k)) := by
  rw [map_pow, symmetricEval_linearBase, symmetricBase_pow, shift_nonneg_iff]
  exact (base_nonneg n).pow k

private theorem linearBase_eval (n : ℕ) : (linearBase n).eval 2 = ((n : ℤ) + 1)^2 := by
  simp only [linearBase, eval_add, eval_mul, eval_C, eval_X]
  ring

private theorem linearFactor_eval : linearFactor.eval 2 = 1 := by simp [linearFactor]

private def ofPoly (p : ℤ[X]) (hn : LaurentNonneg (symmetricEval p))
    (ho : Odd (p.eval 2)) : FixedOne :=
  ⟨realize p, realize_symm p hn, by
    rw [← realize_aug p hn] at ho
    exact_mod_cast ho⟩

private theorem linearBase_nonneg (n : ℕ) : LaurentNonneg (symmetricEval (linearBase n)) := by
  simpa only [pow_one] using linearBase_pow_nonneg n 1

private theorem linearBase_odd {n : ℕ} (hn : Even n) : Odd ((linearBase n).eval 2) :=
  linearBase_eval n ▸ ((show Odd ((n : ℤ) + 1) from (by
    have h : Even (n : ℤ) := by exact_mod_cast hn
    exact h.add_one)).pow)

private def baseAtom (n : ℕ) (hn : Even n) : FixedOne :=
  ofPoly (linearBase n) (linearBase_nonneg n) (linearBase_odd hn)

private def shortAtom : FixedOne :=
  ofPoly shortTip shortTip_nonneg (by simp [shortTip]; decide)

private def longAtom : FixedOne :=
  ofPoly longTip longTip_nonneg (by simp [longTip]; decide)

private theorem aug_of_one (p : FixedOne) (h : p = 1) : augmentation p.1 = 1 := by
  rw [h]
  exact map_one augmentation

private theorem baseAtom_irreducible {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    Irreducible (baseAtom n he) := by
  refine ⟨?_, fun d e h => ?_⟩
  · rw [isUnit_fixedOne_iff]
    intro h
    have ha := aug_of_one _ h
    change augmentation (realize (linearBase n)) = 1 at ha
    have hc := realize_aug (linearBase n) (linearBase_nonneg n)
    rw [ha, linearBase_eval, Nat.cast_one] at hc
    have hpos : (2 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith only [hc, hpos, sq_nonneg ((n : ℤ) - 2)]
  · rw [isUnit_fixedOne_iff, isUnit_fixedOne_iff]
    have h' : d.1 * e.1 = realize (linearBase n) := congrArg Subtype.val h.symm
    obtain ⟨q, r, hd, he', _, _, hqpos, _, hqr⟩ :=
      realize_factorization (linearBase_nonneg n) h'
    obtain ⟨a, ha, hq, hr⟩ :=
      positive_factors_of_linearBase_power (by omega : 0 < n) 1 hqpos (by simpa using hqr)
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · left
      apply Subtype.ext
      simpa [hq] using hd
    · right
      apply Subtype.ext
      simpa [hr] using he'

private theorem shortAtom_irreducible : Irreducible shortAtom := by
  apply irreducible_of_augmentation_three
  have h := realize_aug shortTip shortTip_nonneg
  change augmentation (realize shortTip) = 3
  exact_mod_cast (show (augmentation (realize shortTip) : ℤ) = 3 by
    rw [h, shortTip, eval_add, eval_X, eval_one]; decide)

private theorem longAtom_irreducible : Irreducible longAtom := by
  apply irreducible_of_augmentation_three
  have h := realize_aug longTip longTip_nonneg
  change augmentation (realize longTip) = 3
  exact_mod_cast (show (augmentation (realize longTip) : ℤ) = 3 by
    rw [h, longTip, eval_sub, eval_pow, eval_X, eval_one]; decide)

private def correction (n k : ℕ) : ℤ[X] := linearBase n ^ k * linearFactor

private theorem correction_nonneg_iff (n k : ℕ) :
    LaurentNonneg (symmetricEval (correction n k)) ↔ Nonneg (base n ^ k * quadratic) := by
  rw [correction, map_mul, map_pow, symmetricEval_linearBase, symmetricEval_linearFactor,
    laurent_feasible_iff]

private theorem correction_eval (n k : ℕ) : (correction n k).eval 2 = (((n : ℤ) + 1)^2)^k := by
  rw [correction, eval_mul, eval_pow, linearFactor_eval, mul_one, linearBase_eval]

private def correctionAtom (n : ℕ) (hn : 0 < n) (he : Even n) : FixedOne :=
  let k := leastExponent n hn
  ofPoly (correction n k) ((correction_nonneg_iff n k).mpr (leastExponent_spec n hn))
    (by rw [correction, eval_mul, linearFactor_eval, mul_one, eval_pow]
        exact (linearBase_odd he).pow)

private theorem correctionAtom_irreducible {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    Irreducible (correctionAtom n (by omega) he) := by
  have hn' : 0 < n := by omega
  let k := leastExponent n hn'
  have hk : 0 < k := (by have h := (leastExponent_bounds hn).1; omega)
  have hnonneg : LaurentNonneg (symmetricEval (correction n k)) :=
    (correction_nonneg_iff n k).mpr (leastExponent_spec n hn')
  refine ⟨?_, fun d e h => ?_⟩
  · rw [isUnit_fixedOne_iff]
    intro h
    have ha := aug_of_one _ h
    change augmentation (realize (correction n k)) = 1 at ha
    have hc := realize_aug (correction n k) hnonneg
    rw [ha, correction_eval, Nat.cast_one] at hc
    have hpos : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hbase : (1 : ℤ) < ((n : ℤ) + 1)^2 := by
      nlinarith only [hpos, sq_nonneg ((n : ℤ) - 2)]
    exact (ne_of_gt (one_lt_pow₀ hbase (Nat.ne_of_gt hk))) hc.symm
  · rw [isUnit_fixedOne_iff, isUnit_fixedOne_iff]
    have h' : d.1 * e.1 = realize (correction n k) := congrArg Subtype.val h.symm
    obtain ⟨q, r, hd, he', hqn, hrn, hq, hr, hqr⟩ := realize_factorization hnonneg h'
    obtain ⟨a, ha, hc | hc⟩ := positive_factors_of_linearBase_power_mul hn' k hq hr hqr
    · have hf : Nonneg (base n ^ a * quadratic) :=
        (correction_nonneg_iff n a).mp (by simpa only [correction, ← hc.1] using hqn)
      have hka : k ≤ a := leastExponent_min hn' hf
      right
      apply Subtype.ext
      simpa [hc.2, Nat.sub_eq_zero_of_le hka] using he'
    · have hf : Nonneg (base n ^ a * quadratic) :=
        (correction_nonneg_iff n a).mp (by simpa only [correction, ← hc.1] using hrn)
      have hka : k ≤ a := leastExponent_min hn' hf
      left
      apply Subtype.ext
      simpa [hc.2, Nat.sub_eq_zero_of_le hka] using hd

private theorem baseAtom_pow_val (n k : ℕ) (he : Even n) :
    ((baseAtom n he) ^ k).1 = realize (linearBase n ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, realize_one]
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Submonoid.coe_mul, ih,
      realize_mul (linearBase_pow_nonneg n k) (linearBase_nonneg n)]
    rfl

private theorem factorization_identity (n : ℕ) (hn : 0 < n) (he : Even n) :
    correctionAtom n hn he * shortAtom = (baseAtom n he) ^ leastExponent n hn * longAtom := by
  let k := leastExponent n hn
  have hk := (correction_nonneg_iff n k).mpr (leastExponent_spec n hn)
  apply Subtype.ext
  change realize (correction n k) * realize shortTip = ((baseAtom n he)^k).1 * realize longTip
  rw [baseAtom_pow_val, ← realize_mul hk shortTip_nonneg,
    ← realize_mul (linearBase_pow_nonneg n k) longTip_nonneg, correction, mul_assoc, tip_identity]

/-- Every even parameter at least two gives the two factorizations with exact lengths. -/
theorem even_parameter_factorizations {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    ∃ p : FixedOne, ∃ shorter longer : List FixedOne,
      (∀ a ∈ shorter, Irreducible a) ∧ (∀ a ∈ longer, Irreducible a) ∧
      shorter.prod = p ∧ longer.prod = p ∧ shorter.length = 2 ∧
      longer.length = leastExponent n (by omega) + 1 := by
  have hn' : 0 < n := by omega
  let k := leastExponent n hn'
  let a := correctionAtom n hn' he
  let b := baseAtom n he
  have ha : Irreducible a := correctionAtom_irreducible hn he
  have hb : Irreducible b := baseAtom_irreducible hn he
  refine ⟨a * shortAtom, [a, shortAtom], List.replicate k b ++ [longAtom],
    ?_, ?_, by simp, ?_, rfl, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact shortAtom_irreducible
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain rfl := List.eq_of_mem_replicate hx
      exact hb
    · obtain rfl := List.mem_singleton.mp hx
      exact longAtom_irreducible
  · simpa only [List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil, mul_one]
      using (factorization_identity n hn' he).symm
  · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Nat.zero_add]
    rfl

/-- For every bound, one symmetric real-exponent sum of odd augmentation has a two-atom
factorization and another factorization with strictly more than twice the bound atoms. -/
theorem two_atomic_factorizations (R : ℕ) :
    ∃ p : FixedOne, ∃ shorter longer : List FixedOne,
      (∀ a ∈ shorter, Irreducible a) ∧ (∀ a ∈ longer, Irreducible a) ∧
      shorter.prod = p ∧ longer.prod = p ∧ shorter.length = 2 ∧ 2 * R < longer.length := by
  let n := 4 * (R + 1)
  have hn : 2 ≤ n := by dsimp [n]; omega
  have he : Even n := ⟨2 * (R + 1), by dsimp [n]; omega⟩
  obtain ⟨p, shorter, longer, hs, hl, hsp, hlp, hlen, hlong⟩ :=
    even_parameter_factorizations hn he
  refine ⟨p, shorter, longer, hs, hl, hsp, hlp, hlen, ?_⟩
  rw [hlong]
  have h := (leastExponent_bounds hn).1
  have hn' : n / 2 = 2 * (R + 1) := by dsimp [n]; omega
  rw [hn'] at h
  omega

/-- The lengths are unbounded relative to two for every real bound. -/
theorem two_atomic_factorizations_real (R : ℝ) :
    ∃ p : FixedOne, ∃ shorter longer : List FixedOne,
      (∀ a ∈ shorter, Irreducible a) ∧ (∀ a ∈ longer, Irreducible a) ∧
      shorter.prod = p ∧ longer.prod = p ∧ shorter.length = 2 ∧ 2 * R < (longer.length : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  obtain ⟨p, shorter, longer, hs, hl, hsp, hlp, hlen, hlong⟩ := two_atomic_factorizations N
  have hcast : (2 : ℝ) * N < (longer.length : ℝ) := by exact_mod_cast hlong
  exact ⟨p, shorter, longer, hs, hl, hsp, hlp, hlen,
    (mul_lt_mul_of_pos_left hN (by positivity)).trans hcast⟩

end

end VegaCoso
