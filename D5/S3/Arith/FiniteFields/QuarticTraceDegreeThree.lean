/- GID: D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree
   generality: G
   mirror-B: D5/B/S3/Arith/FiniteFields/QuarticTraceDegreeThree
   mirror-E: none(waiver:symbolic-finite-field-theorem)
   anchors: [mathlib/module/Mathlib.FieldTheory.Finite.Basic, mathlib/module/Mathlib.FieldTheory.Finite.Trace, mathlib/module/Mathlib.FieldTheory.Finite.GaloisField]
   utility: none
   digest: The displayed quartic-trace polynomial permutes a field of order 4^e with e > 2 exactly at e = 3. -/

import D5.S3.Geometry.FiniteGeometry.HegerNagy.BinaryCertificates
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The quartic-trace polynomial of Fernando–Kousik Question 6.2

The displayed polynomial in arXiv:2606.01037v1, Question 6.2, is evaluated
over a field of order `4 ^ e`.
-/

namespace D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree

section

open scoped BigOperators

namespace QuarticTraceSum

private theorem fourth_add {K : Type*} [CommRing K] [CharP K 2] (x y : K) :
    (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow x y 2 2

variable {K : Type*} [Field K] [CharP K 2]

private theorem pow_four_succ (x : K) (i : ℕ) :
    (x ^ (4 ^ i)) ^ 4 = x ^ (4 ^ (i + 1)) := by
  rw [pow_succ (4 : ℕ) i, pow_mul]

private theorem pow_four_add (i : ℕ) (x y : K) :
    (x + y) ^ (4 ^ i) = x ^ (4 ^ i) + y ^ (4 ^ i) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hExp : (4 : ℕ) ^ i = 2 ^ (2 * i) := (pow_mul 2 2 i).symm
  rw [hExp]
  exact add_pow_char_pow x y 2 (2 * i)

/-- The partial trace formed by summing the first `m` fourth-power iterates. -/
private def partialTrace (m : ℕ) : K →+ K where
  toFun x := ∑ i ∈ Finset.range m, x ^ (4 ^ i)
  map_zero' := by
    apply Finset.sum_eq_zero
    intro i _
    exact zero_pow (pow_ne_zero i (by decide : (4 : ℕ) ≠ 0))
  map_add' x y := by
    simp only [pow_four_add, Finset.sum_add_distrib]

private theorem partialTrace_succ (m : ℕ) (x : K) :
    partialTrace (m + 1) x = partialTrace m x + x ^ (4 ^ m) :=
  Finset.sum_range_succ _ m

private theorem telescope (m : ℕ) (x : K) :
    (partialTrace m x) ^ 4 + partialTrace m x = x ^ (4 ^ m) + x := by
  induction m with
  | zero => simp [partialTrace, CharTwo.add_self_eq_zero]
  | succ m ih =>
    rw [partialTrace_succ m x, fourth_add, pow_four_succ x m]
    linear_combination ih + x ^ (4 ^ m) * (CharTwo.two_eq_zero (R := K))

private theorem map_square (m : ℕ) (x : K) :
    partialTrace m (x ^ 2) = (partialTrace m x) ^ 2 := by
  induction m with
  | zero => simp [partialTrace]
  | succ m ih =>
    rw [partialTrace_succ m (x ^ 2), partialTrace_succ m x, ih, CharTwo.add_sq]
    simp only [← pow_mul, Nat.mul_comm 2 (4 ^ m)]

end QuarticTraceSum

end

section

set_option autoImplicit false

open scoped BigOperators

private noncomputable def tracePolynomial (K : Type*) [Field K] (m : ℕ) : Polynomial K :=
  ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial K) ^ (4 ^ i)

/-- The three terms displayed in Question 6.2. -/
noncomputable def displayedPolynomial (K : Type*) [Field K] (e : ℕ) : Polynomial K :=
  tracePolynomial K (e - 1) * tracePolynomial K e +
    tracePolynomial K 2 ^ (4 ^ (e - 2)) * tracePolynomial K (e - 1) +
    tracePolynomial K e ^ 2

end

section

set_option autoImplicit false

open scoped BigOperators

namespace PolynomialReduction

variable {K : Type*} [Field K]

/-- At length `e`, this is the trace to the quartic subfield, viewed in `K`. -/
private noncomputable def quarticTrace (m : ℕ) (x : K) : K :=
  ∑ i ∈ Finset.range m, x ^ (4 ^ i)

private theorem trace_succ (m : ℕ) (x : K) :
    quarticTrace (m + 1) x = quarticTrace m x + x ^ (4 ^ m) :=
  Finset.sum_range_succ _ m

private theorem eval_tracePolynomial (m : ℕ) (x : K) :
    (tracePolynomial K m).eval x = quarticTrace m x := by
  simp only [tracePolynomial, quarticTrace, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Shifting every quartic power in the trace sum cycles its terms. -/
private theorem trace_frobenius (e k : ℕ) (x : K)
    (hPeriod : ∀ y : K, y ^ (4 ^ e) = y) :
    quarticTrace e (x ^ (4 ^ k)) = quarticTrace e x := by
  have hShift (y : K) : quarticTrace e (y ^ 4) = quarticTrace e y := by
    unfold quarticTrace
    have hSum : (∑ i ∈ Finset.range e, y ^ (4 ^ (i + 1))) + y =
        (∑ i ∈ Finset.range e, y ^ (4 ^ i)) + y := by
      calc
        _ = ∑ i ∈ Finset.range (e + 1), y ^ (4 ^ i) := by
          rw [Finset.sum_range_succ', pow_zero, pow_one]
        _ = _ := by rw [Finset.sum_range_succ, hPeriod y]
    simpa only [pow_succ' (4 : ℕ), pow_mul] using add_right_cancel hSum
  induction k with
  | zero => rw [pow_zero, pow_one]
  | succ k ih => rw [pow_succ (4 : ℕ) k, pow_mul, hShift, ih]

private theorem charTwo_of_card [Fintype K] {e : ℕ} (he : 2 < e)
    (hcard : Fintype.card K = 4 ^ e) : CharP K 2 := by
  have hEven : Fintype.card K % 2 = 0 := by
    rw [hcard, Nat.pow_mod]
    simp [show e ≠ 0 by omega]
  exact ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr hEven)

/-- Evaluation after the quartic Frobenius substitution. -/
private theorem eval_displayedPolynomial [Fintype K] {e : ℕ} (he : 2 < e)
    (hcard : Fintype.card K = 4 ^ e) (x : K) :
    let z := x ^ (4 ^ (e - 2))
    (displayedPolynomial K e).eval x = z * quarticTrace e z + z ^ 5 + z ^ 8 := by
  letI : CharP K 2 := charTwo_of_card he hcard
  let z := x ^ (4 ^ (e - 2))
  have hPeriod (y : K) : y ^ (4 ^ e) = y := by
    rw [← hcard]
    exact FiniteField.pow_card y
  have hTrace : quarticTrace e z = quarticTrace e x :=
    trace_frobenius e (e - 2) x hPeriod
  have hLast : z ^ 4 = x ^ (4 ^ (e - 1)) := by
    change (x ^ (4 ^ (e - 2))) ^ 4 = _
    rw [← pow_mul, ← pow_succ (4 : ℕ), show e - 2 + 1 = e - 1 by omega]
  have hPrev : quarticTrace (e - 1) x = quarticTrace e x + z ^ 4 := by
    have hSplit : quarticTrace e x = quarticTrace (e - 1) x + z ^ 4 := by
      simpa only [show e - 1 + 1 = e by omega, ← hLast] using trace_succ (e - 1) x
    rw [hSplit, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hSecond : quarticTrace 2 x ^ (4 ^ (e - 2)) = z + z ^ 4 := by
    have hTwo : quarticTrace 2 x = x + x ^ 4 := by
      rw [trace_succ 1 x, trace_succ 0 x]
      simp [quarticTrace]
    let φ := iterateFrobenius K 2 (2 * (e - 2))
    have hφ (y : K) : φ y = y ^ (4 ^ (e - 2)) :=
      congrArg (fun n : ℕ => y ^ n) (pow_mul (2 : ℕ) 2 (e - 2))
    calc
      _ = φ (x + x ^ 4) := by rw [hTwo, hφ]
      _ = φ x + (φ x) ^ 4 := by rw [map_add, map_pow]
      _ = z + z ^ 4 := by rw [hφ]
  change (displayedPolynomial K e).eval x = z * quarticTrace e z + z ^ 5 + z ^ 8
  simp only [displayedPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, eval_tracePolynomial, hSecond, hPrev, hTrace]
  linear_combination
    (quarticTrace e x ^ 2 + quarticTrace e x * z ^ 4) * (CharTwo.two_eq_zero (R := K))

/-- The displayed polynomial takes the same value at zero and one in even degree. -/
private theorem eval_zero_eq_eval_one_of_even [Fintype K] {e : ℕ} (he : 2 < e)
    (hcard : Fintype.card K = 4 ^ e) (hEven : Even e) :
    (displayedPolynomial K e).eval (0 : K) = (displayedPolynomial K e).eval 1 := by
  letI : CharP K 2 := charTwo_of_card he hcard
  have hOne : quarticTrace e (1 : K) = 0 := by
    have hCast : quarticTrace e (1 : K) = (e : K) := by
      simp [quarticTrace, nsmul_eq_mul]
    rw [hCast, CharTwo.natCast_eq_ite, if_pos hEven]
  have hZero : (0 : K) ^ (4 ^ (e - 2)) = 0 :=
    zero_pow (pow_ne_zero _ (by decide : (4 : ℕ) ≠ 0))
  rw [eval_displayedPolynomial he hcard (0 : K), eval_displayedPolynomial he hcard (1 : K)]
  simp [hZero, hOne, CharTwo.add_self_eq_zero]

end PolynomialReduction

end

section

/-! Exact certificates for the small odd degrees in Fernando–Kousik Question 6.2. -/

set_option autoImplicit false

open ArcArithmetic PolynomialReduction

namespace SmallDegrees

variable {K : Type*} [Field K]

/-- The evaluation obtained by the quartic Frobenius substitution. -/
private noncomputable def reduced (e : ℕ) (x : K) : K :=
  x * quarticTrace e x + x ^ 5 + x ^ 8

private def inverseThree (y : K) : K :=
  y ^ 2 + y ^ 8 + y ^ 14 + y ^ 20 + y ^ 26 + y ^ 32 + y ^ 35 + y ^ 41 + y ^ 44

/-- The inverse certificate reduces modulo `X^64 + X` in characteristic two. -/
private theorem inverseThree_eval [CharP K 2] (x : K) (hx : x ^ 64 = x) :
    inverseThree (reduced 3 x) = x := by
  have hroot : decode x 65 (2 ^ 64 + 2) = 0 := by
    have hmask : (2 ^ 64 + 2 : ℕ) = (2 ^ 64 : ℕ).xor 2 := rfl
    rw [hmask, decode_xor, decode_two_pow, decode_X x (by decide), hx,
      CharTwo.add_self_eq_zero]
  have hbase : decode x 64 0x20104 = reduced 3 x := by
    rw [decode_extend x (m := 18) (by decide) (by decide)]
    norm_num [decode, reduced, quarticTrace, Finset.sum_range_succ, Nat.testBit,
      Nat.shiftRight_eq_div_pow]
    linear_combination -(x ^ 5) * (CharTwo.two_eq_zero (R := K))
  let p (n : ℕ) := power (2 ^ 64) (2 ^ 64 + 2) 64 6 0x20104 n
  have hp (n : ℕ) (hn : n < 2 ^ 6) : decode x 64 (p n) = reduced 3 x ^ n := by
    rw [← hbase]
    exact (decode_power x (by decide) (by decide) hroot (by decide) 6
      (by decide : 0x20104 < 2 ^ 64) hn).2
  unfold inverseThree
  rw [← hp 2 (by decide), ← hp 8 (by decide), ← hp 14 (by decide),
    ← hp 20 (by decide), ← hp 26 (by decide), ← hp 32 (by decide),
    ← hp 35 (by decide), ← hp 41 (by decide), ← hp 44 (by decide)]
  simp only [← decode_xor]
  have hmask :
      ((((((((p 2).xor (p 8)).xor (p 14)).xor (p 20)).xor (p 26)).xor
        (p 32)).xor (p 35)).xor (p 41)).xor (p 44) = 2 := by
    dsimp only [p]
    decide
  rw [hmask, decode_X x (by decide)]

/-- The reduced evaluation is injective over every field of order `4 ^ 3`. -/
private theorem reduced_injective_three [Fintype K] (hcard : Fintype.card K = 4 ^ 3) :
    Function.Injective (reduced (K := K) 3) := by
  let : CharP K 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr (by
    rw [hcard]
    decide))
  have hperiod (x : K) : x ^ 64 = x := by
    have h := FiniteField.pow_card x
    rw [hcard] at h
    exact h
  have hinverse : Function.LeftInverse inverseThree (reduced (K := K) 3) :=
    fun x => inverseThree_eval x (hperiod x)
  exact hinverse.injective

private def quarticTraceMask (m modulus a : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => (quarticTraceMask m modulus a e).xor
      (power (2 ^ m) modulus m (2 * e + 1) a (4 ^ e))

private def reducedMask (m modulus e a : ℕ) : ℕ :=
  let q := 2 ^ m
  (multiply q modulus m a (quarticTraceMask m modulus a e)).xor
    (power q modulus m 3 a 5) |>.xor (power q modulus m 4 a 8)

/-- Interpret the computed bits of the reduced polynomial in a ring containing the root. -/
private theorem decode_reducedMask {R : Type*} [CommRing R] [CharP R 2]
    (t : R) {m modulus a : ℕ} (hm : 0 < m)
    (hlo : 2 ^ m ≤ modulus) (hhi : modulus < 2 ^ (m + 1))
    (hroot : decode t (m + 1) modulus = 0) (ha : a < 2 ^ m) (e : ℕ) :
    decode t m (reducedMask m modulus e a) =
      decode t m a * (∑ i ∈ Finset.range e, (decode t m a) ^ (4 ^ i)) +
        decode t m a ^ 5 + decode t m a ^ 8 := by
  have htrace (j : ℕ) :
      quarticTraceMask m modulus a j < 2 ^ m ∧
      decode t m (quarticTraceMask m modulus a j) =
        ∑ i ∈ Finset.range j, (decode t m a) ^ (4 ^ i) := by
    induction j with
    | zero => simp [quarticTraceMask, decode_zero]
    | succ j ih =>
      have hbound : 4 ^ j < 2 ^ (2 * j + 1) := by
        rw [pow_succ, pow_mul]
        change 4 ^ j < 4 ^ j * 2
        have hpos := pow_pos (by decide : 0 < (4 : ℕ)) j
        omega
      obtain ⟨hlt, hpow⟩ := decode_power t hlo hhi hroot hm _ ha hbound
      refine ⟨Nat.xor_lt_two_pow ih.1 hlt, ?_⟩
      rw [quarticTraceMask, decode_xor, ih.2, hpow, Finset.sum_range_succ]
  obtain ⟨htrBound, htrEq⟩ := htrace e
  have hmul := (decode_multiply t hlo hhi hroot m ha htrBound).2
  have h5 := (decode_power t hlo hhi hroot hm 3 ha (by decide : 5 < 2 ^ 3)).2
  have h8 := (decode_power t hlo hhi hroot hm 4 ha (by decide : 8 < 2 ^ 4)).2
  simp only [reducedMask, decode_xor, hmul, h5, h8, htrEq]

private theorem collision_of_binary_certificate [Fintype K] {e modulus a b : ℕ}
    (he : 0 < e) (hcard : Fintype.card K = 4 ^ e)
    (hlo : 2 ^ (2 * e) ≤ modulus) (hhi : modulus < 2 ^ (2 * e + 1))
    (hirr : Irreducible (binaryPolynomial (2 * e) modulus))
    (hdegree : (binaryPolynomial (2 * e) modulus).natDegree = 2 * e)
    (ha : a < 2 ^ (2 * e)) (hb : b < 2 ^ (2 * e)) (hne : a.xor b ≠ 0)
    (hcollision : reducedMask (2 * e) modulus e a = reducedMask (2 * e) modulus e b) :
    ∃ x y : K, x ≠ y ∧ reduced e x = reduced e y := by
  let p := binaryPolynomial (2 * e) modulus
  let : Fact (Irreducible p) := ⟨hirr⟩
  let F := AdjoinRoot p
  let t : F := AdjoinRoot.root p
  let : CharP F 2 := charP_of_injective_ringHom (AdjoinRoot.of p).injective 2
  have hEven : Fintype.card K % 2 = 0 := by
    rw [hcard, Nat.pow_mod]
    simp [he.ne']
  let : CharP K 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr hEven)
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hfinF : Module.finrank (ZMod 2) F = 2 * e :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finrank.trans hdegree
  have hfinK : Module.finrank (ZMod 2) K = 2 * e := by
    apply Nat.pow_right_injective (a := 2) le_rfl
    exact (FiniteField.pow_finrank_eq_card 2 K).trans (hcard.trans (pow_mul 2 2 e).symm)
  obtain ⟨emb⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show Module.finrank (ZMod 2) F ∣ Module.finrank (ZMod 2) K by rw [hfinF, hfinK])
  have hroot : decode t (2 * e + 1) modulus = 0 := by
    calc
      _ = AdjoinRoot.mk p (decode Polynomial.X (2 * e + 1) modulus) := by
        simp only [decode, map_sum, apply_ite (AdjoinRoot.mk p), map_pow, map_zero,
          AdjoinRoot.mk_X, t]
      _ = 0 := AdjoinRoot.mk_self
  have hm : 0 < 2 * e := by omega
  have hneq : decode t (2 * e) a ≠ decode t (2 * e) b := by
    intro hab
    apply decode_ne_zero hlo hhi (Nat.xor_lt_two_pow ha hb) hne
    change decode t (2 * e) (a.xor b) = 0
    rw [decode_xor, hab, CharTwo.add_self_eq_zero]
  have hc := congrArg (decode t (2 * e)) hcollision
  rw [decode_reducedMask t hm hlo hhi hroot ha, decode_reducedMask t hm hlo hhi hroot hb] at hc
  have map_reduced (z : F) : emb (reduced e z) = reduced e (emb z) := by
    simp only [reduced, quarticTrace, map_add, map_mul, map_pow, map_sum]
  refine ⟨emb (decode t (2 * e) a), emb (decode t (2 * e) b),
    fun h => hneq (emb.injective h), ?_⟩
  rw [← map_reduced, ← map_reduced]
  exact congrArg emb hc

/-- The masks `0x42` and `0x68` both give `0x251` modulo `X^10 + X^3 + 1`. -/
private theorem reduced_collision_five [Fintype K] (hcard : Fintype.card K = 4 ^ 5) :
    ∃ x y : K, x ≠ y ∧ reduced 5 x = reduced 5 y := by
  obtain ⟨hirr, hdeg⟩ := irreducible_of_modulusCheck (m := 10) (f := 0x409) (by decide) rfl
  exact collision_of_binary_certificate (a := 0x42) (b := 0x68) (by decide) hcard
    (by decide) (by decide) hirr hdeg (by decide) (by decide) (by decide)
    ((show reducedMask 10 0x409 5 0x42 = 0x251 from rfl).trans
      (show reducedMask 10 0x409 5 0x68 = 0x251 from rfl).symm)

/-- The masks `0x52` and `0x60` both give `0x28ce` modulo `X^14 + X^5 + 1`. -/
private theorem reduced_collision_seven [Fintype K] (hcard : Fintype.card K = 4 ^ 7) :
    ∃ x y : K, x ≠ y ∧ reduced 7 x = reduced 7 y := by
  obtain ⟨hirr, hdeg⟩ := irreducible_of_modulusCheck (m := 14) (f := 0x4021) (by decide) rfl
  exact collision_of_binary_certificate (a := 0x52) (b := 0x60) (by decide) hcard
    (by decide) (by decide) hirr hdeg (by decide) (by decide) (by decide)
    ((show reducedMask 14 0x4021 7 0x52 = 0x28ce from rfl).trans
      (show reducedMask 14 0x4021 7 0x60 = 0x28ce from rfl).symm)

/-- The masks `0x2d` and `0x8b` both give `0x3fe68` modulo `X^18 + X^3 + 1`. -/
private theorem reduced_collision_nine [Fintype K] (hcard : Fintype.card K = 4 ^ 9) :
    ∃ x y : K, x ≠ y ∧ reduced 9 x = reduced 9 y := by
  obtain ⟨hirr, hdeg⟩ := irreducible_of_modulusCheck (m := 18) (f := 0x40009) (by decide) rfl
  exact collision_of_binary_certificate (a := 0x2d) (b := 0x8b) (by decide) hcard
    (by decide) (by decide) hirr hdeg (by decide) (by decide) (by decide)
    ((show reducedMask 18 0x40009 9 0x2d = 0x3fe68 from rfl).trans
      (show reducedMask 18 0x40009 9 0x8b = 0x3fe68 from rfl).symm)

/-- The displayed polynomial and the reduced evaluation differ by a bijective substitution. -/
private theorem injective_displayed_iff [Fintype K] {e : ℕ} (he : 2 < e)
    (hcard : Fintype.card K = 4 ^ e) :
    Function.Injective (displayedPolynomial K e).eval ↔ Function.Injective (reduced (K := K) e) := by
  let : CharP K 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr (by
    rw [hcard, Nat.pow_mod]
    simp [show e ≠ 0 by omega]))
  let frob := iterateFrobenius K 2 (2 * (e - 2))
  have hbij : Function.Bijective frob := (Finite.injective_iff_bijective).mp frob.injective
  have heval (x : K) : (displayedPolynomial K e).eval x = reduced e (frob x) := by
    have hpow : frob x = x ^ (4 ^ (e - 2)) :=
      congrArg (fun n : ℕ => x ^ n) (pow_mul (2 : ℕ) 2 (e - 2))
    rw [hpow]
    exact eval_displayedPolynomial he hcard x
  constructor
  · intro hinj x y hxy
    obtain ⟨a, rfl⟩ := hbij.surjective x
    obtain ⟨b, rfl⟩ := hbij.surjective y
    exact congrArg frob (hinj (by simpa only [heval] using hxy))
  · intro hinj a b hab
    exact hbij.injective (hinj (by simpa only [heval] using hab))

/-- The displayed Question 6.2 polynomial permutes every field of order `4 ^ 3`. -/
private theorem displayed_bijective_three [Fintype K] (hcard : Fintype.card K = 4 ^ 3) :
    Function.Bijective (displayedPolynomial K 3).eval :=
  Finite.injective_iff_bijective.mp <|
    (injective_displayed_iff (by decide) hcard).2 (reduced_injective_three hcard)

/-- The displayed Question 6.2 polynomial has a collision over every field of order `4 ^ 5`. -/
private theorem displayed_collision_five [Fintype K] (hcard : Fintype.card K = 4 ^ 5) :
    ∃ x y : K, x ≠ y ∧
      (displayedPolynomial K 5).eval x = (displayedPolynomial K 5).eval y := by
  have h : ¬ Function.Injective (displayedPolynomial K 5).eval := by
    rw [injective_displayed_iff (by decide) hcard]
    intro hinj
    obtain ⟨x, y, hne, heq⟩ := reduced_collision_five hcard
    exact hne (hinj heq)
  obtain ⟨x, y, heq, hne⟩ := Function.not_injective_iff.mp h
  exact ⟨x, y, hne, heq⟩

/-- The displayed Question 6.2 polynomial has a collision over every field of order `4 ^ 7`. -/
private theorem displayed_collision_seven [Fintype K] (hcard : Fintype.card K = 4 ^ 7) :
    ∃ x y : K, x ≠ y ∧
      (displayedPolynomial K 7).eval x = (displayedPolynomial K 7).eval y := by
  have h : ¬ Function.Injective (displayedPolynomial K 7).eval := by
    rw [injective_displayed_iff (by decide) hcard]
    intro hinj
    obtain ⟨x, y, hne, heq⟩ := reduced_collision_seven hcard
    exact hne (hinj heq)
  obtain ⟨x, y, heq, hne⟩ := Function.not_injective_iff.mp h
  exact ⟨x, y, hne, heq⟩

/-- The displayed Question 6.2 polynomial has a collision over every field of order `4 ^ 9`. -/
private theorem displayed_collision_nine [Fintype K] (hcard : Fintype.card K = 4 ^ 9) :
    ∃ x y : K, x ≠ y ∧
      (displayedPolynomial K 9).eval x = (displayedPolynomial K 9).eval y := by
  have h : ¬ Function.Injective (displayedPolynomial K 9).eval := by
    rw [injective_displayed_iff (by decide) hcard]
    intro hinj
    obtain ⟨x, y, hne, heq⟩ := reduced_collision_nine hcard
    exact hne (hinj heq)
  obtain ⟨x, y, heq, hne⟩ := Function.not_injective_iff.mp h
  exact ⟨x, y, hne, heq⟩

end SmallDegrees

end

section

set_option autoImplicit false

namespace TraceZeroCollision

open QuarticTraceSum (partialTrace map_square telescope)

variable {K : Type*} [Field K] [CharP K 2]

/-- The reduced quartic-trace map in Question 6.2. -/
private def reducedMap (e : ℕ) (z : K) : K :=
  z * partialTrace e z + z ^ 5 + z ^ 8

private theorem trace_fourth (e : ℕ) (hPeriod : ∀ x : K, x ^ (4 ^ e) = x)
    (x : K) : partialTrace e (x ^ 4) = partialTrace e x := by
  have hMap : partialTrace e (x ^ 4) = (partialTrace e x) ^ 4 := by
    change partialTrace e (x ^ (2 * 2)) = (partialTrace e x) ^ (2 * 2)
    simp only [pow_mul, map_square]
  rw [hMap]
  have hFixed := telescope e x
  rw [hPeriod x, CharTwo.add_self_eq_zero] at hFixed
  linear_combination hFixed - partialTrace e x * (CharTwo.two_eq_zero (R := K))

/-- The two trace constraints and a solution of the fourth-power equation give
a collision between two elements of trace zero. -/
private theorem exists_trace_zero_collision {e : ℕ}
    (hPeriod : ∀ x : K, x ^ (4 ^ e) = x) (b : K)
    (hP : partialTrace e (b ^ 9 + b ^ 6) = 1)
    (hR : partialTrace e (b ^ 13 + b ^ 10 + b ^ 7) = 0)
    (hRoot : ∃ y : K, y ^ 4 + y = 1 + (b ^ 4 + b) ^ 3) :
    ∃ x z : K, x ≠ z ∧ partialTrace e x = 0 ∧ partialTrace e z = 0 ∧
      reducedMap e x = reducedMap e z := by
  obtain ⟨y, hy⟩ := hRoot
  let a := b ^ 4 + b
  let T : K →+ K := partialTrace e
  change y ^ 4 + y = 1 + a ^ 3 at hy
  have hTwo := CharTwo.two_eq_zero (R := K)
  have hTraceFourth (x : K) : T (x ^ 4) = T x := trace_fourth e hPeriod x
  have hCubeExpand : a ^ 3 = (b ^ 9 + b ^ 6) + (b ^ 3) ^ 4 + b ^ 3 := by
    dsimp [a]
    linear_combination (b ^ 9 + b ^ 6) * hTwo
  have hCube : T (a ^ 3) = 1 := by
    calc
      T (a ^ 3) = T (b ^ 9 + b ^ 6) + T (b ^ 3) + T (b ^ 3) := by
        simp only [hCubeExpand, map_add, hTraceFourth]
      _ = 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, hP]
  have ha : a ≠ 0 := by
    intro haz
    rw [haz, zero_pow (by decide : (3 : ℕ) ≠ 0), map_zero] at hCube
    exact zero_ne_one hCube
  have hTraceA : T a = 0 := by
    change T (b ^ 4 + b) = 0
    rw [map_add, hTraceFourth, CharTwo.add_self_eq_zero]
  have hWeighted : T (b ^ 4 * (1 + a ^ 3)) = 0 := by
    have hExpand : b ^ 4 * (1 + a ^ 3) =
        (b ^ 13 + b ^ 10 + b ^ 7) + ((b ^ 4) ^ 4 + b ^ 4) := by
      rw [hCubeExpand]
      ring
    calc
      T (b ^ 4 * (1 + a ^ 3)) = T (b ^ 13 + b ^ 10 + b ^ 7) +
          (T (b ^ 4) + T (b ^ 4)) := by
        simp only [hExpand, map_add, hTraceFourth]
      _ = 0 := by rw [CharTwo.add_self_eq_zero, add_zero, hR]
  have hTraceAy : T (a * y) = 0 := by
    calc
      T (a * y) = T (b ^ 4 * y) + T (b * y) := by
        change T ((b ^ 4 + b) * y) = _
        rw [add_mul, map_add]
      _ = T (b ^ 4 * y) + T (b ^ 4 * y ^ 4) := by
        rw [← mul_pow, hTraceFourth]
      _ = T (b ^ 4 * (y ^ 4 + y)) := by
        rw [mul_add, map_add, add_comm]
      _ = 0 := by rw [hy, hWeighted]
  have hTraceShift : T (a * y + a) = 0 := by
    rw [map_add, hTraceAy, hTraceA, add_zero]
  have hShiftFourth : (a * y + a) ^ 4 = (a * y) ^ 4 + a ^ 4 := by
    change (a * y + a) ^ (2 * 2) = (a * y) ^ (2 * 2) + a ^ (2 * 2)
    simp only [pow_mul, CharTwo.add_sq]
  have hShiftEighth : (a * y + a) ^ 8 = (a * y) ^ 8 + a ^ 8 := by
    change (a * y + a) ^ (4 * 2) = (a * y) ^ (4 * 2) + a ^ (4 * 2)
    simp only [pow_mul, hShiftFourth, CharTwo.add_sq]
  have hDifference :
      ((a * y + a) ^ 5 + (a * y + a) ^ 8) + ((a * y) ^ 5 + (a * y) ^ 8) =
        a ^ 5 * (y ^ 4 + y + 1 + a ^ 3) := by
    rw [pow_succ (a * y + a) 4, pow_succ (a * y) 4, hShiftFourth, hShiftEighth]
    linear_combination ((a * y) ^ 5 + (a * y) ^ 8) * hTwo
  have hSum : reducedMap e (a * y + a) + reducedMap e (a * y) = 0 := by
    unfold reducedMap
    rw [show partialTrace e (a * y + a) = 0 from hTraceShift,
      show partialTrace e (a * y) = 0 from hTraceAy]
    simp only [mul_zero, zero_add]
    rw [hDifference, hy]
    linear_combination (a ^ 5 + a ^ 8) * hTwo
  refine ⟨a * y, a * y + a, ?_, hTraceAy, hTraceShift, ?_⟩
  · intro h
    apply ha
    have hCancel : a * y + a = a * y + 0 := h.symm.trans (add_zero (a * y)).symm
    exact add_left_cancel hCancel
  · linear_combination hSum - reducedMap e (a * y + a) * hTwo

end TraceZeroCollision

end

section

set_option autoImplicit false

open scoped BigOperators

namespace FourthPowerEquation

open QuarticTraceSum (fourth_add map_square partialTrace partialTrace_succ pow_four_succ telescope)

variable {K : Type*} [Field K] [CharP K 2]

/-- Pairing consecutive Frobenius iterates leaves one term that wraps around
at the end of the odd trace period. -/
private theorem fourthRoot_of_partialTrace_eq_zero {e : ℕ} (he : Odd e)
    (hPeriod : ∀ x : K, x ^ (4 ^ e) = x) (u : K)
    (hu : partialTrace e u = 0) :
    let y := ∑ j ∈ Finset.range ((e - 1) / 2 + 1), u ^ (4 ^ (2 * j))
    y ^ 4 + y = u := by
  obtain ⟨n, rfl⟩ := he
  let evenSum (m : ℕ) : K := ∑ j ∈ Finset.range m, u ^ (4 ^ (2 * j))
  have hEvenSucc (m : ℕ) :
      evenSum (m + 1) = evenSum m + u ^ (4 ^ (2 * m)) :=
    Finset.sum_range_succ _ m
  have hPair (m : ℕ) : (evenSum m) ^ 4 + evenSum m = partialTrace (2 * m) u := by
    induction m with
    | zero => simp [evenSum, partialTrace]
    | succ m ih =>
      have hCount : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hEvenSucc, fourth_add, pow_four_succ u (2 * m), hCount,
        partialTrace_succ, partialTrace_succ, ← ih]
      simp only [add_assoc, add_left_comm, add_comm]
  have hHalf : (2 * n + 1 - 1) / 2 = n := by omega
  simp only [hHalf]
  change (evenSum (n + 1)) ^ 4 + evenSum (n + 1) = u
  rw [partialTrace_succ, ← hPair n] at hu
  rw [hEvenSucc, fourth_add, pow_four_succ u (2 * n), hPeriod u]
  linear_combination hu

private theorem trace_one_of_odd {e : ℕ} (he : Odd e) :
    partialTrace e (1 : K) = 1 := by
  obtain ⟨n, rfl⟩ := he
  induction n with
  | zero =>
    change partialTrace (0 + 1) (1 : K) = 1
    rw [partialTrace_succ]
    simp [partialTrace]
  | succ n ih =>
    have hCount : 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 := by omega
    rw [hCount, partialTrace_succ, partialTrace_succ, ih]
    simp only [one_pow]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The trace condition on `b ^ 9 + b ^ 6` supplies the fourth-root
hypothesis of `TraceZeroCollision.exists_trace_zero_collision`. -/
private theorem hRoot {e : ℕ} (he : Odd e)
    (hPeriod : ∀ x : K, x ^ (4 ^ e) = x) (b : K)
    (hP : partialTrace e (b ^ 9 + b ^ 6) = 1) :
    ∃ y : K, y ^ 4 + y = 1 + (b ^ 4 + b) ^ 3 := by
  have hTraceCoboundary (x : K) : partialTrace e (x ^ 4 + x) = 0 := by
    rw [map_add]
    have hMap : partialTrace e (x ^ 4) = (partialTrace e x) ^ 4 := by
      change partialTrace e (x ^ (2 * 2)) = (partialTrace e x) ^ (2 * 2)
      simp only [pow_mul, map_square]
    rw [hMap, telescope, hPeriod x, CharTwo.add_self_eq_zero]
  have hCube : (b ^ 4 + b) ^ 3 = (b ^ 9 + b ^ 6) + ((b ^ 3) ^ 4 + b ^ 3) := by
    linear_combination (b ^ 9 + b ^ 6) * (CharTwo.two_eq_zero (R := K))
  let u : K := 1 + (b ^ 4 + b) ^ 3
  have hu : partialTrace e u = 0 := by
    change partialTrace e (1 + (b ^ 4 + b) ^ 3) = 0
    rw [hCube, map_add, map_add, trace_one_of_odd he, hP, hTraceCoboundary,
      add_zero, CharTwo.add_self_eq_zero]
  exact ⟨∑ j ∈ Finset.range ((e - 1) / 2 + 1), u ^ (4 ^ (2 * j)),
    fourthRoot_of_partialTrace_eq_zero he hPeriod u hu⟩

end FourthPowerEquation

end

section

/-! The trace phase and its additive derivative for Fernando–Kousik Question 6.2. -/

set_option autoImplicit false

namespace PhasePolynomial

open QuarticTraceSum (fourth_add)

variable {K A : Type*} [CommRing K] [CharP K 2] [AddCommMonoid A]

/-- The polynomial before moving Frobenius powers across the trace. -/
private def phasePolynomial (lam mu x : K) : K :=
  lam * (x ^ 9 + x ^ 6) + mu * (x ^ 13 + x ^ 10 + x ^ 7)

private def normalizedPhase (lam lamRoot mu muRoot x : K) : K :=
  lam * x ^ 9 + lamRoot * x ^ 3 + mu * x ^ 13 + muRoot * x ^ 5 + mu * x ^ 7

private theorem trace_fourth (τ : K →+ A) (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    (z : K) : τ (z ^ 4) = τ z := by
  calc
    τ (z ^ 4) = τ ((z ^ 2) ^ 2) := by
      apply congrArg (fun w : K => τ w)
      ring
    _ = τ (z ^ 2) := hSquare _
    _ = τ z := hSquare _

private theorem trace_mul_sq (τ : K →+ A) (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    {c r : K} (hRoot : r ^ 2 = c) (z : K) : τ (c * z ^ 2) = τ (r * z) := by
  rw [← hRoot, ← mul_pow, hSquare]

private theorem trace_mul_fourth (τ : K →+ A)
    (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    {c r : K} (hRoot : r ^ 4 = c) (z : K) : τ (c * z ^ 4) = τ (r * z) := by
  rw [← hRoot, ← mul_pow, trace_fourth τ hSquare]

/-- The phase with zero `mu` has quadratic degrees three and nine and zero affine part. -/
private theorem trace_p_normal_form (τ : K →+ A) (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    {lam lamRoot : K} (hLam : lamRoot ^ 2 = lam) (x : K) :
    τ (lam * (x ^ 9 + x ^ 6)) = τ (lamRoot * x ^ 3 + lam * x ^ 9) := by
  have h6 : τ (lam * x ^ 6) = τ (lamRoot * x ^ 3) := by
    rw [show x ^ 6 = (x ^ 3) ^ 2 from pow_mul x 3 2]
    exact trace_mul_sq τ hSquare hLam (x ^ 3)
  simpa only [mul_add, map_add, h6] using
    (add_comm (τ (lam * x ^ 9)) (τ (lamRoot * x ^ 3)))

private theorem trace_phase_normalized (τ : K →+ A)
    (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    {lam lamRoot mu muRoot : K} (hLam : lamRoot ^ 2 = lam)
    (hMu : muRoot ^ 2 = mu) (x : K) :
    τ (phasePolynomial lam mu x) = τ (normalizedPhase lam lamRoot mu muRoot x) := by
  have h10 : τ (mu * x ^ 10) = τ (muRoot * x ^ 5) := by
    rw [show x ^ 10 = (x ^ 5) ^ 2 from pow_mul x 5 2]
    exact trace_mul_sq τ hSquare hMu (x ^ 5)
  unfold phasePolynomial normalizedPhase
  rw [map_add, trace_p_normal_form τ hSquare hLam]
  simp only [mul_add, map_add, h10]
  ac_rfl

private theorem add_eighth (x a : K) : (x + a) ^ 8 = x ^ 8 + a ^ 8 := by
  simpa only [← pow_mul] using
    (calc
      ((x + a) ^ 4) ^ 2 = (x ^ 4 + a ^ 4) ^ 2 := by rw [fourth_add]
      _ = (x ^ 4) ^ 2 + (a ^ 4) ^ 2 := CharTwo.add_sq _ _)

private theorem diff_two_bits (x a : K) (n : ℕ)
    (hn : (x + a) ^ n = x ^ n + a ^ n) :
    (x + a) ^ (n + 1) + x ^ (n + 1) = x * a ^ n + a * x ^ n + a ^ (n + 1) := by
  rw [pow_succ (x + a) n, pow_succ x n, pow_succ a n, hn]
  calc
    _ = (x ^ n * x + x ^ n * x) + (x * a ^ n + a * x ^ n + a ^ n * a) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

private theorem diff_three_bits (x a : K) (m n : ℕ)
    (hm : (x + a) ^ m = x ^ m + a ^ m)
    (hn : (x + a) ^ n = x ^ n + a ^ n) :
    (x + a) ^ (m + n + 1) + x ^ (m + n + 1) =
      a * x ^ (m + n) + a ^ m * x ^ (n + 1) + a ^ n * x ^ (m + 1) +
        (a ^ m * a ^ n * x + a * a ^ n * x ^ m + a * a ^ m * x ^ n) +
        a ^ (m + n + 1) := by
  simp only [pow_succ _ (m + n), pow_add _ m n, pow_succ _ n, pow_succ _ m, hm, hn]
  calc
    _ = (x ^ m * x ^ n * x + x ^ m * x ^ n * x) +
        (a * (x ^ m * x ^ n) + a ^ m * (x ^ n * x) + a ^ n * (x ^ m * x) +
          (a ^ m * a ^ n * x + a * a ^ n * x ^ m + a * a ^ m * x ^ n) +
          a ^ m * a ^ n * a) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- The power-of-two terms in the normalized polynomial's derivative. -/
private def derivativeLinearPart (lam lamRoot mu muRoot a : K) : K →+ K where
  toFun x :=
    (lam * a ^ 8 + lamRoot * a ^ 2 + muRoot * a ^ 4 + mu * (a ^ 12 + a ^ 6)) * x +
      (lamRoot * a + mu * a ^ 5) * x ^ 2 +
      (muRoot * a + mu * (a ^ 9 + a ^ 3)) * x ^ 4 +
      (lam * a + mu * a ^ 5) * x ^ 8
  map_zero' := by simp
  map_add' x y := by
    simp only [CharTwo.add_sq, fourth_add, add_eighth]
    ring

private theorem normalized_phase_diff (lam lamRoot mu muRoot a x : K) :
    normalizedPhase lam lamRoot mu muRoot (x + a) +
        normalizedPhase lam lamRoot mu muRoot x =
      normalizedPhase lam lamRoot mu muRoot a +
        derivativeLinearPart lam lamRoot mu muRoot a x +
        (mu * a * x ^ 12 + mu * a * x ^ 6 + mu * a ^ 4 * x ^ 3 +
          mu * (a ^ 8 + a ^ 2) * x ^ 5 + mu * a ^ 4 * x ^ 9) := by
  calc
    _ = lam * ((x + a) ^ 9 + x ^ 9) + lamRoot * ((x + a) ^ 3 + x ^ 3) +
        mu * ((x + a) ^ 13 + x ^ 13) + muRoot * ((x + a) ^ 5 + x ^ 5) +
        mu * ((x + a) ^ 7 + x ^ 7) := by
          unfold normalizedPhase
          ring
    _ = _ := by
      have h9 := diff_two_bits x a 8 (add_eighth x a)
      have h3 := diff_two_bits x a 2 (CharTwo.add_sq x a)
      have h13 := diff_three_bits x a 4 8 (fourth_add x a) (add_eighth x a)
      have h5 := diff_two_bits x a 4 (fourth_add x a)
      have h7 := diff_three_bits x a 2 4 (CharTwo.add_sq x a) (fourth_add x a)
      rw [h9, h3, h13, h5, h7]
      change _ = normalizedPhase lam lamRoot mu muRoot a +
        ((lam * a ^ 8 + lamRoot * a ^ 2 + muRoot * a ^ 4 + mu * (a ^ 12 + a ^ 6)) * x +
          (lamRoot * a + mu * a ^ 5) * x ^ 2 +
          (muRoot * a + mu * (a ^ 9 + a ^ 3)) * x ^ 4 +
          (lam * a + mu * a ^ 5) * x ^ 8) + _
      unfold normalizedPhase
      ring

/-- The trace of the additive derivative has the displayed constant and additive
parts, with quadratic degrees three, five, and nine. The coefficient of degree
nine is exactly `mu * a ^ 4`. -/
private theorem trace_add_diff_normal_form (τ : K →+ A) (hSquare : ∀ z : K, τ (z ^ 2) = τ z)
    {lam lamRoot mu muRoot a rootTwo rootFour : K}
    (hLam : lamRoot ^ 2 = lam) (hMu : muRoot ^ 2 = mu)
    (hTwo : rootTwo ^ 2 = mu * a) (hFour : rootFour ^ 4 = mu * a) (x : K) :
    τ (phasePolynomial lam mu (x + a) + phasePolynomial lam mu x) =
      τ (phasePolynomial lam mu a) +
        τ (derivativeLinearPart lam lamRoot mu muRoot a x) +
        τ ((rootFour + rootTwo + mu * a ^ 4) * x ^ 3 +
          mu * (a ^ 8 + a ^ 2) * x ^ 5 + (mu * a ^ 4) * x ^ 9) := by
  have h6 : τ (mu * a * x ^ 6) = τ (rootTwo * x ^ 3) := by
    rw [show x ^ 6 = (x ^ 3) ^ 2 from pow_mul x 3 2]
    exact trace_mul_sq τ hSquare hTwo (x ^ 3)
  have h12 : τ (mu * a * x ^ 12) = τ (rootFour * x ^ 3) := by
    rw [show x ^ 12 = (x ^ 3) ^ 4 from pow_mul x 3 4]
    exact trace_mul_fourth τ hSquare hFour (x ^ 3)
  calc
    _ = τ (normalizedPhase lam lamRoot mu muRoot (x + a) +
        normalizedPhase lam lamRoot mu muRoot x) := by
      simp only [map_add, trace_phase_normalized τ hSquare hLam hMu]
    _ = _ := by
      rw [normalized_phase_diff]
      simp only [add_mul, map_add, ← trace_phase_normalized τ hSquare hLam hMu, h12, h6]

end PhasePolynomial

end

section

set_option autoImplicit false

open scoped BigOperators

namespace BinaryCharacterSums

variable {K : Type*} [AddCommGroup K]

/-- Reindex each row of the square by translation, then exchange the two sums. -/
private theorem sum_sign_sq_eq_sum_translate [Fintype K] (s : K → ℤ) :
    (∑ x : K, s x) ^ 2 = ∑ a : K, ∑ x : K, s (x + a) * s x := by
  calc
    (∑ x : K, s x) ^ 2 = ∑ x : K, ∑ y : K, s x * s y := by
      rw [pow_two, Fintype.sum_mul_sum]
    _ = ∑ x : K, ∑ y : K, s y * s x := by simp only [mul_comm]
    _ = ∑ x : K, ∑ a : K, s (x + a) * s x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (Fintype.sum_equiv (Equiv.addLeft x)
        (fun a ↦ s (x + a) * s x) (fun y ↦ s y * s x) (fun _ ↦ rfl)).symm
    _ = _ := Finset.sum_comm

/-- The integer sign of a binary phase. -/
private def sign (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

@[simp] private theorem sign_zero : sign 0 = 1 := by simp [sign]

private theorem sign_add (u v : ZMod 2) : sign (u + v) = sign u * sign v := by
  fin_cases u <;> fin_cases v <;> decide

private theorem sign_le_one (u : ZMod 2) : sign u ≤ 1 := by
  unfold sign
  split <;> decide

/-- The square is a sum over binary phase derivatives. -/
private theorem sum_sign_sq_eq_sum_derivative [Fintype K] (q : K → ZMod 2) :
    (∑ x : K, sign (q x)) ^ 2 = ∑ a : K, ∑ x : K, sign (q (x + a) + q x) := by
  simpa only [sign_add] using (sum_sign_sq_eq_sum_translate fun x ↦ sign (q x))

/-- The polar form of a binary phase, including its constant term. -/
private def polar (q : K → ZMod 2) (x a : K) : ZMod 2 :=
  (q (x + a) + q x) + (q a + q 0)

private theorem derivative_eq_polar (q : K → ZMod 2) (x a : K) :
    q (x + a) + q x = (q a + q 0) + polar q x a := by
  unfold polar
  calc
    q (x + a) + q x = (q (x + a) + q x) + ((q a + q 0) + (q a + q 0)) := by
      rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by abel

/-- The directions for which the polar form vanishes identically. -/
private noncomputable def radical [Fintype K] (q : K → ZMod 2) : Finset K := by
  classical
  exact Finset.univ.filter (fun a ↦ ∀ x, polar q x a = 0)

@[simp] private theorem mem_radical [Fintype K] (q : K → ZMod 2) (a : K) :
    a ∈ radical q ↔ ∀ x, polar q x a = 0 := by
  classical
  simp [radical]

/-- Only radical directions contribute when the polar form is additive in its first variable. -/
private theorem sum_sign_sq_eq_sum_radical [Fintype K] (q : K → ZMod 2)
    (hPolar : ∀ x y a : K, polar q (x + y) a = polar q x a + polar q y a) :
    (∑ x : K, sign (q x)) ^ 2 =
      ∑ a ∈ radical q, sign (q a + q 0) * (Fintype.card K : ℤ) := by
  classical
  rw [sum_sign_sq_eq_sum_derivative, radical, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hFactor : (∑ x : K, sign (q (x + a) + q x)) =
      sign (q a + q 0) * ∑ x : K, sign (polar q x a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [derivative_eq_polar, sign_add]
  rw [hFactor]
  by_cases ha : ∀ x, polar q x a = 0
  · simp [ha]
  · obtain ⟨b, hb⟩ := not_forall.mp ha
    let ψ : AddChar K ℤ :=
      { toFun := fun x ↦ sign (polar q x a)
        map_zero_eq_one' := by
          simp [polar, CharTwo.add_self_eq_zero]
        map_add_eq_mul' := fun x y ↦ by rw [hPolar, sign_add] }
    have hψ : ψ ≠ 0 := by
      intro he
      have hvalue : ψ b = (0 : AddChar K ℤ) b := congrArg (fun χ : AddChar K ℤ ↦ χ b) he
      rw [AddChar.zero_apply] at hvalue
      change sign (polar q b a) = 1 at hvalue
      simp [sign, hb] at hvalue
    -- Mathlib's additive-character sum lemma cancels the sum by translation.
    have hzero : (∑ x : K, sign (polar q x a)) = 0 := by
      change (∑ x : K, ψ x) = 0
      exact AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
    rw [hzero, mul_zero, if_neg ha]

/-- The integer square of the phase sum is bounded by the group size times the radical size. -/
private theorem sum_sign_sq_le_card_mul_card_radical [Fintype K] (q : K → ZMod 2)
    (hPolar : ∀ x y a : K, polar q (x + y) a = polar q x a + polar q y a) :
    (∑ x : K, sign (q x)) ^ 2 ≤ (Fintype.card K : ℤ) * ((radical q).card : ℤ) := by
  rw [sum_sign_sq_eq_sum_radical q hPolar]
  calc
    (∑ a ∈ radical q, sign (q a + q 0) * (Fintype.card K : ℤ)) ≤
        ∑ _a ∈ radical q, (Fintype.card K : ℤ) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hCard : 0 ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg' _
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (sign_le_one (q a + q 0)) hCard
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end BinaryCharacterSums

end

section

namespace QuadraticRadical

open Polynomial

variable {K : Type*} [Field K]

/-- The coefficient of the trace pairing in the polar form. -/
private def polarCoeff (n : ℕ) (c₁ c₂ c₃ a : K) : K :=
  (c₁ * a ^ 2 + (c₁ * a) ^ (2 ^ (n - 1))) +
  (c₂ * a ^ 4 + (c₂ * a) ^ (2 ^ (n - 2))) +
  (c₃ * a ^ 8 + (c₃ * a) ^ (2 ^ (n - 3)))

/-- The polynomial representing the eighth power of the polar coefficient. -/
private noncomputable def radicalPolynomial (c₁ c₂ c₃ : K) : K[X] :=
  monomial 64 (c₃ ^ 8) +
    (monomial 32 (c₂ ^ 8) + monomial 16 (c₁ ^ 8) +
      monomial 4 (c₁ ^ 4) + monomial 2 (c₂ ^ 2) + monomial 1 c₃)

private theorem natDegree_radicalPolynomial {c₁ c₂ c₃ : K} (hc₃ : c₃ ≠ 0) :
    (radicalPolynomial c₁ c₂ c₃).natDegree = 64 := by
  unfold radicalPolynomial
  have hlead := natDegree_monomial_eq 64 (pow_ne_zero 8 hc₃)
  refine (natDegree_add_eq_left_of_natDegree_lt ?_).trans hlead
  rw [hlead]
  apply lt_of_le_of_lt _ (show 32 < 64 by decide)
  repeat' first
    | apply natDegree_add_le_of_degree_le
    | exact (natDegree_monomial_le _).trans (by decide)

variable [CharP K 2]

private theorem add_pow_two_pow (x y : K) (j : ℕ) :
    (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact add_pow_char_pow x y 2 j

private theorem pow_eight_after_pow {n j : ℕ}
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x) (hjn : j ≤ n) (hj : j ≤ 3) (t : K) :
    (t ^ (2 ^ (n - j))) ^ 8 = t ^ (2 ^ (3 - j)) := by
  calc
    (t ^ (2 ^ (n - j))) ^ 8 = t ^ (2 ^ ((n - j) + 3)) := by
      change (t ^ (2 ^ (n - j))) ^ (2 ^ 3) = _
      rw [pow_add, pow_mul]
    _ = t ^ (2 ^ (n + (3 - j))) := by
      rw [show n - j + 3 = n + (3 - j) by omega]
    _ = t ^ (2 ^ (3 - j)) := by
      rw [pow_add, pow_mul, hperiod t]

private theorem eval_radicalPolynomial {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x) (c₁ c₂ c₃ a : K) :
    (radicalPolynomial c₁ c₂ c₃).eval a = (polarCoeff n c₁ c₂ c₃ a) ^ 8 := by
  have hadd (x y : K) : (x + y) ^ 8 = x ^ 8 + y ^ 8 := add_pow_two_pow x y 3
  have h₁ (t : K) : (t ^ (2 ^ (n - 1))) ^ 8 = t ^ 4 :=
    pow_eight_after_pow (j := 1) hperiod (by omega) (by decide) t
  have h₂ (t : K) : (t ^ (2 ^ (n - 2))) ^ 8 = t ^ 2 :=
    pow_eight_after_pow (j := 2) hperiod (by omega) (by decide) t
  have h₃ (t : K) : (t ^ (2 ^ (n - 3))) ^ 8 = t :=
    (pow_eight_after_pow (j := 3) hperiod (by omega) (by decide) t).trans (pow_one t)
  simp only [radicalPolynomial, eval_add, eval_monomial, polarCoeff, hadd, h₁, h₂, h₃]
  simp only [mul_pow, ← pow_mul, pow_one]
  ac_rfl

private theorem isRoot_radicalPolynomial_iff {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x) (c₁ c₂ c₃ a : K) :
    (radicalPolynomial c₁ c₂ c₃).IsRoot a ↔ polarCoeff n c₁ c₂ c₃ a = 0 := by
  change (radicalPolynomial c₁ c₂ c₃).eval a = 0 ↔ _
  rw [eval_radicalPolynomial hn hperiod, pow_eq_zero_iff (by decide : (8 : ℕ) ≠ 0)]

/-- Any finite set on which the polar coefficient vanishes has at most 64 elements. -/
private theorem card_le_of_polarCoeff_eq_zero {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x) {c₁ c₂ c₃ : K} (hc₃ : c₃ ≠ 0)
    (s : Finset K) (hs : ∀ a ∈ s, polarCoeff n c₁ c₂ c₃ a = 0) :
    s.card ≤ 64 := by
  have hdeg := natDegree_radicalPolynomial (c₁ := c₁) (c₂ := c₂) hc₃
  have hne : radicalPolynomial c₁ c₂ c₃ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact (by decide : (0 : ℕ) ≠ 64) hdeg
  have hroots : s.val ⊆ (radicalPolynomial c₁ c₂ c₃).roots := by
    intro a ha
    exact (mem_roots hne).2 ((isRoot_radicalPolynomial_iff hn hperiod c₁ c₂ c₃ a).2 (hs a ha))
  exact (card_le_degree_of_subset_roots hroots).trans_eq hdeg

section Trace

variable {A : Type*} [AddCommMonoid A]

private theorem trace_mul_frobenius_pow {n j : ℕ} (hj : j ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ A) (hτ : ∀ x : K, τ (x ^ 2) = τ x) (b x : K) :
    τ (b * x ^ (2 ^ j)) = τ (x * b ^ (2 ^ (n - j))) := by
  have hinv (k : ℕ) (t : K) : τ (t ^ (2 ^ k)) = τ t := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ (2 : ℕ) k, pow_mul, hτ, ih]
  calc
    τ (b * x ^ (2 ^ j)) = τ ((b * x ^ (2 ^ j)) ^ (2 ^ (n - j))) :=
      (hinv (n - j) _).symm
    _ = τ (x * b ^ (2 ^ (n - j))) := by
      rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le hj, hperiod x, mul_comm]

private theorem polar_monomial {n j : ℕ} (hj : j ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ A) (hτ : ∀ x : K, τ (x ^ 2) = τ x) (c x a : K) :
    τ (c * (x + a) ^ (2 ^ j + 1)) + τ (c * x ^ (2 ^ j + 1)) +
        τ (c * a ^ (2 ^ j + 1)) =
      τ (x * (c * a ^ (2 ^ j) + (c * a) ^ (2 ^ (n - j)))) := by
  have hexpand :
      c * (x + a) ^ (2 ^ j + 1) + c * x ^ (2 ^ j + 1) + c * a ^ (2 ^ j + 1) =
        x * (c * a ^ (2 ^ j)) + (c * a) * x ^ (2 ^ j) := by
    simp only [pow_succ _ (2 ^ j), add_pow_two_pow]
    calc
      _ = x * (c * a ^ (2 ^ j)) + (c * a) * x ^ (2 ^ j) +
            (c * (x ^ (2 ^ j) * x) + c * (x ^ (2 ^ j) * x)) +
            (c * (a ^ (2 ^ j) * a) + c * (a ^ (2 ^ j) * a)) := by ring
      _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]
  rw [← map_add, ← map_add, hexpand, map_add,
    trace_mul_frobenius_pow hj hperiod τ hτ (c * a) x, ← map_add, ← mul_add]

/-- The cubic, quintic and ninth-power terms under the trace. -/
private def quadratic (τ : K →+ A) (c₁ c₂ c₃ x : K) : A :=
  τ (c₁ * x ^ 3 + c₂ * x ^ 5 + c₃ * x ^ 9)

private theorem polar_eq_trace_mul {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ A) (hτ : ∀ x : K, τ (x ^ 2) = τ x) (c₁ c₂ c₃ x a : K) :
    quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x + quadratic τ c₁ c₂ c₃ a =
      τ (x * polarCoeff n c₁ c₂ c₃ a) := by
  have h₁ := polar_monomial (j := 1) (by omega) hperiod τ hτ c₁ x a
  have h₂ := polar_monomial (j := 2) (by omega) hperiod τ hτ c₂ x a
  have h₃ := polar_monomial (j := 3) (by omega) hperiod τ hτ c₃ x a
  simp only [show (2 : ℕ) ^ 1 + 1 = 3 from rfl,
    show (2 : ℕ) ^ 2 + 1 = 5 from rfl, show (2 : ℕ) ^ 3 + 1 = 9 from rfl] at h₁ h₂ h₃
  simp only [show (2 : ℕ) ^ 1 = 2 from rfl, show (2 : ℕ) ^ 2 = 4 from rfl,
    show (2 : ℕ) ^ 3 = 8 from rfl] at h₁ h₂ h₃
  simp only [quadratic, map_add]
  calc
    _ = (τ (c₁ * (x + a) ^ 3) + τ (c₁ * x ^ 3) + τ (c₁ * a ^ 3)) +
        (τ (c₂ * (x + a) ^ 5) + τ (c₂ * x ^ 5) + τ (c₂ * a ^ 5)) +
        (τ (c₃ * (x + a) ^ 9) + τ (c₃ * x ^ 9) + τ (c₃ * a ^ 9)) := by ac_rfl
    _ = _ := by
      rw [h₁, h₂, h₃, ← map_add, ← map_add]
      simp only [polarCoeff, mul_add]

/-- A nonzero trace identifies the polar radical with the kernel of the coefficient. -/
private theorem mem_polar_radical_iff {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ A) (hτ : ∀ x : K, τ (x ^ 2) = τ x)
    (htrace : ∃ t : K, τ t ≠ 0) (c₁ c₂ c₃ a : K) :
    (∀ x : K, quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x +
      quadratic τ c₁ c₂ c₃ a = 0) ↔ polarCoeff n c₁ c₂ c₃ a = 0 := by
  simp only [polar_eq_trace_mul hn hperiod τ hτ]
  constructor
  · intro h
    by_contra hne
    obtain ⟨t, ht⟩ := htrace
    apply ht
    simpa only [div_mul_cancel₀ t hne] using h (t / polarCoeff n c₁ c₂ c₃ a)
  · intro ha x
    rw [ha, mul_zero, map_zero]

private theorem card_polar_radical_le {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ A) (hτ : ∀ x : K, τ (x ^ 2) = τ x)
    (htrace : ∃ t : K, τ t ≠ 0) {c₁ c₂ c₃ : K} (hc₃ : c₃ ≠ 0)
    (s : Finset K)
    (hs : ∀ a ∈ s, ∀ x : K, quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x +
      quadratic τ c₁ c₂ c₃ a = 0) :
    s.card ≤ 64 :=
  card_le_of_polarCoeff_eq_zero hn hperiod hc₃ s fun a ha =>
    (mem_polar_radical_iff hn hperiod τ hτ htrace c₁ c₂ c₃ a).1 (hs a ha)

end Trace

end QuadraticRadical

end

section

set_option autoImplicit false

open scoped BigOperators

namespace QuadraticSumBounds

open BinaryCharacterSums
open QuadraticRadical

section Quadratic

variable {K : Type*} [Field K]

/-- An additive map and a constant give the affine part of the binary phase. -/
private def quadraticPhase (τ ℓ : K →+ ZMod 2) (b : ZMod 2) (c₁ c₂ c₃ x : K) : ZMod 2 :=
  ℓ x + b + quadratic τ c₁ c₂ c₃ x

private theorem polar_quadraticPhase (τ ℓ : K →+ ZMod 2) (b : ZMod 2)
    (c₁ c₂ c₃ x a : K) :
    polar (quadraticPhase τ ℓ b c₁ c₂ c₃) x a =
      quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x +
        quadratic τ c₁ c₂ c₃ a := by
  have hzero : quadratic τ c₁ c₂ c₃ 0 = 0 := by simp [quadratic]
  calc
    _ = (quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x +
          quadratic τ c₁ c₂ c₃ a) +
        ((ℓ x + ℓ x) + (ℓ a + ℓ a) + (b + b) + (b + b)) := by
      simp only [polar, quadraticPhase, map_add, map_zero, hzero, zero_add, add_zero]
      abel
    _ = _ := by simp only [CharTwo.add_self_eq_zero, add_zero]

variable [CharP K 2] [Fintype K]

/-- The quadratic phase has an integer sign sum whose square is at most sixty-four
times the field cardinality. -/
private theorem sum_sign_sq_le_of_quadraticPhase {n : ℕ} (hn : 6 ≤ n)
    (hperiod : ∀ x : K, x ^ (2 ^ n) = x)
    (τ : K →+ ZMod 2) (hτ : ∀ x : K, τ (x ^ 2) = τ x)
    (htrace : ∃ t : K, τ t ≠ 0) (ℓ : K →+ ZMod 2) (b : ZMod 2)
    {c₁ c₂ c₃ : K} (hc₃ : c₃ ≠ 0) :
    (∑ x : K, sign (quadraticPhase τ ℓ b c₁ c₂ c₃ x)) ^ 2 ≤
      64 * (Fintype.card K : ℤ) := by
  let q := quadraticPhase τ ℓ b c₁ c₂ c₃
  change (∑ x : K, sign (q x)) ^ 2 ≤ 64 * (Fintype.card K : ℤ)
  have hPolarQuadratic (x a : K) :
      polar q x a = quadratic τ c₁ c₂ c₃ (x + a) + quadratic τ c₁ c₂ c₃ x +
        quadratic τ c₁ c₂ c₃ a :=
    polar_quadraticPhase τ ℓ b c₁ c₂ c₃ x a
  have hPolar (x y a : K) : polar q (x + y) a = polar q x a + polar q y a := by
    simp only [hPolarQuadratic, polar_eq_trace_mul hn hperiod τ hτ, add_mul, map_add]
  have hRadical : (radical q).card ≤ 64 := by
    apply card_polar_radical_le hn hperiod τ hτ htrace hc₃
    intro a ha x
    rw [← hPolarQuadratic]
    exact (mem_radical q a).mp ha x
  have hRadicalInt : ((radical q).card : ℤ) ≤ 64 := by exact_mod_cast hRadical
  have hCard : 0 ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg' _
  calc
    _ ≤ (Fintype.card K : ℤ) * ((radical q).card : ℤ) :=
      sum_sign_sq_le_card_mul_card_radical q hPolar
    _ ≤ (Fintype.card K : ℤ) * 64 := mul_le_mul_of_nonneg_left hRadicalInt hCard
    _ = _ := mul_comm _ _

end Quadratic

/-- Differencing bounds a binary phase when every nonzero derivative has the
quadratic sign-sum bound. Here `s` is the positive integer square root of the
group cardinality. -/
private theorem sum_sign_sq_le_of_derivative_bounds {K : Type*} [AddCommGroup K] [Fintype K]
    (q : K → ZMod 2) (s : ℤ) (hs : 1 ≤ s) (hsquare : s ^ 2 = (Fintype.card K : ℤ))
    (hDerivative : ∀ a : K, a ≠ 0 →
      (∑ x : K, sign (q (x + a) + q x)) ^ 2 ≤ 64 * (Fintype.card K : ℤ)) :
    (∑ x : K, sign (q x)) ^ 2 ≤ 9 * (Fintype.card K : ℤ) * s := by
  classical
  let D (a : K) : ℤ := ∑ x : K, sign (q (x + a) + q x)
  have hDzero : D 0 = (Fintype.card K : ℤ) := by
    simp [D, CharTwo.add_self_eq_zero]
  have hDle (a : K) (ha : a ≠ 0) : D a ≤ 8 * s := by
    have hsq : D a ^ 2 ≤ (8 * s) ^ 2 := calc
      D a ^ 2 ≤ 64 * (Fintype.card K : ℤ) := hDerivative a ha
      _ = (8 * s) ^ 2 := by rw [← hsquare]; ring
    by_contra! h
    have hpos : 0 < D a + 8 * s := by omega
    have hprod := mul_pos (sub_pos.mpr h) hpos
    nlinarith only [hsq, hprod]
  have hzero_mem : (0 : K) ∈ Finset.univ := Finset.mem_univ _
  have hcard : 0 ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg' _
  have hcard_erase :
      ((Finset.univ.erase (0 : K)).card : ℤ) = (Fintype.card K : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem hzero_mem, Finset.card_univ,
      Nat.cast_sub (Nat.succ_le_of_lt (Fintype.card_pos (α := K))), Nat.cast_one]
  calc
    (∑ x : K, sign (q x)) ^ 2 = ∑ a : K, D a := sum_sign_sq_eq_sum_derivative q
    _ = D 0 + ∑ a ∈ Finset.univ.erase (0 : K), D a :=
      (Finset.add_sum_erase Finset.univ D hzero_mem).symm
    _ ≤ (Fintype.card K : ℤ) + ∑ _a ∈ Finset.univ.erase (0 : K), 8 * s := by
      rw [hDzero]
      exact add_le_add_right
        (Finset.sum_le_sum fun a ha => hDle a (Finset.mem_erase.mp ha).1) _
    _ = (Fintype.card K : ℤ) + ((Fintype.card K : ℤ) - 1) * (8 * s) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
    _ ≤ (Fintype.card K : ℤ) * s + (Fintype.card K : ℤ) * (8 * s) := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by omega) (by omega))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hcard
    _ = _ := by ring

end QuadraticSumBounds

end

section

/-! The prime-field trace and its relation to the quartic sum in Q6.2. -/

set_option autoImplicit false

open scoped BigOperators
open PolynomialReduction (quarticTrace)

namespace FieldTraces

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The additive trace to the prime field. A characteristic-two field can
supply the algebra structure with `letI := ZMod.algebra K 2`. -/
private noncomputable def τ : K →+ ZMod 2 :=
  (Algebra.trace (ZMod 2) K).toAddMonoidHom

variable [Finite K]

/-- Squaring commutes with the trace and acts trivially on its target. -/
private theorem tau_sq (x : K) : τ (x ^ 2) = τ x := by
  let : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have traceSum (y : K) :
      algebraMap (ZMod 2) K (τ y) =
        ∑ i ∈ Finset.range (Module.finrank (ZMod 2) K), y ^ (2 ^ i) := by
    change algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K y) = _
    simpa only [Nat.card_zmod] using
      FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) K y
  apply (algebraMap (ZMod 2) K).injective
  calc
    algebraMap (ZMod 2) K (τ (x ^ 2)) =
        ∑ i ∈ Finset.range (Module.finrank (ZMod 2) K), (x ^ 2) ^ (2 ^ i) :=
      traceSum (x ^ 2)
    _ = frobenius K 2
        (∑ i ∈ Finset.range (Module.finrank (ZMod 2) K), x ^ (2 ^ i)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_pow (frobenius K 2) x (2 ^ i)).symm
    _ = algebraMap (ZMod 2) K (τ x) := by
      rw [← traceSum x, frobenius_def, ← map_pow, ZMod.pow_card]

/-- Each nonzero first argument of the trace pairing has a nonzero pairing. -/
private theorem tau_mul_nondegenerate {a : K} (ha : a ≠ 0) :
    ∃ x : K, τ (a * x) ≠ 0 := by
  have h := (traceForm_nondegenerate (ZMod 2) K).1 a
  simp_rw [Algebra.traceForm_apply] at h
  change ∃ x : K, Algebra.trace (ZMod 2) K (a * x) ≠ 0
  by_contra! hzero
  exact ha (h hzero)

section Quartic

variable (F : IntermediateField (ZMod 2) K) {e : ℕ}
  (hF : Nat.card F = 4) (hK : Nat.card K = 4 ^ e)

include hF hK in
private theorem quartic_finrank : Module.finrank F K = e := by
  apply Nat.pow_right_injective (a := 4) (by decide)
  calc
    4 ^ Module.finrank F K = Nat.card K := by
      rw [Module.natCard_eq_pow_finrank (K := F), hF]
    _ = 4 ^ e := hK

include hF hK in
/-- The relative trace to the four-element field is the bridge's quartic
sum after inclusion into the ambient field. -/
private theorem algebraMap_trace_eq_quarticTrace (x : K) :
    algebraMap F K (Algebra.trace F K x) = quarticTrace e x := by
  simpa only [quarticTrace, hF, quartic_finrank F hF hK] using
    FiniteField.algebraMap_trace_eq_sum_pow F K x

private theorem relativeTrace_mul (a : F) (x : K) :
    Algebra.trace F K ((a : K) * x) = a * Algebra.trace F K x := by
  simpa [Algebra.smul_def] using (Algebra.trace F K).map_smul a x

/-- Apply the prime-field trace on the intermediate field after taking the
relative trace. For a four-element field the relative trace is the quartic sum. -/
private theorem tau_mul_eq_quartic (a : F) (x : K) :
    τ ((a : K) * x) = τ (a * Algebra.trace F K x) := by
  change Algebra.trace (ZMod 2) K ((a : K) * x) =
    Algebra.trace (ZMod 2) F (a * Algebra.trace F K x)
  rw [← Algebra.trace_trace (S := F), relativeTrace_mul F]

end Quartic

end FieldTraces

end

section

namespace QuarticSubfield

/-- A finite extension of `ZMod 2` of cardinality `4^e` contains a four-element field. -/
private theorem exists_four_element_intermediateField
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {e : ℕ} (hcard : Nat.card K = 4 ^ e) :
    ∃ F : IntermediateField (ZMod 2) K, Nat.card F = 4 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : (2 : ℕ) ^ Module.finrank (ZMod 2) K = 2 ^ (2 * e) := calc
    (2 : ℕ) ^ Module.finrank (ZMod 2) K = Nat.card K :=
      FiniteField.pow_finrank_eq_natCard 2 K
    _ = 4 ^ e := hcard
    _ = 2 ^ (2 * e) := (pow_mul (2 : ℕ) 2 e).symm
  have hfinrank : Module.finrank (ZMod 2) K = 2 * e :=
    Nat.pow_right_injective (a := 2) le_rfl hpow
  have hdvd : Module.finrank (ZMod 2) (GaloisField 2 2) ∣ Module.finrank (ZMod 2) K := by
    rw [GaloisField.finrank 2 (n := 2) (by decide), hfinrank]
    exact ⟨e, rfl⟩
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  refine ⟨f.fieldRange, ?_⟩
  calc
    Nat.card f.fieldRange = Nat.card (GaloisField 2 2) :=
      Nat.card_congr f.equivFieldRange.toEquiv.symm
    _ = 4 := GaloisField.card 2 2 (by decide)

end QuarticSubfield

end

section

set_option autoImplicit false

open scoped BigOperators

namespace CharacterSumFiberCount

variable {A K : Type*} [Field A] [Fintype A] [Fintype K]

/-- The integer character sum of a linear combination of the two trace outputs. -/
private def characterSum (χ : AddChar A ℤ) (U V : K → A) (lam mu : A) : ℤ :=
  ∑ x : K, χ (lam * U x + mu * V x)

/-- The simultaneous fiber of two maps on a finite domain. -/
private noncomputable def fiber (U V : K → A) (a b : A) : Finset K := by
  classical
  exact Finset.univ.filter (fun x ↦ U x = a ∧ V x = b)

open Classical in
/-- Orthogonality for the characters indexed by the four field elements. -/
private theorem sum_character_eq_indicator (χ : AddChar A ℤ) (hχ : χ ≠ 0)
    (hCard : Fintype.card A = 4) (u : A) :
    (∑ lam : A, χ (lam * u)) = if u = 0 then 4 else 0 := by
  by_cases hu : u = 0
  · simp [hu, hCard]
  · rw [if_neg hu]
    have hShift : χ.mulShift u ≠ 0 := by
      intro h
      apply hχ
      exact (χ.mulShift_unit_eq_one_iff (isUnit_iff_ne_zero.mpr hu)).mp h
    simpa only [AddChar.mulShift_apply, mul_comm] using
      (AddChar.sum_eq_zero_iff_ne_zero.mpr hShift)

/-- Expanding the product of the two orthogonality identities counts the simultaneous fiber. -/
private theorem sixteen_mul_card_fiber (χ : AddChar A ℤ) (hχ : χ ≠ 0)
    (hCard : Fintype.card A = 4) (U V : K → A) (a b : A) :
    16 * ((fiber U V a b).card : ℤ) =
      ∑ lam : A, ∑ mu : A, χ (-(lam * a + mu * b)) * characterSum χ U V lam mu := by
  classical
  calc
    _ = ∑ _x ∈ fiber U V a b, (16 : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ x : K, (if U x = a then (4 : ℤ) else 0) *
        (if V x = b then 4 else 0) := by
      rw [fiber, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hU : U x = a <;> by_cases hV : V x = b <;> simp [hU, hV]
    _ = ∑ x : K, (∑ lam : A, χ (lam * (U x - a))) *
        (∑ mu : A, χ (mu * (V x - b))) := by
      simp only [sum_character_eq_indicator χ hχ hCard, sub_eq_zero]
    _ = ∑ x : K, ∑ lam : A, ∑ mu : A,
        χ (-(lam * a + mu * b)) * χ (lam * U x + mu * V x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun mu _ ↦ ?_
      rw [← χ.map_add_eq_mul, ← χ.map_add_eq_mul]
      exact congrArg (fun t : A ↦ χ t) (by ring)
    _ = ∑ lam : A, ∑ x : K, ∑ mu : A,
        χ (-(lam * a + mu * b)) * χ (lam * U x + mu * V x) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mu _ ↦ ?_
      rw [characterSum, Finset.mul_sum]

private theorem sum_ge_zero_add_three_mul (hCard : Fintype.card A = 4)
    (f : A → ℤ) (c : ℤ) (h : ∀ i : A, i ≠ 0 → c ≤ f i) :
    f 0 + 3 * c ≤ ∑ i : A, f i := by
  classical
  have hMem : (0 : A) ∈ Finset.univ := Finset.mem_univ _
  have hMissing : (0 : A) ∉ (Finset.univ : Finset A).erase 0 := by simp
  have hErase : ((Finset.univ : Finset A).erase 0).card = 3 := by
    rw [Finset.card_erase_of_mem hMem, Finset.card_univ, hCard]
  have hConst : (∑ _i ∈ (Finset.univ : Finset A).erase 0, c) = 3 * c := by
    rw [Finset.sum_const, nsmul_eq_mul, hErase] <;> norm_num
  have hSum : (∑ _i ∈ (Finset.univ : Finset A).erase 0, c) ≤
      ∑ i ∈ (Finset.univ : Finset A).erase 0, f i :=
    Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_erase.mp hi).1
  have hTotal : (∑ i : A, f i) =
      f 0 + ∑ i ∈ (Finset.univ : Finset A).erase 0, f i := by
    conv_lhs => rw [← Finset.insert_erase hMem]
    exact Finset.sum_insert hMissing
  rw [← hConst, hTotal]
  exact add_le_add_right hSum (f 0)

section Positive

variable [CharP A 2]

private theorem character_sq (χ : AddChar A ℤ) (u : A) : χ u ^ 2 = 1 := by
  rw [pow_two, ← χ.map_add_eq_mul, CharTwo.add_self_eq_zero, χ.map_zero_eq_one]

/-- The two squared character bounds imply that the count is at least `Q / 640`
in the sense of the integer inequality `Q ≤ 640 * N`. -/
private theorem card_le_scaled_fiber (χ : AddChar A ℤ) (hχ : χ ≠ 0)
    (hCardA : Fintype.card A = 4) (U V : K → A) (a b : A)
    {e : ℕ} (he : 11 ≤ e)
    (hCardK : (Fintype.card K : ℤ) = ((2 : ℤ) ^ e) ^ 2)
    (hMuZero : ∀ lam : A, lam ≠ 0 →
      characterSum χ U V lam 0 ^ 2 ≤ 64 * (Fintype.card K : ℤ))
    (hMuNonzero : ∀ lam mu : A, mu ≠ 0 →
      characterSum χ U V lam mu ^ 2 ≤ 9 * (Fintype.card K : ℤ) * (2 : ℤ) ^ e) :
    (Fintype.card K : ℤ) ≤ 640 * ((fiber U V a b).card : ℤ) := by
  let Q : ℤ := Fintype.card K
  let s : ℤ := (2 : ℤ) ^ e
  have hQ : Q = s ^ 2 := hCardK
  have hs : 2048 ≤ s := by
    calc
      (2048 : ℤ) = (2 : ℤ) ^ 11 := by norm_num
      _ ≤ s := pow_le_pow_right₀ (by norm_num) he
  have hs0 : 0 ≤ s := by omega
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact sq_nonneg _
  have hScale : 1600 * s ≤ Q := by
    rw [hQ, pow_two]
    exact mul_le_mul_of_nonneg_right (by omega : (1600 : ℤ) ≤ s) hs0
  let weighted (lam mu : A) : ℤ :=
    χ (-(lam * a + mu * b)) * characterSum χ U V lam mu
  let term (lam mu : A) : ℤ := 40 * weighted lam mu
  have hSquare (lam mu : A) : weighted lam mu ^ 2 = characterSum χ U V lam mu ^ 2 := by
    dsimp only [weighted]
    rw [mul_pow, character_sq, one_mul]
  have hOrigin : term 0 0 = 40 * Q := by
    simp [term, weighted, characterSum, Q]
  have hZero (lam : A) (hlam : lam ≠ 0) : -Q ≤ term lam 0 := by
    have hSq : weighted lam 0 ^ 2 ≤ (8 * s) ^ 2 := by
      calc
        weighted lam 0 ^ 2 = characterSum χ U V lam 0 ^ 2 := hSquare lam 0
        _ ≤ 64 * Q := hMuZero lam hlam
        _ = (8 * s) ^ 2 := by rw [hQ]; ring
    have hlo := (abs_le_of_sq_le_sq' hSq (by omega : 0 ≤ 8 * s)).1
    change -Q ≤ 40 * weighted lam 0
    omega
  have hNonzero (lam mu : A) (hmu : mu ≠ 0) : -(3 * Q) ≤ term lam mu := by
    have hSq : term lam mu ^ 2 ≤ (3 * Q) ^ 2 := by
      calc
        term lam mu ^ 2 = 1600 * (characterSum χ U V lam mu ^ 2) := by
          change (40 * weighted lam mu) ^ 2 = _
          rw [mul_pow, hSquare]
          norm_num
        _ ≤ 1600 * (9 * Q * s) :=
          mul_le_mul_of_nonneg_left (hMuNonzero lam mu hmu) (by norm_num)
        _ = (9 * Q) * (1600 * s) := by ring
        _ ≤ (9 * Q) * Q := mul_le_mul_of_nonneg_left hScale (by omega)
        _ = (3 * Q) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hSq (by omega : 0 ≤ 3 * Q)).1
  let row (lam : A) : ℤ := ∑ mu : A, term lam mu
  have hRow (lam : A) : term lam 0 + 3 * (-(3 * Q)) ≤ row lam :=
    sum_ge_zero_add_three_mul hCardA (term lam) (-(3 * Q)) (hNonzero lam)
  have hRowOrigin : 31 * Q ≤ row 0 := by
    have h := hRow 0
    rw [hOrigin] at h
    omega
  have hRowOther (lam : A) (hlam : lam ≠ 0) : -(10 * Q) ≤ row lam := by
    have h := hRow lam
    have h₀ := hZero lam hlam
    omega
  have hRows := sum_ge_zero_add_three_mul hCardA row (-(10 * Q)) hRowOther
  have hFourier : Q ≤ 40 * (∑ lam : A, ∑ mu : A,
      χ (-(lam * a + mu * b)) * characterSum χ U V lam mu) := by
    have hSum : Q ≤ ∑ lam : A, row lam := by omega
    simpa only [row, term, weighted, Finset.mul_sum] using hSum
  rw [← sixteen_mul_card_fiber χ hχ hCardA U V a b] at hFourier
  omega

/-- For Question 6.2 instantiate `U x = T (x^9 + x^6)` and
`V x = T (x^13 + x^10 + x^7)` with the relative trace `T`. -/
private theorem exists_trace_fiber (χ : AddChar A ℤ) (hχ : χ ≠ 0)
    (hCardA : Fintype.card A = 4) (U V : K → A)
    {e : ℕ} (he : 11 ≤ e)
    (hCardK : (Fintype.card K : ℤ) = ((2 : ℤ) ^ e) ^ 2)
    (hMuZero : ∀ lam : A, lam ≠ 0 →
      characterSum χ U V lam 0 ^ 2 ≤ 64 * (Fintype.card K : ℤ))
    (hMuNonzero : ∀ lam mu : A, mu ≠ 0 →
      characterSum χ U V lam mu ^ 2 ≤ 9 * (Fintype.card K : ℤ) * (2 : ℤ) ^ e) :
    ∃ x : K, U x = 1 ∧ V x = 0 := by
  classical
  have hLower := card_le_scaled_fiber χ hχ hCardA U V 1 0 he hCardK hMuZero hMuNonzero
  have hQ : 0 < (Fintype.card K : ℤ) := by
    rw [hCardK]
    exact pow_pos (pow_pos (by norm_num) e) 2
  have hPos : 0 < (fiber U V 1 0).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hPos
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

end Positive

end CharacterSumFiberCount

end

section

/-! Integer sign-sum bounds for the prime-field trace phase in Q6.2. -/

set_option autoImplicit false

open scoped BigOperators

namespace PhaseSumBounds

open PhasePolynomial
open QuadraticSumBounds
open QuadraticRadical (quadratic)
open BinaryCharacterSums (sign)
open FieldTraces (τ tau_sq tau_mul_nondegenerate)

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]

private local instance : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2

/-- The integer sum of the signs of the prime-field traces of the phase polynomial. -/
private noncomputable def traceSignSum (lam mu : K) : ℤ :=
  ∑ x : K, sign (τ (phasePolynomial lam mu x))

private theorem sum_sign_sq_le_quadratic {e : ℕ} (hcard : Fintype.card K = 4 ^ e)
    (ℓ : K →+ ZMod 2) (b : ZMod 2) {c₁ c₂ c₃ : K} (hc₃ : c₃ ≠ 0) :
    (∑ x : K, sign (quadraticPhase τ ℓ b c₁ c₂ c₃ x)) ^ 2 ≤
      64 * (Fintype.card K : ℤ) := by
  by_cases he : 3 ≤ e
  · have hperiod (x : K) : x ^ (2 ^ (2 * e)) = x := by
      rw [show (2 : ℕ) ^ (2 * e) = 4 ^ e from pow_mul (2 : ℕ) 2 e, ← hcard]
      exact FiniteField.pow_card x
    have htrace : ∃ x : K, τ x ≠ 0 := by
      simpa only [one_mul] using
        (tau_mul_nondegenerate (a := (1 : K)) one_ne_zero)
    exact sum_sign_sq_le_of_quadraticPhase (by omega) hperiod τ tau_sq htrace ℓ b hc₃
  · have hcardBound : Fintype.card K ≤ 64 := by
      rw [hcard]
      have heCases : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases heCases with rfl | rfl | rfl <;> decide
    have hcardBoundInt : (Fintype.card K : ℤ) ≤ 64 := by exact_mod_cast hcardBound
    let f (x : K) := sign (quadraticPhase τ ℓ b c₁ c₂ c₃ x)
    have hAbs : |∑ x : K, f x| ≤ (Fintype.card K : ℤ) := by
      calc
        _ ≤ ∑ x : K, |f x| := Finset.abs_sum_le_sum_abs f Finset.univ
        _ = ∑ _x : K, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [f, sign]
          split <;> decide
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hnonneg : 0 ≤ (Fintype.card K : ℤ) := Nat.cast_nonneg' _
    change (∑ x : K, f x) ^ 2 ≤ 64 * (Fintype.card K : ℤ)
    calc
      _ ≤ (Fintype.card K : ℤ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hnonneg])
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hcardBoundInt hnonneg

/-- With zero `mu`, trace invariance under squaring gives a quadratic phase. -/
private theorem traceSignSum_sq_le_of_mu_zero {e : ℕ} (hcard : Fintype.card K = 4 ^ e)
    {lam : K} (hLamNe : lam ≠ 0) :
    traceSignSum lam 0 ^ 2 ≤ 64 * (Fintype.card K : ℤ) := by
  obtain ⟨lamRoot, hLam⟩ := surjective_frobenius K 2 lam
  change lamRoot ^ 2 = lam at hLam
  have hPhase (x : K) :
      τ (phasePolynomial lam 0 x) = quadraticPhase τ (0 : K →+ ZMod 2) 0 lamRoot 0 lam x := by
    simpa only [phasePolynomial, quadraticPhase, quadratic, AddMonoidHom.zero_apply,
      zero_mul, zero_add, add_zero] using
      (trace_p_normal_form (τ : K →+ ZMod 2) tau_sq hLam x)
  unfold traceSignSum
  simp only [hPhase]
  exact sum_sign_sq_le_quadratic hcard 0 0 hLamNe

/-- With nonzero `mu`, each nonzero direction has a quadratic derivative with
nonzero degree-nine coefficient. -/
private theorem traceSignSum_sq_le_of_mu_ne_zero {e : ℕ} (hcard : Fintype.card K = 4 ^ e)
    (lam : K) {mu : K} (hMuNe : mu ≠ 0) :
    traceSignSum lam mu ^ 2 ≤ 9 * (Fintype.card K : ℤ) * 2 ^ e := by
  obtain ⟨lamRoot, hLam⟩ := surjective_frobenius K 2 lam
  obtain ⟨muRoot, hMu⟩ := surjective_frobenius K 2 mu
  change lamRoot ^ 2 = lam at hLam
  change muRoot ^ 2 = mu at hMu
  have hs : 1 ≤ (2 : ℤ) ^ e := by
    have hpos : 0 < (2 : ℤ) ^ e := pow_pos (by decide) _
    omega
  have hsquare : ((2 : ℤ) ^ e) ^ 2 = (Fintype.card K : ℤ) := by
    have hNat : ((2 : ℕ) ^ e) ^ 2 = Fintype.card K := calc
      _ = (2 : ℕ) ^ (e * 2) := by rw [pow_mul]
      _ = (2 : ℕ) ^ (2 * e) := by rw [Nat.mul_comm e 2]
      _ = _ := (pow_mul (2 : ℕ) 2 e).trans hcard.symm
    exact_mod_cast hNat
  unfold traceSignSum
  refine sum_sign_sq_le_of_derivative_bounds
    (fun x : K => τ (phasePolynomial lam mu x)) (2 ^ e) hs hsquare ?_
  intro a ha
  obtain ⟨rootTwo, hTwo⟩ := surjective_frobenius K 2 (mu * a)
  obtain ⟨rootFour, hFour⟩ := (bijective_iterateFrobenius K 2 2).surjective (mu * a)
  change rootTwo ^ 2 = mu * a at hTwo
  change rootFour ^ 4 = mu * a at hFour
  let ℓ := τ.comp (derivativeLinearPart lam lamRoot mu muRoot a)
  have hPhase (x : K) :
      τ (phasePolynomial lam mu (x + a)) + τ (phasePolynomial lam mu x) =
        quadraticPhase τ ℓ (τ (phasePolynomial lam mu a))
          (rootFour + rootTwo + mu * a ^ 4) (mu * (a ^ 8 + a ^ 2)) (mu * a ^ 4) x := by
    rw [← map_add, trace_add_diff_normal_form (τ : K →+ ZMod 2) tau_sq hLam hMu hTwo hFour]
    simp only [quadraticPhase, ℓ, AddMonoidHom.comp_apply, quadratic]
    simp only [add_assoc, add_left_comm, add_comm]
  simp only [hPhase]
  exact sum_sign_sq_le_quadratic hcard ℓ (τ (phasePolynomial lam mu a))
    (mul_ne_zero hMuNe (pow_ne_zero 4 ha))

end PhaseSumBounds

end

section

set_option autoImplicit false

open scoped BigOperators

namespace QuarticTraceFiber

open PolynomialReduction (quarticTrace)
open QuarticSubfield (exists_four_element_intermediateField)
open FieldTraces
  (τ tau_mul_nondegenerate tau_mul_eq_quartic algebraMap_trace_eq_quarticTrace)
open PhasePolynomial (phasePolynomial)
open BinaryCharacterSums (sign sign_add sign_zero)
open CharacterSumFiberCount (characterSum exists_trace_fiber)

/-- The two ambient prime-trace sign-sum bounds give a point with quartic
trace outputs `(1, 0)`. -/
private theorem exists_quartic_trace_fiber
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {e : ℕ} (he : 11 ≤ e) (hcard : Fintype.card K = 4 ^ e)
    (hMuZero : ∀ lam : K, lam ≠ 0 →
      (∑ x : K, sign (τ (phasePolynomial lam 0 x))) ^ 2 ≤
        64 * (Fintype.card K : ℤ))
    (hMuNonzero : ∀ lam mu : K, mu ≠ 0 →
      (∑ x : K, sign (τ (phasePolynomial lam mu x))) ^ 2 ≤
        9 * (Fintype.card K : ℤ) * (2 : ℤ) ^ e) :
    ∃ b : K, quarticTrace e (b ^ 9 + b ^ 6) = 1 ∧
      quarticTrace e (b ^ 13 + b ^ 10 + b ^ 7) = 0 := by
  classical
  have hK : Nat.card K = 4 ^ e := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  obtain ⟨F, hF⟩ := exists_four_element_intermediateField hK
  letI : Fintype F := Fintype.ofFinite F
  letI : CharP F 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hCardF : Fintype.card F = 4 := by
    simpa only [Nat.card_eq_fintype_card] using hF
  have hCardK : (Fintype.card K : ℤ) = ((2 : ℤ) ^ e) ^ 2 := by
    calc
      (Fintype.card K : ℤ) = (4 : ℤ) ^ e := by
        rw [hcard, Nat.cast_pow] <;> norm_num
      _ = ((2 : ℤ) ^ e) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm e 2, pow_mul] <;> norm_num
  let χ : AddChar F ℤ :=
    { toFun := fun a ↦ sign (τ a)
      map_zero_eq_one' := by rw [map_zero, sign_zero]
      map_add_eq_mul' := fun a b ↦ by rw [map_add, sign_add] }
  have hχ : χ ≠ 0 := by
    obtain ⟨a, ha⟩ := tau_mul_nondegenerate (K := F) (a := 1) one_ne_zero
    rw [one_mul] at ha
    intro h
    have hvalue : χ a = (0 : AddChar F ℤ) a :=
      congrArg (fun ψ : AddChar F ℤ ↦ ψ a) h
    rw [AddChar.zero_apply] at hvalue
    change sign (τ a) = 1 at hvalue
    simp [sign, ha] at hvalue
  let U (x : K) : F := Algebra.trace F K (x ^ 9 + x ^ 6)
  let V (x : K) : F := Algebra.trace F K (x ^ 13 + x ^ 10 + x ^ 7)
  have hSum (lam mu : F) :
      characterSum χ U V lam mu =
        ∑ x : K, sign (τ (phasePolynomial (lam : K) (mu : K) x)) := by
    unfold characterSum
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change sign (τ (lam * U x + mu * V x)) =
      sign (τ (phasePolynomial (lam : K) (mu : K) x))
    simp only [U, V, phasePolynomial, map_add, tau_mul_eq_quartic F]
  have coe_ne_zero {a : F} (ha : a ≠ 0) : (a : K) ≠ 0 := by
    intro h
    apply ha
    apply (algebraMap F K).injective
    simpa only [IntermediateField.algebraMap_apply, IntermediateField.coe_zero] using h
  have hZero (lam : F) (hlam : lam ≠ 0) :
      characterSum χ U V lam 0 ^ 2 ≤ 64 * (Fintype.card K : ℤ) := by
    simpa only [hSum, IntermediateField.coe_zero] using
      hMuZero (lam : K) (coe_ne_zero hlam)
  have hNonzero (lam mu : F) (hmu : mu ≠ 0) :
      characterSum χ U V lam mu ^ 2 ≤ 9 * (Fintype.card K : ℤ) * (2 : ℤ) ^ e := by
    simpa only [hSum] using hMuNonzero (lam : K) (mu : K) (coe_ne_zero hmu)
  obtain ⟨b, hbU, hbV⟩ :=
    exists_trace_fiber χ hχ hCardF U V he hCardK hZero hNonzero
  refine ⟨b, ?_, ?_⟩
  · calc
      quarticTrace e (b ^ 9 + b ^ 6) = algebraMap F K (U b) :=
        (algebraMap_trace_eq_quarticTrace F hF hK _).symm
      _ = 1 := by rw [hbU, map_one]
  · calc
      quarticTrace e (b ^ 13 + b ^ 10 + b ^ 7) = algebraMap F K (V b) :=
        (algebraMap_trace_eq_quarticTrace F hF hK _).symm
      _ = 0 := by rw [hbV, map_zero]

end QuarticTraceFiber

end

section

set_option autoImplicit false

open PolynomialReduction
open SmallDegrees
open PhaseSumBounds
open TraceZeroCollision (reducedMap exists_trace_zero_collision)
open QuarticTraceFiber (exists_quartic_trace_fiber)
open QuarticTraceSum (partialTrace)

variable {K : Type*} [Field K] [Fintype K]

private theorem displayed_collision_of_odd_ge_eleven {e : ℕ}
    (he : 11 ≤ e) (hOdd : Odd e) (hcard : Fintype.card K = 4 ^ e) :
    ∃ a c : K, a ≠ c ∧
      (displayedPolynomial K e).eval a = (displayedPolynomial K e).eval c := by
  have hEvenCard : Fintype.card K % 2 = 0 := by
    rw [hcard, Nat.pow_mod]
    simp [show e ≠ 0 by omega]
  letI : CharP K 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr hEvenCard)
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hPeriod (x : K) : x ^ (4 ^ e) = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  obtain ⟨b, hbP, hbR⟩ := exists_quartic_trace_fiber he hcard
    (fun lam hlam => traceSignSum_sq_le_of_mu_zero hcard (lam := lam) hlam)
    (fun lam mu hmu => traceSignSum_sq_le_of_mu_ne_zero hcard lam (mu := mu) hmu)
  have hP : partialTrace e (b ^ 9 + b ^ 6) = 1 := hbP
  have hR : partialTrace e (b ^ 13 + b ^ 10 + b ^ 7) = 0 := hbR
  obtain ⟨y, hy⟩ := FourthPowerEquation.hRoot hOdd hPeriod b hP
  obtain ⟨x, z, hxz, _, _, hReduced⟩ :=
    exists_trace_zero_collision hPeriod b hP hR ⟨y, hy⟩
  let frob := iterateFrobenius K 2 (2 * (e - 2))
  have hBij : Function.Bijective frob :=
    Finite.injective_iff_bijective.mp frob.injective
  have hEval (t : K) : (displayedPolynomial K e).eval t = reducedMap e (frob t) := by
    have hPow : frob t = t ^ (4 ^ (e - 2)) :=
      congrArg (fun n : ℕ => t ^ n) (pow_mul (2 : ℕ) 2 (e - 2))
    rw [hPow]
    exact eval_displayedPolynomial (by omega) hcard t
  obtain ⟨a, ha⟩ := hBij.surjective x
  obtain ⟨c, hc⟩ := hBij.surjective z
  refine ⟨a, c, ?_, ?_⟩
  · intro hac
    exact hxz (ha.symm.trans ((congrArg (fun t : K => frob t) hac).trans hc))
  · rw [hEval a, hEval c, ha, hc]
    exact hReduced

/-- Over any field of order `4 ^ e` with `2 < e`, the displayed
Fernando–Kousik Question 6.2 polynomial permutes the field exactly at `e = 3`. -/
theorem displayed_bijective_iff {e : ℕ} (he : 2 < e)
    (hcard : Fintype.card K = 4 ^ e) :
    Function.Bijective (displayedPolynomial K e).eval ↔ e = 3 := by
  constructor
  · intro hBij
    by_contra hThree
    have noCollision :
        ¬ ∃ x z : K, x ≠ z ∧
          (displayedPolynomial K e).eval x = (displayedPolynomial K e).eval z := by
      rintro ⟨x, z, hne, heq⟩
      exact hne (hBij.injective heq)
    apply noCollision
    rcases Nat.even_or_odd e with hEven | hOdd
    · exact ⟨0, 1, zero_ne_one, eval_zero_eq_eval_one_of_even he hcard hEven⟩
    · by_cases hLarge : 11 ≤ e
      · exact displayed_collision_of_odd_ge_eleven hLarge hOdd hcard
      · have hSmall : e = 5 ∨ e = 7 ∨ e = 9 := by
          obtain ⟨n, hn⟩ := hOdd
          omega
        rcases hSmall with rfl | rfl | rfl
        · exact displayed_collision_five hcard
        · exact displayed_collision_seven hcard
        · exact displayed_collision_nine hcard
  · intro hThree
    subst e
    exact displayed_bijective_three hcard

end

end D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree
