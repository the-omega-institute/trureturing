/- GID: D5/S3/Arith/FiniteFields/QuarticTraceDegreeThree
   generality: G
   mirror-B: D5/B/S3/Arith/FiniteFields/QuarticTraceDegreeThree
   mirror-E: none(waiver:symbolic-finite-field-theorem)
   anchors: [mathlib/module/Mathlib.FieldTheory.Finite.Basic, mathlib/module/Mathlib.FieldTheory.Finite.Trace, mathlib/module/Mathlib.FieldTheory.Finite.GaloisField]
   utility: none
   digest: The displayed quartic-trace polynomial permutes a field of order 4^e with e > 2 exactly at e = 3. -/

import D5.S3.Arith.FiniteFields.QuarticTraceCollision
import D5.S3.Geometry.FiniteGeometry.HegerNagy.BinaryCertificates

/-!
# The quartic-trace polynomial of Fernando–Kousik Question 6.2

The displayed polynomial in arXiv:2606.01037v1, Question 6.2, is evaluated
over a field of order `4 ^ e`.
-/

namespace D5.S3.Arith.FiniteFields.QuarticTraceDegreeThree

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

open PolynomialReduction
open SmallDegrees
open D5.S3.Arith.FiniteFields.QuarticTraceCollision (reduced_collision_of_odd_ge_eleven)

variable {K : Type*} [Field K] [Fintype K]

private theorem displayed_collision_of_odd_ge_eleven {e : ℕ}
    (he : 11 ≤ e) (hOdd : Odd e) (hcard : Fintype.card K = 4 ^ e) :
    ∃ a c : K, a ≠ c ∧
      (displayedPolynomial K e).eval a = (displayedPolynomial K e).eval c := by
  have hEvenCard : Fintype.card K % 2 = 0 := by
    rw [hcard, Nat.pow_mod]
    simp [show e ≠ 0 by omega]
  letI : CharP K 2 := ringChar.of_eq (FiniteField.even_card_iff_char_two.mpr hEvenCard)
  obtain ⟨x, z, hxz, hReduced⟩ := reduced_collision_of_odd_ge_eleven he hOdd hcard
  let frob := iterateFrobenius K 2 (2 * (e - 2))
  have hBij : Function.Bijective frob :=
    Finite.injective_iff_bijective.mp frob.injective
  have hEval (t : K) : (displayedPolynomial K e).eval t = reduced e (frob t) := by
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
