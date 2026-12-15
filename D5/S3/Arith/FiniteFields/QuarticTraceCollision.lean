/- GID: D5/S3/Arith/FiniteFields/QuarticTraceCollision
   generality: G
   mirror-B: none(waiver:covered-by-quartic-trace-degree-three-blueprint)
   mirror-E: none(waiver:symbolic-finite-field-theorem)
   anchors: [mathlib/module/Mathlib.FieldTheory.Finite.Basic, mathlib/module/Mathlib.FieldTheory.Finite.Trace, mathlib/module/Mathlib.FieldTheory.Finite.GaloisField]
   utility: none
   digest: The reduced quartic-trace map has a collision in odd degrees at least eleven. -/

import D5.S3.Arith.FiniteFields.QuarticTracePhase
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Ring.Parity
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.LinearCombination

/-! # Collisions for the reduced quartic-trace map in large odd degrees -/

namespace D5.S3.Arith.FiniteFields.QuarticTraceCollision

section

open scoped BigOperators

namespace QuarticTraceSum

variable {K : Type*} [Field K] [CharP K 2]

private theorem fourth_add (x y : K) : (x + y) ^ 4 = x ^ 4 + y ^ 4 :=
  add_pow_char_pow x y 2 2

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

set_option autoImplicit false

open scoped BigOperators
open QuarticTraceSum (partialTrace)

namespace FieldTraces

variable {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [Finite K]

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
/-- The relative trace to the four-element field is the quartic trace
sum after inclusion into the ambient field. -/
private theorem algebraMap_trace_eq_quarticTrace (x : K) :
    algebraMap F K (Algebra.trace F K x) = partialTrace e x := by
  change algebraMap F K (Algebra.trace F K x) = ∑ i ∈ Finset.range e, x ^ (4 ^ i)
  simpa only [hF, quartic_finrank F hF hK] using
    FiniteField.algebraMap_trace_eq_sum_pow F K x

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

set_option autoImplicit false

open scoped BigOperators

namespace QuarticTraceFiber

open QuarticTraceSum (partialTrace)
open QuarticSubfield (exists_four_element_intermediateField)
open FieldTraces (algebraMap_trace_eq_quarticTrace)
open CharacterSumFiberCount (exists_trace_fiber)
open D5.S3.Arith.FiniteFields.QuarticTracePhase.PhaseSumBounds (exists_character_with_phase_bounds)

/-- The prime-trace sign-sum bounds give a point with quartic trace outputs `(1, 0)`. -/
private theorem exists_quartic_trace_fiber
    {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    {e : ℕ} (he : 11 ≤ e) (hcard : Fintype.card K = 4 ^ e) :
    ∃ b : K, partialTrace e (b ^ 9 + b ^ 6) = 1 ∧
      partialTrace e (b ^ 13 + b ^ 10 + b ^ 7) = 0 := by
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
  let U (x : K) : F := Algebra.trace F K (x ^ 9 + x ^ 6)
  let V (x : K) : F := Algebra.trace F K (x ^ 13 + x ^ 10 + x ^ 7)
  obtain ⟨χ, hχ, hZero, hNonzero⟩ := exists_character_with_phase_bounds F hcard
  obtain ⟨b, hbU, hbV⟩ :=
    exists_trace_fiber χ hχ hCardF U V he hCardK hZero hNonzero
  refine ⟨b, ?_, ?_⟩
  · calc
      partialTrace e (b ^ 9 + b ^ 6) = algebraMap F K (U b) :=
        (algebraMap_trace_eq_quarticTrace F hF hK _).symm
      _ = 1 := by rw [hbU, map_one]
  · calc
      partialTrace e (b ^ 13 + b ^ 10 + b ^ 7) = algebraMap F K (V b) :=
        (algebraMap_trace_eq_quarticTrace F hF hK _).symm
      _ = 0 := by rw [hbV, map_zero]

end QuarticTraceFiber

end

section

set_option autoImplicit false

open scoped BigOperators
open TraceZeroCollision (exists_trace_zero_collision)
open QuarticTraceFiber (exists_quartic_trace_fiber)

/-- In odd degrees at least eleven, the reduced evaluation map from
Question 6.2 takes equal values on two distinct inputs. -/
theorem reduced_collision_of_odd_ge_eleven {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {e : ℕ} (he : 11 ≤ e) (hOdd : Odd e) (hcard : Fintype.card K = 4 ^ e) :
    ∃ x z : K, x ≠ z ∧
      x * (∑ i ∈ Finset.range e, x ^ (4 ^ i)) + x ^ 5 + x ^ 8 =
        z * (∑ i ∈ Finset.range e, z ^ (4 ^ i)) + z ^ 5 + z ^ 8 := by
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hPeriod (x : K) : x ^ (4 ^ e) = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  obtain ⟨b, hP, hR⟩ := exists_quartic_trace_fiber he hcard
  obtain ⟨y, hy⟩ := FourthPowerEquation.hRoot hOdd hPeriod b hP
  obtain ⟨x, z, hxz, _, _, hReduced⟩ :=
    exists_trace_zero_collision hPeriod b hP hR ⟨y, hy⟩
  exact ⟨x, z, hxz, hReduced⟩

end

end D5.S3.Arith.FiniteFields.QuarticTraceCollision
