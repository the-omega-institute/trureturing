/- GID: D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/FiniteGeometry/HegerNagy/DisjointMaximalArcs.conjecture45; instance=D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.checkPair5
   digest: Decode finite-field certificates for the exceptional orders. -/

import Init.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

section GapCertificates

/- Arithmetic for the six orders between the small-order table and the elementary bound. -/

namespace ArcArithmetic

def reduceStep (q modulus value : Nat) : Nat :=
  let doubled := value * 2
  if q ≤ doubled then Nat.xor doubled modulus else doubled

def multiply (q modulus : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if b = 0 then 0
    else
      let tail := multiply q modulus fuel (reduceStep q modulus a) (b / 2)
      if b % 2 = 1 then Nat.xor a tail else tail

private def power (q modulus degree : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, base, exponent =>
    if exponent = 0 then 1
    else
      let squared := multiply q modulus degree base base
      let tail := power q modulus degree fuel squared (exponent / 2)
      if exponent % 2 = 1 then multiply q modulus degree base tail else tail

def trace (q modulus degree : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, a =>
    Nat.xor a (trace q modulus degree fuel (multiply q modulus degree a a))

def subgroup (a b : Nat) : List Nat := [0, a, b, Nat.xor a b]

private def disjointCheck (degree modulus a b a' b' : Nat) : Bool :=
  let q := 2 ^ degree
  (subgroup a b).all fun h =>
    (subgroup a' b').all fun k =>
      let t := Nat.xor 1 (Nat.xor h k)
      let inverseSquare := power q modulus degree degree t (q - 3)
      t != 0 && trace q modulus degree degree
        (multiply q modulus degree h inverseSquare) == 0

/-- Long division in F₂[X], with one step per candidate leading bit. -/
private def polynomialRemainder (divisor : Nat) : Nat → Nat → Nat
  | 0, value => value
  | fuel + 1, value =>
    let shifted := divisor <<< fuel
    let next := if value.testBit shifted.log2 then value.xor shifted else value
    polynomialRemainder divisor fuel next

private def polynomialGcd (degree : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if b = 0 then a
    else
      let r := polynomialRemainder b (degree + 1 - b.log2) a
      polynomialGcd degree fuel b r

private def frobeniusX (degree modulus steps : Nat) : Nat :=
  Nat.rec 2 (fun _ r => multiply (2 ^ degree) modulus degree r r) steps

/-- The exponents m/p in Rabin's criterion, for the prime divisors p of m. -/
private def rabinExponents (degree : Nat) : List Nat :=
  (((List.range (degree + 1)).drop 2).filter fun p =>
    degree % p == 0 && ((List.range p).drop 2).all (fun d => p % d != 0)).map
    (degree / ·)

private def modulusCheck (degree modulus : Nat) : Bool :=
  0 < degree && modulus.log2 == degree &&
  frobeniusX degree modulus degree == 2 &&
  (rabinExponents degree).all (fun d =>
    polynomialGcd degree (degree + 2) modulus ((frobeniusX degree modulus d).xor 2) == 1)

private structure GapWitness where
  degree : Nat
  modulus : Nat
  a : Nat
  b : Nat
  delta : Nat

private def spanCheck (w : GapWitness) : Bool :=
  let q := 2 ^ w.degree
  w.a < q && w.b < q && w.a != 0 && w.b != 0 && w.a != w.b &&
    !(subgroup w.a w.b).contains 1

/-- Trace of a, then the four trace inputs in equation (2) of the construction. -/
private def traceInputs (w : GapWitness) : List Nat :=
  let m := w.degree
  let q := 2 ^ m
  let mul := multiply q w.modulus m
  let pow := power q w.modulus m m
  let sqrtA := pow w.a (q / 2)
  [w.a, w.b, mul w.b (pow (Nat.xor 1 w.a) (q - 3)),
    mul sqrtA (pow (Nat.xor 1 w.b) (q - 2)),
    mul sqrtA (pow ((Nat.xor 1 w.a).xor w.b) (q - 2))]

private def traceCheck (w : GapWitness) : Bool :=
  let m := w.degree
  let q := 2 ^ m
  let tr := trace q w.modulus m m
  w.delta < q && tr w.delta == 1 && (traceInputs w).all (fun x => tr x == 0)

private def gapCheck (w : GapWitness) : Bool :=
  modulusCheck w.degree w.modulus && spanCheck w && traceCheck w &&
    disjointCheck w.degree w.modulus w.a w.b w.a w.b

private def w10 : GapWitness := ⟨10, 0x409, 2, 57, 128⟩
private def w11 : GapWitness := ⟨11, 0x805, 2, 16, 1⟩
private def w12 : GapWitness := ⟨12, 0x1009, 2, 17, 512⟩
private def w13 : GapWitness := ⟨13, 0x201B, 2, 36, 1⟩
private def w14 : GapWitness := ⟨14, 0x4021, 2, 5, 512⟩
private def w15 : GapWitness := ⟨15, 0x8003, 2, 20, 1⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 64

private theorem check1024 : gapCheck w10 = true := rfl
private theorem check2048 : gapCheck w11 = true := rfl
private theorem check4096 : gapCheck w12 = true := rfl
private theorem check8192 : gapCheck w13 = true := rfl
private theorem check16384 : gapCheck w14 = true := rfl
private theorem check32768 : gapCheck w15 = true := rfl


/-- A pair of binary spans, with independent generators for the two spans. -/
private structure PairWitness where
  degree : Nat
  modulus : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  delta : Nat

private def pairCheck (w : PairWitness) : Bool :=
  modulusCheck w.degree w.modulus &&
  spanCheck ⟨w.degree, w.modulus, w.a, w.b, w.delta⟩ &&
  spanCheck ⟨w.degree, w.modulus, w.c, w.d, w.delta⟩ &&
  (w.delta < 2 ^ w.degree && trace (2 ^ w.degree) w.modulus w.degree w.degree w.delta == 1) &&
  disjointCheck w.degree w.modulus w.a w.b w.c w.d

private def GapWitness.toPair (w : GapWitness) : PairWitness :=
  ⟨w.degree, w.modulus, w.a, w.b, w.a, w.b, w.delta⟩

private def pair5 : PairWitness := ⟨5, 37, 7, 8, 10, 18, 1⟩
private def pair6 : PairWitness := ⟨6, 67, 6, 25, 6, 25, 32⟩
private def pair7 : PairWitness := ⟨7, 131, 2, 8, 2, 8, 1⟩
private def pair8 : PairWitness := ⟨8, 283, 2, 12, 2, 12, 32⟩
private def pair9 : PairWitness := ⟨9, 515, 2, 80, 2, 80, 1⟩

private theorem checkPair5 : pairCheck pair5 = true := rfl
private theorem checkPair6 : pairCheck pair6 = true := rfl
private theorem checkPair7 : pairCheck pair7 = true := rfl
private theorem checkPair8 : pairCheck pair8 = true := rfl
private theorem checkPair9 : pairCheck pair9 = true := rfl

private theorem pairCheck_of_gapCheck (w : GapWitness) (h : gapCheck w = true) :
    pairCheck w.toPair = true := by
  simp only [gapCheck, Bool.and_eq_true] at h
  simp only [pairCheck, GapWitness.toPair, Bool.and_eq_true]
  have ht := h.1.2
  simp only [traceCheck, Bool.and_eq_true] at ht
  exact ⟨⟨⟨⟨h.1.1.1, h.1.1.2⟩, h.1.1.2⟩, ht.1⟩, h.2⟩

end ArcArithmetic

end GapCertificates

section GapFieldSoundness

/-! Interpret the bit-mask checks in Mathlib's binary polynomial ring. -/
namespace ArcArithmetic

open Polynomial
open scoped BigOperators

def decode {R : Type*} [Semiring R] (x : R) (n mask : Nat) : R :=
  ∑ i ∈ Finset.range n, if mask.testBit i then x ^ i else 0

section Decode

variable {R : Type*} [CommRing R] (x : R)

theorem decode_zero (n : Nat) : decode x n 0 = 0 := by simp [decode]

private theorem decode_bound {n mask : Nat} (h : mask < 2 ^ n) :
    decode x (n + 1) mask = decode x n mask := by
  simp [decode, Finset.sum_range_succ, Nat.testBit_lt_two_pow h]

theorem decode_extend {m n mask : Nat} (h : mask < 2 ^ m) (hmn : m ≤ n) :
    decode x n mask = decode x m mask := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [decode_bound x (h.trans_le (Nat.pow_le_pow_right (by decide) hmn)), ih]

variable [CharP R 2] in
theorem decode_xor (n a b : Nat) :
    decode x n (a.xor b) = decode x n a + decode x n b := by
  unfold decode
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (a.xor b).testBit i = (a.testBit i ^^ b.testBit i) from Nat.testBit_xor a b i]
  cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]

theorem decode_append (n mask : Nat) :
    decode x (n + 1) mask = (if mask.testBit 0 then 1 else 0) + x * decode x n (mask / 2) := by
  rw [decode, Finset.sum_range_succ', decode, Finset.mul_sum]
  simp only [pow_zero, add_comm (∑ _ ∈ _, _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_div_two, pow_succ']
  split <;> simp_all

theorem decode_shift (n mask k : Nat) :
    decode x (n + k) (mask <<< k) = x ^ k * decode x n mask := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.shiftLeft_add, decode_append]
    rw [show (mask <<< k <<< 1).testBit 0 = false by simp,
        show (mask <<< k <<< 1) / 2 = mask <<< k by simp [Nat.shiftLeft_eq]]
    simp only [Bool.false_eq_true, ite_false, zero_add, ih, pow_succ', mul_assoc]

private theorem decode_two_pow (n : Nat) : decode x (n + 1) (2 ^ n) = x ^ n := by
  rw [decode, Finset.sum_range_succ]
  have hz : (∑ i ∈ Finset.range n, if (2 ^ n : Nat).testBit i then x ^ i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [show n ≠ i by have := Finset.mem_range.mp hi; omega]
  change (∑ i ∈ Finset.range n, if (2 ^ n : Nat).testBit i then x ^ i else 0) + _ = _
  rw [hz, zero_add, Nat.testBit_two_pow_self]
  rfl

theorem decode_one {n : Nat} (hn : 0 < n) : decode x n 1 = 1 := by
  rw [decode_extend x (m := 1) (by decide) (by omega)]
  exact (decode_two_pow x 0).trans (pow_zero x)

private theorem decode_X {n : Nat} (hn : 2 ≤ n) : decode x n 2 = x := by
  rw [decode_extend x (m := 2) (by decide) hn]
  exact (decode_two_pow x 1).trans (pow_one x)

end Decode

private theorem trim_xor {n a b : Nat} (ha : 2 ^ n ≤ a) (hb : 2 ^ n ≤ b)
    (ha' : a < 2 ^ (n + 1)) (hb' : b < 2 ^ (n + 1)) : a.xor b < 2 ^ n := by
  have hlt : a.xor b < 2 ^ (n + 1) := Nat.xor_lt_two_pow ha' hb'
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  obtain rfl | hni := Nat.eq_or_lt_of_le hi
  · change (a ^^^ b).testBit n = false
    simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ha ha',
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hb hb']
  · exact Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_of_le (by decide) hni))

private theorem reduceStep_lt {m f a : Nat}
    (hf : 2 ^ m ≤ f) (hf' : f < 2 ^ (m + 1)) (ha : a < 2 ^ m) :
    reduceStep (2 ^ m) f a < 2 ^ m := by
  simp only [reduceStep]
  split
  · exact trim_xor (by assumption) hf (by rw [pow_succ]; omega) hf'
  · omega

section Arithmetic

variable {R : Type*} [CommRing R] [CharP R 2] (x : R)
variable {m f : Nat} (hf : 2 ^ m ≤ f) (hf' : f < 2 ^ (m + 1))
variable (root : decode x (m + 1) f = 0)

include hf hf' root

private theorem decode_reduce {a : Nat} (ha : a < 2 ^ m) :
    decode x m (reduceStep (2 ^ m) f a) = x * decode x m a := by
  have h : decode x (m + 1) (a * 2) = x * decode x m a := by
    simpa [Nat.shiftLeft_eq] using decode_shift x m a 1
  rw [← decode_extend x (reduceStep_lt hf hf' ha) (Nat.le_succ m)]
  simp only [reduceStep]
  split
  · rw [decode_xor, root, add_zero, h]
  · exact h

private theorem decode_multiply (fuel : Nat) {a b : Nat}
    (ha : a < 2 ^ m) (hb : b < 2 ^ fuel) :
    (multiply (2 ^ m) f fuel a b < 2 ^ m) ∧
      decode x m (multiply (2 ^ m) f fuel a b) = decode x m a * decode x fuel b := by
  induction fuel generalizing a b with
  | zero =>
    have : b = 0 := by simpa using hb
    simp [multiply, this, decode_zero]
  | succ fuel ih =>
    rw [multiply]
    split
    · rename_i h
      simp [h, decode_zero]
    · have hb' : b / 2 < 2 ^ fuel := (Nat.div_lt_iff_lt_mul (by decide)).2
        (by simpa [pow_succ] using hb)
      obtain ⟨hlt, heq⟩ := ih (reduceStep_lt hf hf' ha) hb'
      rw [decode_append x fuel b, Nat.testBit_zero]
      split
      · rename_i odd
        refine ⟨Nat.xor_lt_two_pow ha hlt, ?_⟩
        rw [decode_xor, heq, decode_reduce x hf hf' root ha]
        simp only [odd, decide_true, ite_true, mul_add, mul_one]
        ring
      · rename_i even
        refine ⟨hlt, ?_⟩
        rw [heq, decode_reduce x hf hf' root ha]
        simp only [even, decide_false, Bool.false_eq_true, ite_false, zero_add]
        ring

private theorem decode_power (hm : 0 < m) (fuel : Nat) {a e : Nat}
    (ha : a < 2 ^ m) (he : e < 2 ^ fuel) :
    power (2 ^ m) f m fuel a e < 2 ^ m ∧
      decode x m (power (2 ^ m) f m fuel a e) = decode x m a ^ e := by
  have one_lt : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
  induction fuel generalizing a e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [power, this, decode_one x hm, one_lt]
  | succ fuel ih =>
    simp only [power]
    split
    · rename_i h
      simp [h, decode_one x hm, one_lt]
    · have he' : e / 2 < 2 ^ fuel := (Nat.div_lt_iff_lt_mul (by decide)).2
        (by simpa [pow_succ] using he)
      obtain ⟨hs, hs'⟩ := decode_multiply x hf hf' root m ha ha
      obtain ⟨ht, ht'⟩ := ih hs he'
      rw [hs', ← pow_two, ← pow_mul] at ht'
      have e_decomp := Nat.mod_add_div e 2
      split
      · rename_i hodd
        obtain ⟨hr, hr'⟩ := decode_multiply x hf hf' root m ha ht
        refine ⟨hr, ?_⟩
        rw [hr', ht', ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      · exact ⟨ht, ht'.trans (congrArg (decode x m a ^ ·) (by omega))⟩

private theorem decode_trace (fuel : Nat) {a : Nat} (ha : a < 2 ^ m) :
    decode x m (trace (2 ^ m) f m fuel a) =
      ∑ i ∈ Finset.range fuel, decode x m a ^ (2 ^ i) := by
  induction fuel generalizing a with
  | zero => simp [trace, decode_zero]
  | succ n ih =>
    obtain ⟨hs, he⟩ := decode_multiply x hf hf' root m ha ha
    rw [trace, decode_xor, ih hs, he, ← pow_two, Finset.sum_range_succ']
    simp only [pow_zero, pow_one, pow_succ', pow_mul]
    rw [add_comm]

private theorem decode_frobenius (hm : 2 ≤ m) (steps : Nat) :
    frobeniusX m f steps < 2 ^ m ∧ decode x m (frobeniusX m f steps) = x ^ (2 ^ steps) := by
  induction steps with
  | zero =>
    exact ⟨(by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_of_le (by decide) hm),
      by simp [frobeniusX, decode_X x hm]⟩
  | succ d ih =>
    obtain ⟨hb, he⟩ := decode_multiply x hf hf' root m ih.1 ih.1
    refine ⟨hb, ?_⟩
    change decode x m (multiply (2 ^ m) f m (frobeniusX m f d) (frobeniusX m f d)) = _
    rw [he, ih.2, pow_succ (2 : Nat), pow_mul, pow_two]

end Arithmetic

section Euclid

variable {R : Type*} [CommRing R] [CharP R 2] (x : R)

/-- Each long division step subtracts a polynomial multiple of the divisor. -/
private theorem remainder_zero (n fuel a b : Nat)
    (hb : b ≠ 0) (hfit : b.log2 + fuel ≤ n)
    (ha₀ : decode x n a = 0) (hb₀ : decode x n b = 0) :
    decode x n (polynomialRemainder b fuel a) = 0 := by
  induction fuel generalizing a with
  | zero => exact ha₀
  | succ k ih =>
    apply ih _ (by omega)
    split
    · rw [decode_xor, ha₀, zero_add]
      have hb' : b < 2 ^ (b.log2 + 1) := (Nat.log2_lt hb).1 (by omega)
      have hshift : b <<< k < 2 ^ (b.log2 + 1 + k) := by
        rw [Nat.shiftLeft_eq, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hb' (Nat.two_pow_pos k)
      rw [decode_extend x hshift (by omega), decode_shift,
        ← decode_extend x hb' (by omega : b.log2 + 1 ≤ n), hb₀, mul_zero]
    · exact ha₀

private theorem gcd_zero (degree fuel a b : Nat)
    (ha₀ : decode x (degree + 1) a = 0) (hb₀ : decode x (degree + 1) b = 0) :
    decode x (degree + 1) (polynomialGcd degree fuel a b) = 0 := by
  induction fuel generalizing a b with
  | zero => simp [polynomialGcd, decode_zero]
  | succ fuel ih =>
    rw [polynomialGcd]
    split
    · exact ha₀
    · rename_i hb
      apply ih _ _ hb₀
      by_cases hdeg : b.log2 ≤ degree + 1
      · exact remainder_zero x _ _ _ _ hb (by omega) ha₀ hb₀
      · simpa [show degree + 1 - b.log2 = 0 by omega, polynomialRemainder] using ha₀

end Euclid

noncomputable abbrev binaryPolynomial (degree mask : Nat) : (ZMod 2)[X] :=
  decode X (degree + 1) mask

private theorem binaryPolynomial_monic_degree {m f : Nat}
    (hf : 2 ^ m ≤ f) (hf' : f < 2 ^ (m + 1)) :
    (binaryPolynomial m f).Monic ∧ (binaryPolynomial m f).natDegree = m := by
  have coeff_top : (binaryPolynomial m f).coeff m = 1 := by
    unfold binaryPolynomial decode
    rw [Finset.sum_range_succ, coeff_add, finsetSum_coeff, Finset.sum_eq_zero]
    · simp [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hf hf']
    · intro i hi
      have hne : m ≠ i := by have := Finset.mem_range.mp hi; omega
      split <;> simp [coeff_X_pow, hne]
  have deg_le : (binaryPolynomial m f).natDegree ≤ m := by
    apply natDegree_le_iff_coeff_eq_zero.2
    intro d hd
    unfold binaryPolynomial decode
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : d ≠ i := by have := Finset.mem_range.mp hi; omega
    split <;> simp [coeff_X_pow, hne]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one m deg_le coeff_top,
    natDegree_eq_of_le_of_coeff_ne_zero deg_le (by rw [coeff_top]; exact one_ne_zero)⟩

private theorem map_decode {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (x : R) (n a : Nat) :
    φ (decode x n a) = decode (φ x) n a := by
  simp only [decode, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

private theorem rabinExponents_mem {p m : Nat} (hm : 0 < m)
    (hp : p.Prime) (hd : p ∣ m) : m / p ∈ rabinExponents m := by
  unfold rabinExponents
  refine List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · rw [List.range_eq_range']
    rw [List.drop_range']
    rw [List.mem_range'_1]
    simp only [Nat.mul_one, Nat.zero_add]
    have hle := Nat.le_of_dvd hm hd
    have hge := hp.two_le
    omega
  · simp only [Bool.and_eq_true, beq_iff_eq, Nat.mod_eq_zero_of_dvd hd, true_and]
    apply List.all_eq_true.mpr
    intro d hmem
    rw [List.range_eq_range', List.drop_range', List.mem_range'_1] at hmem
    have hd₂ : 2 ≤ d := by simpa using hmem.1
    have hdp : d < p := by
      have h := hp.two_le
      simp only [Nat.mul_one, Nat.zero_add] at hmem
      omega
    apply bne_iff_ne.mpr
    intro h
    have hcases := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega

/-- A successful Rabin check gives an actual Mathlib irreducible polynomial. -/
theorem irreducible_of_modulusCheck {m f : Nat} (hm : 2 ≤ m)
    (hc : modulusCheck m f = true) :
    Irreducible (binaryPolynomial m f) ∧ (binaryPolynomial m f).natDegree = m := by
  have hm₀ : 0 < m := by omega
  simp only [modulusCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨_, hlog⟩, hfull⟩, hproper⟩ := hc
  have fne : f ≠ 0 := by rintro rfl; simp at hlog; omega
  obtain ⟨hf, hf'⟩ := (Nat.log2_eq_iff fne).mp hlog
  obtain ⟨hmonic, hdegree⟩ := binaryPolynomial_monic_degree hf hf'
  refine ⟨?_, hdegree⟩
  have hf1 : binaryPolynomial m f ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdegree
    omega
  rw [hmonic.irreducible_iff_lt_natDegree_lt hf1]
  intro g _ hdg hgf
  rw [hdegree, Finset.mem_Ioc] at hdg
  obtain ⟨p, hp, hpg⟩ := Polynomial.exists_irreducible_of_natDegree_pos hdg.1
  have hpdeg := hp.natDegree_pos
  have hplt : p.natDegree < m :=
    (natDegree_le_of_dvd hpg (by intro he; rw [he, natDegree_zero] at hdg; omega)).trans_lt
      (by omega)
  let : Fact (Irreducible p) := ⟨hp⟩
  let : CharP (AdjoinRoot p) 2 := charP_of_injective_ringHom (AdjoinRoot.of p).injective 2
  let x := AdjoinRoot.root p
  have hroot : decode x (m + 1) f = 0 := by
    change decode (AdjoinRoot.root p) (m + 1) f = 0
    rw [← AdjoinRoot.mk_X, ← map_decode]
    exact AdjoinRoot.mk_eq_zero.mpr (hpg.trans hgf)
  have frobenius_dvd (n : Nat) :
      p.natDegree ∣ n ↔ x ^ (2 ^ n) = x := by
    rw [hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, ← AdjoinRoot.mk_eq_zero]
    simp [x, map_sub, map_pow, Nat.card_eq_fintype_card, ZMod.card, sub_eq_zero]
  have hdiv : p.natDegree ∣ m := (frobenius_dvd m).2 <| by
    simpa only [hfull, decode_X x hm] using
      (decode_frobenius x hf hf' hroot hm m).2.symm
  obtain ⟨k, hk, hkd⟩ := Nat.exists_prime_and_dvd (n := m / p.natDegree)
    (by intro he; have h := Nat.mul_div_cancel' hdiv; rw [he, mul_one] at h; omega)
  have hdecomp := Nat.mul_div_cancel' hdiv
  obtain ⟨l, hl⟩ := hkd
  rw [hl, ← mul_assoc, mul_comm p.natDegree k, mul_assoc] at hdecomp
  have hkm : k ∣ m := ⟨p.natDegree * l, hdecomp.symm⟩
  have hsub : m / k = p.natDegree * l := Nat.div_eq_of_eq_mul_left hk.pos (by
    simpa [mul_comm] using hdecomp.symm)
  have hx := (frobenius_dvd (m / k)).1 (hsub ▸ dvd_mul_right p.natDegree l)
  obtain ⟨hsmall, hpow⟩ := decode_frobenius x hf hf' hroot hm (m / k)
  have hr : decode x (m + 1) ((frobeniusX m f (m / k)).xor 2) = 0 := by
    rw [decode_xor, decode_bound x hsmall, hpow, hx, decode_X x (by omega),
      CharTwo.add_self_eq_zero]
  have hgcd := List.all_eq_true.mp hproper _ (rabinExponents_mem hm₀ hk hkm)
  simp only [beq_iff_eq] at hgcd
  have hbad := gcd_zero x m (m + 2) f ((frobeniusX m f (m / k)).xor 2) hroot hr
  rw [hgcd, decode_one x (by omega)] at hbad
  exact one_ne_zero hbad


private theorem decode_ne_zero {m f a : Nat}
    (hf : 2 ^ m ≤ f) (hf' : f < 2 ^ (m + 1))
    (ha : a < 2 ^ m) (ha₀ : a ≠ 0) :
    decode (AdjoinRoot.root (binaryPolynomial m f)) m a ≠ 0 := by
  obtain ⟨hmonic, hdegree⟩ := binaryPolynomial_monic_degree hf hf'
  obtain ⟨hlo, hhi⟩ := (Nat.log2_eq_iff ha₀).mp (rfl : a.log2 = a.log2)
  have hlt : a.log2 < m := (Nat.log2_lt ha₀).mpr ha
  rw [← AdjoinRoot.mk_X, ← map_decode,
      decode_extend (X : (ZMod 2)[X]) hhi (by omega : a.log2 + 1 ≤ m)]
  obtain ⟨ham, had⟩ := binaryPolynomial_monic_degree hlo hhi
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hmonic ham.ne_zero (by simpa [had, hdegree])

set_option maxHeartbeats 900000 in
/-- The independently generated spans give exact field witnesses in the intended Galois field. -/
private theorem field_of_pairCheck (w : PairWitness) (hm : 2 ≤ w.degree)
    (hcheck : pairCheck w = true) :
    ∃ a b c d delta : GaloisField 2 w.degree,
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ c ≠ 0 ∧ d ≠ 0 ∧ c ≠ d ∧
      Algebra.trace (ZMod 2) (GaloisField 2 w.degree) delta = 1 ∧
      ∀ h ∈ ([0, a, b, a + b] : List (GaloisField 2 w.degree)),
        ∀ k ∈ ([0, c, d, c + d] : List (GaloisField 2 w.degree)),
          1 + h + k ≠ 0 ∧ Algebra.trace (ZMod 2) (GaloisField 2 w.degree)
            (h / (1 + h + k) ^ 2) = 0 := by
  simp only [pairCheck, Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨hmod, hspan⟩, hspan'⟩, htrace⟩, hdisj⟩ := hcheck
  let m := w.degree
  let q := 2 ^ m
  let f := w.modulus
  let p := binaryPolynomial m f
  have hm₀ : 0 < m := by omega
  obtain ⟨hirr, hdeg⟩ := irreducible_of_modulusCheck hm hmod
  let : Fact (Irreducible p) := ⟨hirr⟩
  let F := AdjoinRoot p
  let : CharP F 2 := charP_of_injective_ringHom (AdjoinRoot.of p).injective 2
  let x : F := AdjoinRoot.root p
  let elem := decode x m
  let tr := Algebra.trace (ZMod 2) F
  have hlog : f.log2 = m := by
    simp only [modulusCheck, Bool.and_eq_true, beq_iff_eq] at hmod
    exact hmod.1.1.2
  have fne : f ≠ 0 := by intro hz; rw [hz, Nat.log2_zero] at hlog; omega
  obtain ⟨hf, hf'⟩ := (Nat.log2_eq_iff fne).mp hlog
  have hroot : decode x (m + 1) f = 0 := by
    change decode (AdjoinRoot.root p) (m + 1) f = 0
    rw [← AdjoinRoot.mk_X, ← map_decode]
    exact AdjoinRoot.mk_self
  have hfin : Module.finrank (ZMod 2) F = m :=
    ((AdjoinRoot.powerBasis hirr.ne_zero).finrank).trans hdeg
  let : Fintype F := Fintype.ofEquiv _ (AdjoinRoot.powerBasis hirr.ne_zero).basis.equivFun.symm.toEquiv
  have hcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), hfin, Nat.card_zmod]
  have q_ge : 4 ≤ q := by
    change 2 ^ 2 ≤ 2 ^ m
    exact Nat.pow_le_pow_of_le (by decide) hm
  have hzero : elem 0 = 0 := decode_zero x m
  have hone : elem 1 = 1 := decode_one x hm₀
  have hxor (a b : Nat) : elem (a.xor b) = elem a + elem b := decode_xor x m a b
  have hxor' (a b : Nat) : elem (a ^^^ b) = elem a + elem b := hxor a b
  have hne {a : Nat} (ha : a < q) (ha₀ : a ≠ 0) : elem a ≠ 0 :=
    decode_ne_zero hf hf' ha ha₀
  have htr (a : Nat) (ha : a < q) :
      algebraMap (ZMod 2) F (tr (elem a)) = elem (trace q f m m a) := by
    rw [show tr = Algebra.trace (ZMod 2) F from rfl, FiniteField.algebraMap_trace_eq_sum_pow]
    rw [hfin, Nat.card_zmod]
    exact (decode_trace x hf hf' hroot m ha).symm
  have trace_zero {a : Nat} (ha : a < q) (ht : trace q f m m a = 0) : tr (elem a) = 0 := by
    apply (algebraMap (ZMod 2) F).injective
    rw [htr a ha, ht, hzero, map_zero]
  have hp (a e : Nat) (ha : a < q) (he : e < q) :
      power q f m m a e < q ∧ elem (power q f m m a e) = elem a ^ e :=
    decode_power x hf hf' hroot hm₀ m ha he
  have hmul (a b : Nat) (ha : a < q) (hb : b < q) :
      multiply q f m a b < q ∧ elem (multiply q f m a b) = elem a * elem b :=
    decode_multiply x hf hf' hroot m ha hb
  have hpow_sq (v : F) (hv : v ≠ 0) : v ^ (q - 3) = (v ^ 2)⁻¹ := by
    have hp' := FiniteField.pow_card_sub_one_eq_one v hv
    rw [hcard, show q - 1 = (q - 3) + 2 by omega, pow_add] at hp'
    exact eq_inv_of_mul_eq_one_left hp'
  simp only [spanCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    Bool.not_eq_true'] at hspan hspan'
  obtain ⟨⟨⟨⟨⟨ha, hb⟩, ha₀⟩, hb₀⟩, hab⟩, _⟩ := hspan
  obtain ⟨⟨⟨⟨⟨hc, hd⟩, hc₀⟩, hd₀⟩, hcd⟩, _⟩ := hspan'
  have mask_lt {a b j : Nat} (ha : a < q) (hb : b < q)
      (hj : j ∈ subgroup a b) : j < q := by
    simp only [subgroup, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · omega
    · exact ha
    · exact hb
    · exact Nat.xor_lt_two_pow ha hb
  have subgroup_map (a b : Nat) : (subgroup a b).map elem =
      [0, elem a, elem b, elem a + elem b] := by
    simp [subgroup, hzero, hxor']
  have pairs : ∀ h ∈ ([0, elem w.a, elem w.b, elem w.a + elem w.b] : List F),
      ∀ k ∈ ([0, elem w.c, elem w.d, elem w.c + elem w.d] : List F),
      1 + h + k ≠ 0 ∧ tr (h / (1 + h + k) ^ 2) = 0 := by
    rw [← subgroup_map w.a w.b, ← subgroup_map w.c w.d]
    intro h hh k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hh
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    let t := Nat.xor 1 (i.xor j)
    have tlt : t < q := Nat.xor_lt_two_pow (by omega) (Nat.xor_lt_two_pow (mask_lt ha hb hi) (mask_lt hc hd hj))
    have t_eq : elem t = 1 + elem i + elem j := by simp [t, hxor', hone, add_assoc]
    unfold disjointCheck at hdisj
    have htest := List.all_eq_true.mp (List.all_eq_true.mp hdisj i hi) j hj
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at htest
    obtain ⟨ht₀, ht⟩ := htest
    have htne := hne tlt ht₀
    refine ⟨t_eq ▸ htne, ?_⟩
    obtain ⟨hi_lt, hi_eq⟩ := hp t (q - 3) tlt (by omega)
    obtain ⟨hr_lt, hr_eq⟩ := hmul i _ (mask_lt ha hb hi) hi_lt
    have hresult := trace_zero hr_lt ht
    rw [hr_eq, hi_eq, hpow_sq _ htne, t_eq, ← div_eq_mul_inv] at hresult
    exact hresult
  have distinct {a b : Nat} (ha : a < q) (hb : b < q) (hab : a ≠ b) :
      elem a ≠ elem b := by
    intro h
    have hmask : a.xor b ≠ 0 := by
      intro hz
      apply hab
      have heq := congrArg (fun z : Nat => z ^^^ b) hz
      simpa [Nat.xor_assoc] using heq
    exact hne (Nat.xor_lt_two_pow ha hb) hmask (by rw [hxor', h, CharTwo.add_self_eq_zero])
  simp only [decide_eq_true_eq, beq_iff_eq] at htrace
  have delta_one : tr (elem w.delta) = 1 := by
    apply (algebraMap (ZMod 2) F).injective
    rw [htr _ htrace.1, htrace.2, hone, map_one]
  let e : F ≃ₐ[ZMod 2] GaloisField 2 m :=
    GaloisField.algEquivGaloisField 2 m (by simpa only [Nat.card_eq_fintype_card] using hcard)
  refine ⟨e (elem w.a), e (elem w.b), e (elem w.c), e (elem w.d), e (elem w.delta),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => hne ha ha₀ (e.injective (h.trans e.map_zero.symm))
  · exact fun h => hne hb hb₀ (e.injective (h.trans e.map_zero.symm))
  · exact fun h => distinct ha hb hab (e.injective h)
  · exact fun h => hne hc hc₀ (e.injective (h.trans e.map_zero.symm))
  · exact fun h => hne hd hd₀ (e.injective (h.trans e.map_zero.symm))
  · exact fun h => distinct hc hd hcd (e.injective h)
  · rw [Algebra.trace_eq_of_algEquiv e]
    exact delta_one
  · have map_span (a b : F) : ([0, a, b, a + b] : List F).map e =
        [0, e a, e b, e a + e b] := by simp
    rw [← map_span, ← map_span]
    intro h hh k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hh
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hne, htr⟩ := pairs i hi j hj
    constructor
    · have h : e (1 + i + j) ≠ 0 :=
        fun hz => hne (e.injective (hz.trans (map_zero e).symm))
      simpa only [map_add, map_one] using h
    · have h : Algebra.trace (ZMod 2) (GaloisField 2 m)
          (e (i / (1 + i + j) ^ 2)) = 0 :=
        (Algebra.trace_eq_of_algEquiv e _).trans htr
      simpa only [map_div₀, map_pow, map_add, map_one] using h


end ArcArithmetic

end GapFieldSoundness

section PairSubgroups

namespace ArcArithmetic

section FourSpan

variable {F : Type*} [Field F] [CharP F 2]

/-- The additive subgroup consisting of the four binary linear combinations. -/
noncomputable def fourSpan (a b : F) : AddSubgroup F := by
  classical
  let S : Finset F := ([0, a, b, a + b] : List F).toFinset
  refine {
    carrier := ↑S
    zero_mem' := by simp [S]
    add_mem' := ?_
    neg_mem' := ?_ }
  · intro x y hx hy
    simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      simp [add_left_comm, add_comm, CharTwo.add_self_eq_zero]
  · intro x hx
    simpa only [CharTwo.neg_eq] using hx

theorem mem_fourSpan (a b x : F) :
    x ∈ fourSpan a b ↔ x ∈ ([0, a, b, a + b] : List F) := by
  classical
  change x ∈ ([0, a, b, a + b] : List F).toFinset ↔ _
  exact List.mem_toFinset

theorem card_fourSpan (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    Nat.card (fourSpan a b) = 4 := by
  classical
  have hsum : a + b ≠ 0 := by
    intro h
    apply hab
    rw [← CharTwo.neg_eq b]
    exact eq_neg_of_add_eq_zero_left h
  have hsum_a : a + b ≠ a := by
    intro h
    exact hb (add_left_cancel (h.trans (add_zero a).symm))
  have hsum_b : a + b ≠ b := by
    intro h
    exact ha (add_right_cancel (h.trans (zero_add b).symm))
  have hn : ([0, a, b, a + b] : List F).Nodup := by
    simp [hab, Ne.symm ha, Ne.symm hb,
      Ne.symm hsum, Ne.symm hsum_a, Ne.symm hsum_b]
  change Nat.card ↥(([0, a, b, a + b] : List F).toFinset) = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hn]
  rfl

end FourSpan

/-- The exact receiver conditions, including a trace-one norm coefficient. -/
private theorem subgroups_of_pairCheck (w : PairWitness) (hm : 2 ≤ w.degree)
    (hc : pairCheck w = true) :
    ∃ H K : AddSubgroup (GaloisField 2 w.degree),
      Nat.card H = 4 ∧ Nat.card K = 4 ∧
      ∃ delta : GaloisField 2 w.degree,
        Algebra.trace (ZMod 2) (GaloisField 2 w.degree) delta = 1 ∧
        ∀ h ∈ H, ∀ k ∈ K, h + k ≠ 1 ∧
          Algebra.trace (ZMod 2) (GaloisField 2 w.degree) (h / (1 + h + k) ^ 2) = 0 := by
  obtain ⟨a, b, c, d, delta, ha, hb, hab, hc', hd, hcd, hdelta, hpairs⟩ :=
    field_of_pairCheck w hm hc
  refine ⟨fourSpan a b, fourSpan c d, card_fourSpan a b ha hb hab,
    card_fourSpan c d hc' hd hcd, delta, hdelta, ?_⟩
  intro h hh k hk
  obtain ⟨hne, htr⟩ := hpairs h ((mem_fourSpan a b h).mp hh)
    k ((mem_fourSpan c d k).mp hk)
  refine ⟨?_, htr⟩
  intro hsum
  apply hne
  rw [add_assoc, hsum, CharTwo.add_self_eq_zero]

/-- Exact witnesses for every exponent in the interval 5 through 15. -/
private theorem finitePairWitness (m : Nat) (hlo : 5 ≤ m) (hhi : m ≤ 15) :
    ∃ w : PairWitness, w.degree = m ∧ pairCheck w = true := by
  have hm : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
      m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pair5, rfl, checkPair5⟩
  · exact ⟨pair6, rfl, checkPair6⟩
  · exact ⟨pair7, rfl, checkPair7⟩
  · exact ⟨pair8, rfl, checkPair8⟩
  · exact ⟨pair9, rfl, checkPair9⟩
  · exact ⟨w10.toPair, rfl, pairCheck_of_gapCheck w10 check1024⟩
  · exact ⟨w11.toPair, rfl, pairCheck_of_gapCheck w11 check2048⟩
  · exact ⟨w12.toPair, rfl, pairCheck_of_gapCheck w12 check4096⟩
  · exact ⟨w13.toPair, rfl, pairCheck_of_gapCheck w13 check8192⟩
  · exact ⟨w14.toPair, rfl, pairCheck_of_gapCheck w14 check16384⟩
  · exact ⟨w15.toPair, rfl, pairCheck_of_gapCheck w15 check32768⟩

theorem finiteTranslationCertificate (m : Nat) (hlo : 5 ≤ m) (hhi : m ≤ 15) :
    ∃ H K : AddSubgroup (GaloisField 2 m),
      Nat.card H = 4 ∧ Nat.card K = 4 ∧
      ∃ delta : GaloisField 2 m,
        Algebra.trace (ZMod 2) (GaloisField 2 m) delta = 1 ∧
        ∀ h ∈ H, ∀ k ∈ K, h + k ≠ 1 ∧
          Algebra.trace (ZMod 2) (GaloisField 2 m) (h / (1 + h + k) ^ 2) = 0 := by
  obtain ⟨w, hw, hc⟩ := finitePairWitness m hlo hhi
  subst m
  exact subgroups_of_pairCheck w (by omega) hc


end ArcArithmetic

end PairSubgroups
