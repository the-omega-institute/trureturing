/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgeWordPair
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgeWordPair
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A word l in left and right steps of the edge subdivision gives a pair (P_l, Q_l) of polynomials over a semiring, with (P, Q) -> (X P, Q + X P) for a left step and (P, Q) -> (X Q + P, X Q) for a right step, the head acting last; exchanging the steps swaps the pair; in every field, for every constant lam, a slope t is a vertex exactly when Q_l(lam) != 0 and t Q_l(lam) = P_l(lam) for some word l; both polynomials have degree at most the length n of l and coefficient 1 at X^n, at a root x of x + 1 = 0 the pair of values is (1, 1), (x, 0) or (0, x), and their reflections at degree n sum to 2^(n+1) at 2; over a ring, N = a Q_l - b P_l is zero exactly when a = b and either l is empty or a = 0; over a commutative ring, a divisor M of N has M(-1) dividing a - b, b or a according as the values of (P_l, Q_l) at -1 are (1, 1), (-1, 0) or (0, -1) and, when its leading coefficient is a non-zero-divisor, that coefficient divides a - b, its degree is at most n when N != 0 and less than n when moreover a = b, and its reverse at 2 divides 2^(n+1) a - (a + b) times the reflection of P_l at 2. -/

import D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The vertices `EdgeVertex lam` of the edge subdivision are generated from the slope `1` by the
left map `t ↦ lam * t / (1 + lam * t)` and the right map `t ↦ 1 + t / lam`. A word `l` of left
steps (`true`) and right steps (`false`) gives the pair `edgePair l = (P_l, Q_l)` of polynomials
over a semiring: the empty word gives `(1, 1)`, a left step sends `(P, Q)` to `(X * P, Q + X * P)`
and a right step to `(X * Q + P, X * Q)`, and the head of the word acts last.

**Symmetry.** `edgePair_map_not`: exchanging left and right steps swaps the two polynomials.

**Vertices as values.** `edgeVertex_iff_exists_edgePair`: for every field `F`, every constant
`lam : F` and every commutative semiring `R` with an algebra map to `F`, a slope `t` is a vertex
exactly when some word `l` has `Q_l(lam) ≠ 0` and `t * Q_l(lam) = P_l(lam)`. This includes
`lam = 0` and the steps that divide by `0`.

**Three readings of the pair.** Write `n` for the length of `l`.
`edgePair_natDegree_le_and_coeff`: both polynomials have degree at most `n` and coefficient `1`
at `X ^ n`. `edgePair_eval_of_add_one_eq_zero`: in a semiring, at an element `x` with
`x + 1 = 0` the pair of values is `(1, 1)`, `(x, 0)` or `(0, x)`.
`edgePair_reflect_eval_two`: the reflections of `P_l` and `Q_l` at degree `n` sum to
`2 ^ (n + 1)` at `2`.

**Zero combinations.** `edgePair_sub_eq_zero_iff`: over a ring `A`, the polynomial
`N = C a * Q_l - C b * P_l` is zero exactly when `a = b` and either `l` is empty or `a = 0`.

**Divisors.** `dvd_of_dvd_edgePair`: over a commutative ring `A`, let `M` divide `N`. Then the
pair of values of `(P_l, Q_l)` at `-1` is `(1, 1)`, `(-1, 0)` or `(0, -1)`, and `M(-1)` divides
`a - b`, `b` or `a` respectively. When the leading coefficient of `M` is a non-zero-divisor,
it divides `a - b`; when moreover `N ≠ 0`, the degree of `M` is at most `n`, and less than `n`
when `a = b`; and the reverse of `M` at `2` divides
`2 ^ (n + 1) * a - (a + b) * (reflect n P_l)(2)`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair

open Polynomial
open D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision

/-- The polynomial pair of a word: `true` is a left step, `false` a right step, and the head of
the word acts last. -/
noncomputable def edgePair {R : Type*} [Semiring R] : List Bool → R[X] × R[X]
  | [] => (1, 1)
  | true :: l => (X * (edgePair l).1, (edgePair l).2 + X * (edgePair l).1)
  | false :: l => (X * (edgePair l).2 + (edgePair l).1, X * (edgePair l).2)

/-- Exchanging left and right steps swaps the two polynomials. -/
theorem edgePair_map_not {R : Type*} [Semiring R] (l : List Bool) :
    edgePair (R := R) (l.map not) = (edgePair l).swap := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp only [List.map_cons, Bool.not_true, Bool.not_false, edgePair, ih,
      Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk, add_comm]

/-- In a field, for every constant `lam`, a slope `t` is a vertex exactly when some word `l` has
`Q_l(lam) ≠ 0` and `t * Q_l(lam) = P_l(lam)`, for coefficients in any commutative semiring `R`
with an algebra map to the field. -/
theorem edgeVertex_iff_exists_edgePair (R : Type*) {F : Type*} [CommSemiring R] [Field F]
    [Algebra R F] {lam t : F} :
    EdgeVertex lam t ↔ ∃ l : List Bool, aeval lam (edgePair (R := R) l).2 ≠ 0 ∧
      t * aeval lam (edgePair (R := R) l).2 = aeval lam (edgePair (R := R) l).1 := by
  constructor
  · intro h
    induction h with
    | root => exact ⟨[], by simp [edgePair]⟩
    | @left s _ ih =>
      obtain ⟨l, hq, hs⟩ := ih
      set p := aeval lam (edgePair (R := R) l).1 with hp
      set q := aeval lam (edgePair (R := R) l).2 with hqd
      by_cases hd : 1 + lam * s = 0
      · refine ⟨false :: l.map not, ?_⟩
        simp only [edgePair, edgePair_map_not, Prod.fst_swap, Prod.snd_swap, map_add, map_mul,
          aeval_X, ← hp, ← hqd, hd, div_zero, zero_mul]
        have hlp : lam * p = -q := by linear_combination (-lam) * hs + q * hd
        rw [hlp]
        exact ⟨neg_ne_zero.mpr hq, by ring⟩
      · refine ⟨true :: l, ?_⟩
        simp only [edgePair, map_add, map_mul, aeval_X, ← hp, ← hqd]
        have he : q + lam * p = q * (1 + lam * s) := by linear_combination (-lam) * hs
        rw [he]
        refine ⟨mul_ne_zero hq hd, ?_⟩
        field_simp
        linear_combination lam * hs
    | @right s _ ih =>
      obtain ⟨l, hq, hs⟩ := ih
      by_cases hl : lam = 0
      · exact ⟨[], by simp [edgePair, hl]⟩
      · refine ⟨false :: l, ?_⟩
        simp only [edgePair, map_add, map_mul, aeval_X]
        refine ⟨mul_ne_zero hl hq, ?_⟩
        field_simp
        linear_combination hs
  · rintro ⟨l, hq, ht⟩
    induction l generalizing t with
    | nil =>
      simp only [edgePair, map_one, mul_one] at ht
      exact ht ▸ EdgeVertex.root
    | cons b l ih =>
      set p := aeval lam (edgePair (R := R) l).1 with hp
      set q := aeval lam (edgePair (R := R) l).2 with hqd
      cases b with
      | true =>
        simp only [edgePair, map_add, map_mul, aeval_X, ← hp, ← hqd] at hq ht
        by_cases h0 : q = 0
        · rw [h0, zero_add] at hq ht
          have : t = 1 := by
            exact mul_right_cancel₀ hq (ht.trans (one_mul _).symm)
          exact this ▸ EdgeVertex.root
        · have hv := (ih (t := p / q) h0 (div_mul_cancel₀ p h0)).left
          have hd : 1 + lam * (p / q) = (q + lam * p) / q := by field_simp
          have ht' : t = lam * p / (q + lam * p) := by
            field_simp
            linear_combination ht
          rw [hd] at hv
          convert hv using 1
          rw [ht']
          field_simp
      | false =>
        simp only [edgePair, map_add, map_mul, aeval_X, ← hp, ← hqd] at hq ht
        have hl : lam ≠ 0 := left_ne_zero_of_mul hq
        have h0 : q ≠ 0 := right_ne_zero_of_mul hq
        have hv := (ih (t := p / q) h0 (div_mul_cancel₀ p h0)).right
        convert hv using 1
        field_simp
        linear_combination ht

/-- Both polynomials of a word of length `n` have degree at most `n` and coefficient `1` at
`X ^ n`. -/
theorem edgePair_natDegree_le_and_coeff {R : Type*} [Semiring R] (l : List Bool) :
    ((edgePair (R := R) l).1.natDegree ≤ l.length ∧
        (edgePair (R := R) l).1.coeff l.length = 1) ∧
      (edgePair (R := R) l).2.natDegree ≤ l.length ∧
        (edgePair (R := R) l).2.coeff l.length = 1 := by
  induction l with
  | nil => simp [edgePair]
  | cons b l ih =>
    obtain ⟨⟨hP, hP1⟩, hQ, hQ1⟩ := ih
    have hXP : (X * (edgePair (R := R) l).1).natDegree ≤ l.length + 1 :=
      natDegree_mul_le.trans (by rw [add_comm]; gcongr; exact natDegree_X_le)
    have hXQ : (X * (edgePair (R := R) l).2).natDegree ≤ l.length + 1 :=
      natDegree_mul_le.trans (by rw [add_comm]; gcongr; exact natDegree_X_le)
    have hP0 : (edgePair (R := R) l).1.coeff (l.length + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have hQ0 : (edgePair (R := R) l).2.coeff (l.length + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    cases b with
    | true =>
      simp only [edgePair, List.length_cons, coeff_add, coeff_X_mul, hP1, hQ0, zero_add]
      exact ⟨⟨hXP, trivial⟩, natDegree_add_le_of_degree_le (by omega) hXP, trivial⟩
    | false =>
      simp only [edgePair, List.length_cons, coeff_add, coeff_X_mul, hQ1, hP0, add_zero]
      exact ⟨⟨natDegree_add_le_of_degree_le hXQ (by omega), trivial⟩, hXQ, trivial⟩

/-- In a semiring, at an element `x` with `x + 1 = 0` the pair of values of a word is `(1, 1)`,
`(x, 0)` or `(0, x)`. -/
theorem edgePair_eval_of_add_one_eq_zero {R : Type*} [Semiring R] {x : R} (hx : x + 1 = 0)
    (l : List Bool) :
    ((edgePair l).1.eval x = 1 ∧ (edgePair l).2.eval x = 1) ∨
      ((edgePair l).1.eval x = x ∧ (edgePair l).2.eval x = 0) ∨
      ((edgePair l).1.eval x = 0 ∧ (edgePair l).2.eval x = x) := by
  have hxx : x * x = 1 := by
    calc x * x = x * x + (x + 1) := by rw [hx, add_zero]
      _ = x * (x + 1) + 1 := by rw [mul_add, mul_one, add_assoc]
      _ = 1 := by rw [hx, mul_zero, zero_add]
  have h1x : 1 + x = 0 := by rw [add_comm, hx]
  induction l with
  | nil => simp [edgePair]
  | cons b l ih =>
    cases b <;>
    · simp only [edgePair, eval_add, X_mul, eval_mul_X]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
        simp [hxx, hx, h1x]

/-- For a word of length `n`, the reflections of the two polynomials at degree `n` sum to
`2 ^ (n + 1)` at `2`. -/
theorem edgePair_reflect_eval_two {R : Type*} [Semiring R] (l : List Bool) :
    ((edgePair (R := R) l).1.reflect l.length).eval 2 +
      ((edgePair (R := R) l).2.reflect l.length).eval 2 = 2 ^ (l.length + 1) := by
  induction l with
  | nil => simp [edgePair]; norm_num
  | cons b l ih =>
    obtain ⟨⟨hP, -⟩, hQ, -⟩ := edgePair_natDegree_le_and_coeff (R := R) l
    have hX : ∀ p : R[X], p.natDegree ≤ l.length →
        reflect (l.length + 1) (X * p) = reflect l.length p := by
      intro p hp
      rw [add_comm, reflect_mul _ _ natDegree_X_le hp]
      simp
    have hS : ∀ p : R[X], p.natDegree ≤ l.length →
        (reflect (l.length + 1) p).eval 2 = (reflect l.length p).eval 2 * 2 := by
      intro p hp
      rw [← mul_one p, reflect_mul _ _ hp (natDegree_one.trans_le zero_le_one), mul_one]
      simp
    cases b with
    | true =>
      simp only [edgePair, List.length_cons, reflect_add, eval_add, hX _ hP, hS _ hQ]
      rw [pow_succ, ← ih, mul_two, mul_two]
      abel
    | false =>
      simp only [edgePair, List.length_cons, reflect_add, eval_add, hX _ hQ, hS _ hP]
      rw [pow_succ, ← ih, mul_two, mul_two]
      abel

/-- Over a ring, `C a * Q_l - C b * P_l` is the zero polynomial exactly when `a = b` and either
`l` is empty or `a = 0`. -/
theorem edgePair_sub_eq_zero_iff {A : Type*} [Ring A] {a b : A} {l : List Bool} :
    C a * (edgePair l).2 - C b * (edgePair l).1 = 0 ↔ a = b ∧ (l = [] ∨ a = 0) := by
  constructor
  · intro h
    have hab : a = b := by
      have := congrArg (coeff · l.length) h
      simp only [coeff_sub, coeff_C_mul, coeff_zero,
        (edgePair_natDegree_le_and_coeff (R := A) l).1.2,
        (edgePair_natDegree_le_and_coeff (R := A) l).2.2, mul_one] at this
      exact sub_eq_zero.mp this
    subst hab
    refine ⟨rfl, ?_⟩
    cases l with
    | nil => exact Or.inl rfl
    | cons c l =>
      right
      obtain ⟨⟨-, hP1⟩, -, hQ1⟩ := edgePair_natDegree_le_and_coeff (R := A) l
      cases c with
      | true =>
        have e : C a * (edgePair (true :: l)).2 - C a * (edgePair (R := A) (true :: l)).1 =
            C a * (edgePair l).2 := by simp only [edgePair]; noncomm_ring
        have := congrArg (coeff · l.length) (e.symm.trans h)
        simpa [coeff_C_mul, hQ1] using this
      | false =>
        have e : C a * (edgePair (false :: l)).2 - C a * (edgePair (R := A) (false :: l)).1 =
            -(C a * (edgePair l).1) := by simp only [edgePair]; noncomm_ring
        have := congrArg (coeff · l.length) (e.symm.trans h)
        simpa [coeff_C_mul, hP1] using this
  · rintro ⟨rfl, h | rfl⟩
    · subst h; simp [edgePair]
    · simp

/-- Over a commutative ring, let `M` divide `N = C a * Q_l - C b * P_l` for a word `l` of length
`n`. Then the pair of values of `(P_l, Q_l)` at `-1` is `(1, 1)`, `(-1, 0)` or `(0, -1)`, and
`M(-1)` divides `a - b`, `b` or `a` respectively. When the leading coefficient of `M` is a
non-zero-divisor, it divides `a - b`; when moreover `N ≠ 0`, the degree of `M` is at most `n`, and
less than `n` when `a = b`; and the reverse of `M` at `2` divides
`2 ^ (n + 1) * a - (a + b) * (reflect n P_l)(2)`. -/
theorem dvd_of_dvd_edgePair {A : Type*} [CommRing A] {M : A[X]} {a b : A} {l : List Bool}
    (h : M ∣ C a * (edgePair l).2 - C b * (edgePair l).1) :
    (((edgePair (R := A) l).1.eval (-1) = 1 ∧ (edgePair (R := A) l).2.eval (-1) = 1 ∧
          M.eval (-1) ∣ a - b) ∨
        ((edgePair (R := A) l).1.eval (-1) = -1 ∧ (edgePair (R := A) l).2.eval (-1) = 0 ∧
          M.eval (-1) ∣ b) ∨
        ((edgePair (R := A) l).1.eval (-1) = 0 ∧ (edgePair (R := A) l).2.eval (-1) = -1 ∧
          M.eval (-1) ∣ a)) ∧
      (M.leadingCoeff ∈ nonZeroDivisors A →
        M.leadingCoeff ∣ a - b ∧
          (C a * (edgePair l).2 - C b * (edgePair l).1 ≠ 0 →
            M.natDegree ≤ l.length ∧ (a = b → M.natDegree < l.length)) ∧
          M.reverse.eval 2 ∣
            2 ^ (l.length + 1) * a - (a + b) * ((edgePair l).1.reflect l.length).eval 2) := by
  have hstrict : a = b → C a * (edgePair (R := A) l).2 - C b * (edgePair l).1 ≠ 0 →
      (C a * (edgePair (R := A) l).2 - C b * (edgePair l).1).natDegree < l.length := by
    rintro rfl hN
    cases l with
    | nil => exact absurd (by simp [edgePair]) hN
    | cons c l =>
      obtain ⟨⟨hP', -⟩, hQ', -⟩ := edgePair_natDegree_le_and_coeff (R := A) l
      cases c with
      | true =>
        have e : C a * (edgePair (true :: l)).2 - C a * (edgePair (R := A) (true :: l)).1 =
            C a * (edgePair l).2 := by simp only [edgePair]; ring
        rw [e, List.length_cons]
        exact Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans hQ')
      | false =>
        have e : C a * (edgePair (false :: l)).2 - C a * (edgePair (R := A) (false :: l)).1 =
            -(C a * (edgePair l).1) := by simp only [edgePair]; ring
        rw [e, natDegree_neg, List.length_cons]
        exact Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans hP')
  obtain ⟨⟨hP, hP1⟩, hQ, hQ1⟩ := edgePair_natDegree_le_and_coeff (R := A) l
  have h2 := edgePair_reflect_eval_two (R := A) l
  set n := l.length
  set P := (edgePair (R := A) l).1
  set Q := (edgePair (R := A) l).2
  set N := C a * Q - C b * P
  have hNdeg : N.natDegree ≤ n :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hQ)
      ((natDegree_C_mul_le _ _).trans hP))
  have hNn : N.coeff n = a - b := by
    simp only [N, coeff_sub, coeff_C_mul, hP1, hQ1, mul_one]
  have hNr : (N.reflect n).eval 2 = 2 ^ (n + 1) * a - (a + b) * (P.reflect n).eval 2 := by
    simp only [N, reflect_sub, reflect_C_mul, eval_sub, eval_mul, eval_C]
    rw [← h2]
    ring
  have hd : M.eval (-1) ∣ N.eval (-1) := eval_dvd h
  obtain ⟨K, hK⟩ := h
  refine ⟨?_, ?_⟩
  · have hm : (-1 : A) + 1 = 0 := neg_add_cancel 1
    simp only [N, eval_sub, eval_mul, eval_C] at hd
    rcases edgePair_eval_of_add_one_eq_zero hm l with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, mul_one, mul_one] at hd
      exact Or.inl ⟨h1, h2, hd⟩
    · rw [h1, h2, mul_zero, zero_sub, mul_neg_one, neg_neg] at hd
      exact Or.inr (Or.inl ⟨h1, h2, hd⟩)
    · rw [h1, h2, mul_zero, sub_zero, mul_neg_one, dvd_neg] at hd
      exact Or.inr (Or.inr ⟨h1, h2, hd⟩)
  · intro hM
    by_cases hK0 : K = 0
    · rw [hK0, mul_zero] at hK
      have hab : a - b = 0 := by rw [← hNn, hK, coeff_zero]
      refine ⟨hab ▸ dvd_zero _, fun hN => absurd hK hN, ?_⟩
      rw [← hNr, hK, reflect_zero, eval_zero]
      exact dvd_zero _
    · have hlc : M.leadingCoeff * K.leadingCoeff ≠ 0 := fun h0 =>
        leadingCoeff_ne_zero.mpr hK0 ((mem_nonZeroDivisors_iff.mp hM).1 _ h0)
      have hMK : M.natDegree + K.natDegree = N.natDegree := by
        rw [hK, natDegree_mul' hlc]
      have hKd : K.natDegree ≤ n - M.natDegree := by omega
      have hn : M.natDegree + (n - M.natDegree) = n := by omega
      refine ⟨⟨K.coeff (n - M.natDegree), ?_⟩,
        fun hN => ⟨by omega, fun hab => by have := hstrict hab hN; omega⟩, ?_⟩
      · rw [← hNn, hK, ← hn, coeff_mul_add_eq_of_natDegree_le le_rfl hKd, hn]
        rfl
      · refine ⟨(K.reflect (n - M.natDegree)).eval 2, ?_⟩
        rw [← hNr, hK, ← hn, reflect_mul _ _ le_rfl hKd, eval_mul, hn]
        rfl

end D5.S3.Quantum.AURICOmega.Subdivision.EdgeWordPair
