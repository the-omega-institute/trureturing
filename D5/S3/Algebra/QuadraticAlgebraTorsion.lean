/- GID: D5/S3/Algebra/QuadraticAlgebraTorsion
   generality: G
   mirror-B: D5/B/S3/Algebra/QuadraticAlgebraTorsion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite orders in quadratic algebras are 1, 2, 3, 4, 6, read off from trace and norm. -/

import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.CharP.Algebra
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
Let `R` be a commutative ring with torsion-free additive group in which the integers are
integrally closed, and let `ω² = a + bω` define a quadratic algebra over `R`. An element of
finite order in this algebra is `1`, `-1`, an involution of trace `0` and norm `-1`, or has norm
`1` and trace `-1`, `0` or `1`. Over a field the discriminant `b² + 4a` decides which orders
occur. Split algebras and algebras with nilpotents are included.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Algebra.QuadraticAlgebraTorsion

open QuadraticAlgebra

section Ring

variable {R : Type*} [CommRing R] {a b : R}

/-- If `z² = tz - 1` for an integer `t` of absolute value at least two, the powers of `z` are
`uz - v` with integers `|v| < |u|`. -/
private theorem exists_pow_eq {A : Type*} [CommRing A] {z : A} {t : ℤ} (ht : 2 ≤ |t|)
    (h : z ^ 2 = t * z - 1) (k : ℕ) :
    ∃ u v : ℤ, |v| < |u| ∧ z ^ (k + 1) = u * z - v := by
  induction k with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨u, v, huv, hk⟩ := ih
    refine ⟨u * t - v, u, ?_, ?_⟩
    · have h1 : |u * t| - |v| ≤ |u * t - v| := abs_sub_abs_le_abs_sub _ _
      rw [abs_mul] at h1
      nlinarith [abs_nonneg u]
    · rw [pow_succ, hk]
      push_cast
      linear_combination (u : A) * h

private theorem sq_eq {z : QuadraticAlgebra R a b} {t n : ℤ} (ht : trace z = t)
    (hn : norm z = n) : z ^ 2 = t * z - n := by
  rw [sq_eq_trace_smul_sub_norm, ht, hn, Algebra.smul_def, map_intCast, map_intCast]

section TorsionFree

variable [IsAddTorsionFree R]

private theorem eq_zero_of_intCast_mul {m : ℤ} (hm : m ≠ 0) {x : R} (h : (m : R) * x = 0) :
    x = 0 := by
  rw [← zsmul_eq_mul] at h
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_right hm).mp h

/-- A norm-one element of finite order whose integral trace has absolute value at least two is
a scalar. -/
private theorem im_eq_zero {z : QuadraticAlgebra R a b} {t : ℤ} (ht : trace z = t)
    (hn : norm z = 1) (h2 : 2 ≤ |t|) (hz : IsOfFinOrder z) : z.im = 0 := by
  obtain ⟨m, hm, hpow⟩ := hz.exists_pow_eq_one
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
  obtain ⟨u, v, huv, hk⟩ := exists_pow_eq (z := z) h2
    (by simpa using sq_eq (n := 1) ht (by simpa using hn)) k
  rw [zero_add, hk] at hpow
  have him := congrArg im hpow
  simp only [im_sub, im_mul, re_intCast, im_intCast, im_one, zero_mul, mul_zero, add_zero,
    sub_zero] at him
  exact eq_zero_of_intCast_mul (abs_pos.mp ((abs_nonneg v).trans_lt huv)) him

private theorem intCast_inj [Nontrivial R] {m k : ℤ} (h : (m : R) = k) : m = k := by
  by_contra hne
  exact one_ne_zero (α := R)
    (eq_zero_of_intCast_mul (sub_ne_zero.mpr hne) (by push_cast; linear_combination h))

/-- Finite order from an integral trace and an integral norm, over any commutative ring with
torsion-free additive group. -/
theorem isOfFinOrder_iff_of_trace_norm {z : QuadraticAlgebra R a b} {t n : ℤ}
    (ht : trace z = t) (hn : norm z = n) :
    IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨ (n = -1 ∧ t = 0) ∨
      (n = 1 ∧ (t = -1 ∨ t = 0 ∨ t = 1)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.elim z 1]
  have hsq := sq_eq ht hn
  constructor
  · intro hz
    have hunit : n = 1 ∨ n = -1 := by
      obtain ⟨m, hm, hpow⟩ := hz.exists_pow_eq_one
      have h := congrArg norm hpow
      rw [map_pow, hn, map_one] at h
      have h' : n ^ m = 1 := intCast_inj (R := R) (by push_cast; exact h)
      exact Int.isUnit_iff.mp (IsUnit.of_pow_eq_one h' hm.ne')
    have ht' := ht
    have hn' := hn
    rw [trace_def] at ht'
    rw [norm_def] at hn'
    rcases hunit with rfl | rfl
    · rcases le_or_gt 2 |t| with h2 | h2
      · have him := im_eq_zero ht (by simpa using hn) h2 hz
        rw [him] at ht' hn'
        have h4 : (t - 2) * (t + 2) = 0 := intCast_inj (R := R) (by
          push_cast at hn' ⊢
          linear_combination 4 * hn' - (t + 2 * z.re) * ht')
        have key (e : ℤ) (he : t = 2 * e) : z.re = e := by
          refine sub_eq_zero.mp (eq_zero_of_intCast_mul (R := R) two_ne_zero ?_)
          rw [he] at ht'
          push_cast at ht' ⊢
          linear_combination ht'
        rcases mul_eq_zero.mp h4 with h | h
        · left
          ext
          · simpa using key 1 (by omega)
          · simpa using him
        · right; left
          ext
          · simpa using key (-1) (by omega)
          · simpa using him
      · rw [abs_lt] at h2
        exact .inr (.inr (.inr ⟨rfl, by omega⟩))
    · by_cases h0 : t = 0
      · exact .inr (.inr (.inl ⟨rfl, h0⟩))
      exfalso
      have hi : (z ^ 2).im = t * z.im := by
        rw [hsq]; simp
      have htr : trace (z ^ 2) = ((t ^ 2 + 2 : ℤ) : R) := by
        rw [hsq, map_sub, trace_intCast, ← map_intCast (algebraMap R (QuadraticAlgebra R a b)),
          ← Algebra.smul_def, map_smul, ht]
        push_cast
        rw [smul_eq_mul]
        ring
      have h := im_eq_zero htr (by rw [map_pow, hn]; simp)
        (by rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg t]) (hz.pow (n := 2))
      rw [hi] at h
      have him := eq_zero_of_intCast_mul h0 h
      rw [him] at ht' hn'
      have h4 : t ^ 2 = -4 := intCast_inj (R := R) (by
        push_cast at hn' ⊢
        linear_combination 4 * hn' - (t + 2 * z.re) * ht')
      nlinarith [sq_nonneg t]
  · rw [isOfFinOrder_iff_pow_eq_one]
    rintro (rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩)
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨2, two_pos, by simp⟩
    · exact ⟨2, two_pos, by simpa using hsq⟩
    · push_cast at hsq
      exact ⟨3, by norm_num, by linear_combination (z - 1) * hsq⟩
    · push_cast at hsq
      exact ⟨4, by norm_num, by linear_combination (z ^ 2 - 1) * hsq⟩
    · push_cast at hsq
      exact ⟨6, by norm_num, by linear_combination (z ^ 3 - 1) * (z + 1) * hsq⟩

/-- Norm and trace determine the exact order in the four nonscalar cases. -/
private theorem orderOf_of_trace_norm [Nontrivial R] {z : QuadraticAlgebra R a b} :
    (norm z = -1 ∧ trace z = 0 → orderOf z = 2) ∧
    (norm z = 1 ∧ trace z = -1 → orderOf z = 3) ∧
    (norm z = 1 ∧ trace z = 0 → orderOf z = 4) ∧
    (norm z = 1 ∧ trace z = 1 → orderOf z = 6) := by
  have hne (e k : ℤ) (h : trace z = k) (hk : k ≠ 2 * e) : z ≠ e := by
    rintro rfl
    rw [trace_intCast] at h
    exact hk (intCast_inj (R := R) (by push_cast; exact h.symm))
  refine ⟨fun ⟨hn, ht⟩ => ?_, fun ⟨hn, ht⟩ => ?_, fun ⟨hn, ht⟩ => ?_, fun ⟨hn, ht⟩ => ?_⟩
  · have hsq := sq_eq (t := 0) (n := -1) (by simpa using ht) (by simpa using hn)
    push_cast at hsq
    exact orderOf_eq_prime (by linear_combination hsq)
      (by simpa using hne 1 0 (by simpa using ht) (by norm_num))
  · have hsq := sq_eq (t := -1) (n := 1) (by simpa using ht) (by simpa using hn)
    push_cast at hsq
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by linear_combination (z - 1) * hsq)
      (by simpa using hne 1 (-1) (by simpa using ht) (by norm_num))
  · have hsq := sq_eq (t := 0) (n := 1) (by simpa using ht) (by simpa using hn)
    push_cast at hsq
    refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h => ?_) ?_
    · have h2 : ((2 : ℤ) : QuadraticAlgebra R a b) = 0 := by
        push_cast; linear_combination hsq - h
      have h2' := congrArg re h2
      rw [re_intCast, re_zero] at h2'
      exact absurd (intCast_inj (R := R) (m := 2) (k := 0) (by simpa using h2')) (by norm_num)
    · norm_num; linear_combination (z ^ 2 - 1) * hsq
  · have hsq := sq_eq (t := 1) (n := 1) (by simpa using ht) (by simpa using hn)
    push_cast at hsq
    refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
      (by linear_combination (z ^ 3 - 1) * (z + 1) * hsq) (fun p hp hd h => ?_)
    have hp' : p = 2 ∨ p = 3 := by
      have : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
      interval_cases p <;> revert hp hd <;> decide
    rcases hp' with rfl | rfl
    · norm_num at h
      have h2 : ((2 : ℤ) : QuadraticAlgebra R a b) = 0 := by
        push_cast; linear_combination (z + 1) * hsq - h
      have h2' := congrArg re h2
      rw [re_intCast, re_zero] at h2'
      exact absurd (intCast_inj (R := R) (m := 2) (k := 0) (by simpa using h2')) (by norm_num)
    · norm_num at h
      exact hne 2 1 (by simpa using ht) (by norm_num)
        (by push_cast; linear_combination h - hsq)

private theorem orderOf_neg_one' [Nontrivial R] : orderOf (-1 : QuadraticAlgebra R a b) = 2 := by
  refine orderOf_eq_prime (by simp) (fun h => ?_)
  have h' := congrArg re h
  exact absurd (intCast_inj (R := R) (m := -1) (k := 1) (by simpa using h')) (by norm_num)

section IntegrallyClosed

variable [IsIntegrallyClosedIn ℤ R]

omit [IsAddTorsionFree R] in
/-- An element of finite order has integral trace and norm. -/
private theorem exists_trace_norm {z : QuadraticAlgebra R a b} (hz : IsOfFinOrder z) :
    ∃ t n : ℤ, trace z = t ∧ norm z = n := by
  obtain ⟨m, hm, hpow⟩ := hz.exists_pow_eq_one
  have h1 : IsIntegral ℤ z := .of_pow hm (hpow ▸ isIntegral_one)
  have h2 : IsIntegral ℤ (star z) :=
    .of_pow hm (by rw [← star_pow, hpow, star_one]; exact isIntegral_one)
  obtain ⟨t, ht⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (R := ℤ) (x := trace z)
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ R (QuadraticAlgebra R a b))
      algebraMap_injective |>.mp
      (algebraMap_trace_eq_add_star (z := z) ▸ h1.add h2))
  obtain ⟨n, hn⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (R := ℤ) (x := norm z)
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ R (QuadraticAlgebra R a b))
      algebraMap_injective |>.mp
      (algebraMap_norm_eq_mul_star z ▸ h1.mul h2))
  exact ⟨t, n, by simpa using ht.symm, by simpa using hn.symm⟩

/-- The elements of finite order of a quadratic algebra, when the integers are integrally closed
in the torsion-free base ring. -/
theorem isOfFinOrder_iff (z : QuadraticAlgebra R a b) :
    IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨ (norm z = -1 ∧ trace z = 0) ∨
      (norm z = 1 ∧ (trace z = -1 ∨ trace z = 0 ∨ trace z = 1)) := by
  constructor
  · intro hz
    obtain ⟨t, n, ht, hn⟩ := exists_trace_norm hz
    rcases (isOfFinOrder_iff_of_trace_norm ht hn).mp hz with h | h | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ <;> simp_all
  · rintro (h | h | ⟨hn, ht⟩ | ⟨hn, ht | ht | ht⟩)
    · exact (isOfFinOrder_iff_of_trace_norm (t := 2) (n := 1) (by simp [h])
        (by simp [h])).mpr (.inl h)
    · exact (isOfFinOrder_iff_of_trace_norm (t := -2) (n := 1) (by simp [h])
        (by simp [h])).mpr (.inr (.inl h))
    · exact (isOfFinOrder_iff_of_trace_norm (t := 0) (n := -1) (by simp [ht])
        (by simp [hn])).mpr (by simp)
    · exact (isOfFinOrder_iff_of_trace_norm (t := -1) (n := 1) (by simp [ht])
        (by simp [hn])).mpr (by simp)
    · exact (isOfFinOrder_iff_of_trace_norm (t := 0) (n := 1) (by simp [ht])
        (by simp [hn])).mpr (by simp)
    · exact (isOfFinOrder_iff_of_trace_norm (t := 1) (n := 1) (by simp [ht])
        (by simp [hn])).mpr (by simp)

/-- The possible orders in a quadratic algebra, read off from norm and trace. -/
theorem orderOf_classification (z : QuadraticAlgebra R a b) :
    (orderOf z = 2 ↔ z = -1 ∨ (norm z = -1 ∧ trace z = 0)) ∧
    (orderOf z = 3 ↔ norm z = 1 ∧ trace z = -1) ∧
    (orderOf z = 4 ↔ norm z = 1 ∧ trace z = 0) ∧
    (orderOf z = 6 ↔ norm z = 1 ∧ trace z = 1) ∧
    (orderOf z = 0 ∨ orderOf z = 1 ∨ orderOf z = 2 ∨ orderOf z = 3 ∨ orderOf z = 4 ∨
      orderOf z = 6) := by
  have : Nontrivial R := (IsIntegralClosure.algebraMap_injective ℤ ℤ R).nontrivial
  obtain ⟨h2, h3, h4, h6⟩ := orderOf_of_trace_norm (z := z)
  have hm : z = -1 → orderOf z = 2 := fun h => h ▸ orderOf_neg_one'
  by_cases hz : IsOfFinOrder z
  · rcases (isOfFinOrder_iff z).mp hz with h | h | h | ⟨hn, h | h | h⟩
    · have h1 : orderOf z = 1 := orderOf_eq_one_iff.mpr h
      grind
    all_goals grind
  · rw [← orderOf_eq_zero_iff] at hz
    grind

end IntegrallyClosed
end TorsionFree
end Ring

section Field

variable {K : Type*} [Field K] [IsIntegrallyClosedIn ℤ K] {a b : K}

private theorem charZero (K : Type*) [Field K] [IsIntegrallyClosedIn ℤ K] : CharZero K :=
  charZero_of_injective_algebraMap (IsIntegralClosure.algebraMap_injective ℤ ℤ K)

/-- An integer that is not a square of an integer is not a square in the base field. -/
private theorem sq_ne_intCast {c : ℤ} (hc : ∀ m : ℤ, m ^ 2 ≠ c) (x : K) : x ^ 2 ≠ c := by
  have := charZero K
  intro h
  obtain ⟨m, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (R := ℤ) (x := x)
    (.of_pow two_pos (h ▸ isIntegral_algebraMap (R := ℤ) (x := c)))
  exact hc m (Int.cast_injective (α := K) (by simpa using h))

private theorem three (m : ℤ) : m ^ 2 ≠ 3 := by
  intro h
  have : |m| < 2 := by rw [← sq_lt_sq₀ (abs_nonneg m) two_pos.le, sq_abs]; omega
  rw [abs_lt] at this
  obtain ⟨h1, h2⟩ := this
  interval_cases m <;> norm_num at h

private theorem twelve (m : ℤ) : m ^ 2 ≠ 12 := by
  intro h
  have : |m| < 4 := by rw [← sq_lt_sq₀ (abs_nonneg m) (by norm_num), sq_abs]; omega
  rw [abs_lt] at this
  obtain ⟨h1, h2⟩ := this
  interval_cases m <;> norm_num at h

/-- The discriminant decides which finite orders occur over a field. -/
theorem exists_orderOf_iff (a b : K) :
    ((∃ z : QuadraticAlgebra K a b, orderOf z = 4) ↔ ∃ s : K, s ≠ 0 ∧ s ^ 2 = -discr a b) ∧
    ((∃ z : QuadraticAlgebra K a b, orderOf z = 3) ↔ ∃ s : K, s ≠ 0 ∧ s ^ 2 = -3 * discr a b) ∧
    ((∃ z : QuadraticAlgebra K a b, orderOf z = 6) ↔ ∃ s : K, s ≠ 0 ∧ s ^ 2 = -3 * discr a b) ∧
    ((∃ z : QuadraticAlgebra K a b, orderOf z = 2 ∧ z ≠ -1) ↔
      ∃ s : K, s ≠ 0 ∧ s ^ 2 = discr a b) := by
  have := charZero K
  have root {z : QuadraticAlgebra K a b} {e m c : K} (he : e ≠ 0) (hc : c ^ 2 = -m * e)
      (hc0 : c ≠ 0) (h : trace z ^ 2 - 4 * norm z = e) :
      ∃ s : K, s ≠ 0 ∧ s ^ 2 = -m * discr a b := by
    have hd := im_sq_mul_discr z
    rw [h] at hd
    have hy : z.im ≠ 0 := by
      intro hy
      rw [hy] at hd
      exact he (by linear_combination -hd)
    refine ⟨c / z.im, div_ne_zero hc0 hy, ?_⟩
    field_simp
    linear_combination hc + m * hd
  have build {s m n t c : K} (hs : s ≠ 0) (hsm : s ^ 2 = -m * discr a b)
      (hc : c ^ 2 = -m * (t ^ 2 - 4 * n)) (hm : m ≠ 0) :
      norm (⟨(t - b * (c / s)) / 2, c / s⟩ : QuadraticAlgebra K a b) = n ∧
      trace (⟨(t - b * (c / s)) / 2, c / s⟩ : QuadraticAlgebra K a b) = t := by
    rw [discr_def] at hsm
    constructor
    · rw [norm_def]
      field_simp
      apply mul_left_cancel₀ hm
      linear_combination s ^ 2 * hc - c ^ 2 * hsm
    · rw [trace_def]
      ring
  refine ⟨⟨fun ⟨z, hz⟩ => ?_, fun ⟨s, hs, hsq⟩ => ?_⟩, ⟨fun ⟨z, hz⟩ => ?_, fun ⟨s, hs, hsq⟩ => ?_⟩,
    ⟨fun ⟨z, hz⟩ => ?_, fun ⟨s, hs, hsq⟩ => ?_⟩, ⟨fun ⟨z, hz, hz1⟩ => ?_, fun ⟨s, hs, hsq⟩ => ?_⟩⟩
  · obtain ⟨hn, ht⟩ := (orderOf_classification z).2.2.1.mp hz
    simpa using root (z := z) (e := -4) (m := 1) (c := 2) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hn, ht]; norm_num)
  · exact ⟨_, (orderOf_classification _).2.2.1.mpr (build (m := 1) (n := 1) (t := 0) (c := 2) hs
      (by simpa using hsq) (by norm_num) (by norm_num))⟩
  · obtain ⟨hn, ht⟩ := (orderOf_classification z).2.1.mp hz
    exact root (z := z) (e := -3) (m := 3) (c := 3) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hn, ht]; norm_num)
  · exact ⟨_, (orderOf_classification _).2.1.mpr (build (m := 3) (n := 1) (t := -1) (c := 3) hs
      hsq (by norm_num) (by norm_num))⟩
  · obtain ⟨hn, ht⟩ := (orderOf_classification z).2.2.2.1.mp hz
    exact root (z := z) (e := -3) (m := 3) (c := 3) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hn, ht]; norm_num)
  · exact ⟨_, (orderOf_classification _).2.2.2.1.mpr (build (m := 3) (n := 1) (t := 1) (c := 3) hs
      hsq (by norm_num) (by norm_num))⟩
  · obtain ⟨hn, ht⟩ := ((orderOf_classification z).1.mp hz).resolve_left hz1
    simpa using root (z := z) (e := 4) (m := -1) (c := 2) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hn, ht]; norm_num)
  · have h := build (m := -1) (n := -1) (t := 0) (c := 2) hs
      (by simpa using hsq) (by norm_num) (by norm_num)
    refine ⟨_, (orderOf_classification _).1.mpr (.inr h), fun h' => ?_⟩
    have ht := h.2
    rw [h', map_neg, trace_one] at ht
    norm_num at ht

/-- When `-discr a b` is a nonzero square `s²`, the elements of finite order are `±1` and
`±(2ω - b) / s`. -/
theorem isOfFinOrder_iff_of_sq_eq_neg_discr {s : K} (hs : s ≠ 0) (hsq : s ^ 2 = -discr a b)
    (z : QuadraticAlgebra K a b) :
    IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨ z = ⟨-b / s, 2 / s⟩ ∨ z = -⟨-b / s, 2 / s⟩ := by
  have := charZero K
  have hd := im_sq_mul_discr z
  rw [isOfFinOrder_iff]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro (⟨hn, ht⟩ | ⟨hn, ht | ht | ht⟩) <;> rw [hn, ht] at hd
    · exact (sq_ne_intCast (c := -4) (fun m => by nlinarith [sq_nonneg m]) (s * z.im)
        (by push_cast; linear_combination z.im ^ 2 * hsq - hd)).elim
    · exact (sq_ne_intCast three (s * z.im)
        (by push_cast; linear_combination z.im ^ 2 * hsq - hd)).elim
    · have h : (s * z.im - 2) * (s * z.im + 2) = 0 := by
        linear_combination z.im ^ 2 * hsq - hd
      rw [trace_def] at ht
      rcases mul_eq_zero.mp h with h | h
      · have hi : z.im = 2 / s := by field_simp; linear_combination h
        refine .inl (QuadraticAlgebra.ext ?_ hi)
        rw [hi] at ht
        field_simp at ht ⊢
        linear_combination ht / 2
      · have hi : z.im = -(2 / s) := by field_simp; linear_combination h
        refine .inr (QuadraticAlgebra.ext ?_ hi)
        rw [hi] at ht
        simp only [re_neg]
        field_simp at ht ⊢
        linear_combination ht / 2
    · exact (sq_ne_intCast three (s * z.im)
        (by push_cast; linear_combination z.im ^ 2 * hsq - hd)).elim
  · have hn : norm (⟨-b / s, 2 / s⟩ : QuadraticAlgebra K a b) = 1 := by
      rw [discr_def] at hsq
      rw [norm_def]
      field_simp
      linear_combination -hsq
    have ht : trace (⟨-b / s, 2 / s⟩ : QuadraticAlgebra K a b) = 0 := by
      rw [trace_def]
      ring
    rintro (rfl | rfl)
    · exact .inr ⟨hn, .inr (.inl ht)⟩
    · exact .inr ⟨by rw [norm_neg, hn], .inr (.inl (by rw [map_neg, ht, neg_zero]))⟩

/-- When `-3 * discr a b` is a nonzero square `s²`, the elements of finite order are `±1` and the
four elements with trace `±1` and `ω`-coordinate `±3 / s`. -/
theorem isOfFinOrder_iff_of_sq_eq_neg_three_mul_discr {s : K} (hs : s ≠ 0)
    (hsq : s ^ 2 = -3 * discr a b) (z : QuadraticAlgebra K a b) :
    IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨
      ((trace z = 1 ∨ trace z = -1) ∧ (z.im = 3 / s ∨ z.im = -(3 / s))) := by
  have := charZero K
  have hd := im_sq_mul_discr z
  rw [isOfFinOrder_iff]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · have im (h : (s * z.im - 3) * (s * z.im + 3) = 0) : z.im = 3 / s ∨ z.im = -(3 / s) := by
      rcases mul_eq_zero.mp h with h | h
      · left; field_simp; linear_combination h
      · right; field_simp; linear_combination h
    rintro (⟨hn, ht⟩ | ⟨hn, ht | ht | ht⟩) <;> rw [hn, ht] at hd
    · exact (sq_ne_intCast (c := -12) (fun m => by nlinarith [sq_nonneg m]) (s * z.im)
        (by push_cast; linear_combination z.im ^ 2 * hsq - 3 * hd)).elim
    · exact ⟨.inr ht, im (by linear_combination z.im ^ 2 * hsq - 3 * hd)⟩
    · exact (sq_ne_intCast twelve (s * z.im)
        (by push_cast; linear_combination z.im ^ 2 * hsq - 3 * hd)).elim
    · exact ⟨.inl ht, im (by linear_combination z.im ^ 2 * hsq - 3 * hd)⟩
  · rintro ⟨ht, hi⟩
    have h2 : z.im ^ 2 * discr a b = -3 := by
      have : z.im ^ 2 * s ^ 2 = 9 := by
        rcases hi with hi | hi <;> rw [hi] <;> field_simp <;> norm_num
      rw [hsq] at this
      linear_combination -this / 3
    have ht2 : trace z ^ 2 = 1 := by rcases ht with ht | ht <;> rw [ht] <;> norm_num
    refine .inr ⟨by linear_combination (hd - h2 + ht2) / 4, ?_⟩
    tauto

end Field

/-- Let `2 ≠ 0` and let `discr a b` be a nonzero square `s²`, so that the algebra is a product of
two copies of `K`. The elements of finite order are `±1` and `±(2ω - b) / s` exactly when `K` has
no elements of finite order besides `±1`. -/
theorem isOfFinOrder_iff_of_sq_eq_discr {K : Type*} [Field K] {a b s : K} (h2 : (2 : K) ≠ 0)
    (hs : s ≠ 0) (hsq : s ^ 2 = discr a b) :
    (∀ z : QuadraticAlgebra K a b,
      IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨ z = ⟨-b / s, 2 / s⟩ ∨ z = -⟨-b / s, 2 / s⟩) ↔
    ∀ x : K, IsOfFinOrder x → x = 1 ∨ x = -1 := by
  rw [discr_def] at hsq
  constructor
  · intro h x hx
    have h0 : 2 / s ≠ 0 := div_ne_zero h2 hs
    rcases (h _).mp ((algebraMap K (QuadraticAlgebra K a b)).toMonoidHom.isOfFinOrder hx)
      with h | h | h | h
    · exact .inl (by simpa using congrArg re h)
    · exact .inr (by simpa using congrArg re h)
    · exact absurd (by simpa using congrArg im h) h0.symm
    · exact absurd (by simpa using congrArg im h) (neg_ne_zero.mpr h0).symm
  · intro h z
    -- Each root `r` of `X² = a + bX` gives a homomorphism to `K` sending `ω` to `r`.
    have root (r : K) (hr : r * r = a + b * r) (hz : IsOfFinOrder z) :
        z.re + z.im * r = 1 ∨ z.re + z.im * r = -1 := by
      have := h _ ((lift (R := K) (a := a) (b := b) ⟨r, by simpa using hr⟩ :
        QuadraticAlgebra K a b →ₐ[K] K).toMonoidHom.isOfFinOrder hz)
      simpa [lift] using this
    constructor
    · intro hz
      have h1 := root ((b + s) / 2) (by field_simp; linear_combination hsq) hz
      have h3 := root ((b - s) / 2) (by field_simp; linear_combination hsq) hz
      have coord (e f : K) (he : z.re + z.im * ((b + s) / 2) = e)
          (hf : z.re + z.im * ((b - s) / 2) = f) :
          z.im = (e - f) / s ∧ z.re = (e + f) / 2 - b * (e - f) / (2 * s) := by
        subst he hf
        constructor <;> field_simp <;> ring
      rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> obtain ⟨hi, hr⟩ := coord _ _ h1 h3
      · refine .inl (QuadraticAlgebra.ext ?_ (by simp [hi]))
        rw [hr, re_one]
        field_simp
        norm_num
      · refine .inr (.inr (.inl (QuadraticAlgebra.ext ?_ ?_)))
        · rw [hr]
          field_simp
          ring
        · rw [hi]
          norm_num
      · refine .inr (.inr (.inr (QuadraticAlgebra.ext ?_ ?_)))
        · rw [hr, re_neg]
          field_simp
          ring
        · rw [hi, im_neg]
          field_simp
          ring
      · refine .inr (.inl (QuadraticAlgebra.ext ?_ (by simp [hi])))
        rw [hr, re_neg, re_one]
        field_simp
        ring
    · have hE : (⟨-b / s, 2 / s⟩ : QuadraticAlgebra K a b) ^ 2 = 1 := by
        rw [sq]
        ext
        · simp only [re_mul, re_one]
          field_simp
          linear_combination -hsq
        · simp only [im_mul, im_one]
          field_simp
          ring
      rintro (rfl | rfl | rfl | rfl) <;> rw [isOfFinOrder_iff_pow_eq_one]
      · exact ⟨1, one_pos, by simp⟩
      · exact ⟨2, two_pos, by simp⟩
      · exact ⟨2, two_pos, hE⟩
      · exact ⟨2, two_pos, by rw [neg_sq, hE]⟩

/-- The condition holds when the integers are integrally closed in `K`. -/
example {K : Type*} [Field K] [IsIntegrallyClosedIn ℤ K] {a b s : K} (hs : s ≠ 0)
    (hsq : s ^ 2 = discr a b) (z : QuadraticAlgebra K a b) :
    IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨ z = ⟨-b / s, 2 / s⟩ ∨ z = -⟨-b / s, 2 / s⟩ := by
  have := charZero K
  refine (isOfFinOrder_iff_of_sq_eq_discr two_ne_zero hs hsq).mpr (fun x hx => ?_) z
  obtain ⟨n, hn, h1⟩ := hx.exists_pow_eq_one
  obtain ⟨m, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (R := ℤ) (x := x)
    (.of_pow hn (h1 ▸ isIntegral_one))
  have h3 : m ^ n = 1 := Int.cast_injective (α := K) (by simpa using h1)
  rcases Int.isUnit_iff.mp (IsUnit.of_pow_eq_one h3 hn.ne') with rfl | rfl <;> simp

/-- The condition holds in every linearly ordered field, such as the real numbers. -/
example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b s : K} (hs : s ≠ 0)
    (hsq : s ^ 2 = discr a b) (z : QuadraticAlgebra K a b) :
    IsOfFinOrder z ↔ z = 1 ∨ z = -1 ∨ z = ⟨-b / s, 2 / s⟩ ∨ z = -⟨-b / s, 2 / s⟩ := by
  refine (isOfFinOrder_iff_of_sq_eq_discr two_ne_zero hs hsq).mpr (fun x hx => ?_) z
  obtain ⟨n, hn, h1⟩ := hx.exists_pow_eq_one
  have h3 : |x| ^ n = 1 := by rw [← abs_pow, h1, abs_one]
  exact eq_or_eq_neg_of_abs_eq ((pow_eq_one_iff_of_nonneg (abs_nonneg x) hn.ne').mp h3)

end D5.S3.Algebra.QuadraticAlgebraTorsion
