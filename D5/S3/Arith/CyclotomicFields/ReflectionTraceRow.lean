/- GID: D5/S3/Arith/CyclotomicFields/ReflectionTraceRow
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionTraceRow
   mirror-E: none(waiver:break-one-reflection-arithmetic)
   anchors: []
   utility: none
   digest: Newton identities lower the first wild reflection-unit norm row to a literal trace. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.ReflectionTraceRow

/-- All non-first power sums vanish at this precision. This is the literal
surviving term of the Newton identity, with signs included. -/
theorem newton_single {R : Type*} [CommRing R] (e s : ℕ → R)
    (k : ℕ) (hk : 0 < k)
    (hs : ∀ j ≥ 2, s j = 0) :
    (∑ i ∈ Finset.range k, (-1 : R)^i * e (k-1-i) * s (i+1))
      = e (k-1) * s 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [hs _ (by omega), mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_range.mpr hk))

private theorem middle_zero (p : ℕ) (hp : p.Prime)
    (e s : ℕ → ZMod (p^2)) (hs1 : s 1 * s 1 = 0)
    (hs : ∀ j ≥ 2, s j = 0) (he1 : e 1 = s 1)
    (hn : ∀ k, 0 < k → k < p →
      (k : ZMod (p^2)) * e k =
        ∑ i ∈ Finset.range k, (-1 : ZMod (p^2))^i * e (k-1-i) * s (i+1)) :
    ∀ k, 2 ≤ k → k < p → e k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hkp
    have hpos : 0 < k := by omega
    have huh : IsUnit (k : ZMod (p^2)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr
        (fun hd => (not_le_of_gt hkp) (Nat.le_of_dvd hpos hd))
    have hmul := hn k hpos hkp
    rw [newton_single e s k hpos hs] at hmul
    have hz : e (k-1) * s 1 = 0 := by
      by_cases hk2 : k = 2
      · subst k
        simpa only [show 2 - 1 = 1 from rfl, he1] using hs1
      · rw [ih (k-1) (by omega) (by omega) (by omega), zero_mul]
    have he0 : (k : ZMod (p^2)) * e k = (k : ZMod (p^2)) * 0 := by
      rw [hmul, hz, mul_zero]
    exact huh.mul_left_cancel he0

/-- For a norm-one translated unit, trace and norm of the translation
are negatives modulo p², whenever the break-one power-sum bounds hold. -/
theorem translated_norm_eq_neg_trace (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (e s : ℕ → ZMod (p^2)) (hs1 : s 1 * s 1 = 0)
    (hs : ∀ j ≥ 2, s j = 0) (he1 : e 1 = s 1)
    (hn : ∀ k, 0 < k → k < p →
      (k : ZMod (p^2)) * e k =
        ∑ i ∈ Finset.range k, (-1 : ZMod (p^2))^i * e (k-1-i) * s (i+1))
    (hnorm : (∑ k ∈ Finset.Icc 1 p, e k) = 0) :
    e p = -(s 1) := by
  have hcover : Finset.Icc 1 p = insert 1 (insert p (Finset.Ioo 1 p)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    omega
  rw [hcover, Finset.sum_insert, Finset.sum_insert] at hnorm
  · have hz : (∑ k ∈ Finset.Ioo 1 p, e k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hk
      exact middle_zero p hp e s hs1 hs he1 hn k (by omega) hhi
    rw [hz, add_zero, he1] at hnorm
    exact eq_neg_of_add_eq_zero_right hnorm
  · simp
  · simp [show (1 : ℕ) ≠ p by omega]

#print axioms newton_single
#print axioms translated_norm_eq_neg_trace
end D5.S3.Arith.CyclotomicFields.ReflectionTraceRow
