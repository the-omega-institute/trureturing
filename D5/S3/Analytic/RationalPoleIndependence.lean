/- GID: D5/S3/Analytic/RationalPoleIndependence
   generality: G
   mirror-B: D5/B/S3/Analytic/RationalPoleIndependence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.FieldTheory.RatFunc.AsPolynomial]
   utility: none
   digest: Prioritized pole orders separate rational functions over the ground field. -/

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

open scoped BigOperators Polynomial
open IsDedekindDomain.HeightOneSpectrum WithZero

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private theorem linearIndependent_of_pivot_values {K L Γ ι : Type*} [Field K] [Field L]
    [Algebra K L] [LinearOrderedCommMonoidWithZero Γ] (f : ι → L)
    (v : ι → Valuation L Γ) [∀ i, (v i).IsTrivialOn K] (rank : ι → ℕ)
    (hp : ∀ i, v i (f i) ≠ 0)
    (hsep : ∀ i j, j ≠ i → rank j ≤ rank i → v i (f j) < v i (f i)) :
    LinearIndependent K f := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi
  by_contra hc
  let active := s.filter (fun j => c j ≠ 0)
  have hin : i ∈ active := Finset.mem_filter.mpr ⟨hi, hc⟩
  obtain ⟨p, hpActive, hmax⟩ := Finset.exists_max_image active rank ⟨i, hin⟩
  have hactive : ∑ j ∈ active, c j • f j = 0 := by
    calc
      ∑ j ∈ active, c j • f j = ∑ j ∈ s, c j • f j := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hz : c j = 0 <;> simp [hz]
      _ = 0 := hsum
  have hterm (j : ι) (hj : j ∈ active) : v p (c j • f j) = v p (f j) := by
    rw [Algebra.smul_def, map_mul, Valuation.IsTrivialOn.eq_one _ (Finset.mem_filter.mp hj).2,
      one_mul]
  have htop := (v p).map_sum_eq_of_lt hpActive
    (f := fun j => c j • f j) (fun j hj => by
      have hj' : j ∈ active := (Finset.mem_sdiff.mp hj).1
      rw [hterm j hj', hterm p hpActive]
      exact hsep p j (by simpa using (Finset.mem_sdiff.mp hj).2) (hmax j hj'))
  rw [hactive, map_zero, hterm p hpActive] at htop
  exact hp p htop.symm

namespace D5.S3.Analytic.RationalPoleIndependence

open RatFunc

variable {K : Type*} [Field K]

private def linearPlace (a : K) : IsDedekindDomain.HeightOneSpectrum K[X] where
  asIdeal := Ideal.span {Polynomial.X - Polynomial.C a}
  isPrime := by
    rw [Ideal.span_singleton_prime]
    exacts [Polynomial.prime_X_sub_C a, (Polynomial.prime_X_sub_C a).ne_zero]
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact (Polynomial.prime_X_sub_C a).ne_zero

private theorem place_eq_one {a : K} {p : K[X]} (hp : p.eval a ≠ 0) :
    (linearPlace a).valuation (RatFunc K) (algebraMap K[X] (RatFunc K) p) = 1 := by
  rw [valuation_eq_one_iff_notMem]
  simpa [linearPlace, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    using hp

private instance place_isTrivialOn (a : K) :
    ((linearPlace a).valuation (RatFunc K)).IsTrivialOn K where
  eq_one c hc := by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
    exact place_eq_one (by simpa using hc)

private theorem place_fraction (a : K) (n : ℕ) {p q : K[X]}
    (hp : p.eval a ≠ 0) (hq : q.eval a ≠ 0) :
    (linearPlace a).valuation (RatFunc K)
        (algebraMap K[X] (RatFunc K) p /
          ((RatFunc.X - RatFunc.C a) ^ n * algebraMap K[X] (RatFunc K) q)) =
      exp (n : ℤ) := by
  have hlin : (linearPlace a).valuation (RatFunc K) (RatFunc.X - RatFunc.C a) =
      exp (-1 : ℤ) := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, valuation_of_algebraMap]
    exact intValuation_singleton _ (Polynomial.prime_X_sub_C a).ne_zero rfl
  rw [Valuation.map_div, map_mul, Valuation.map_pow, hlin, place_eq_one hp, place_eq_one hq, mul_one]
  simp

private theorem place_regular (a : K) {p q : K[X]} (hq : q.eval a ≠ 0) :
    (linearPlace a).valuation (RatFunc K)
        (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ≤ 1 := by
  rw [Valuation.map_div, place_eq_one hq, div_one]
  exact valuation_le_one (K := RatFunc K) _ _

/-- A family of rational functions is independent when each member has a pole
that dominates all members of no greater priority at that member's chosen point. -/
theorem linearIndependent_of_poles {ι : Type*} (f : ι → RatFunc K)
    (point : ι → K) (order priority : ι → ℕ)
    (hpos : ∀ i, 0 < order i)
    (hpole : ∀ i, ∃ p q : K[X], p.eval (point i) ≠ 0 ∧ q.eval (point i) ≠ 0 ∧
      f i = algebraMap K[X] (RatFunc K) p /
        ((RatFunc.X - RatFunc.C (point i)) ^ order i * algebraMap K[X] (RatFunc K) q))
    (hsame : ∀ i j, j ≠ i → priority j ≤ priority i → point j = point i → order j < order i)
    (hother : ∀ i j, point j ≠ point i → priority j ≤ priority i →
      ∃ p q : K[X], q.eval (point i) ≠ 0 ∧
        f j = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) :
    LinearIndependent K f := by
  classical
  let v (i : ι) := (linearPlace (point i)).valuation (RatFunc K)
  have hval (i : ι) : v i (f i) = exp (order i : ℤ) := by
    obtain ⟨p, q, hp, hq, he⟩ := hpole i
    rw [he]
    exact place_fraction _ _ hp hq
  have hv : ∀ i, (v i).IsTrivialOn K := fun i => place_isTrivialOn (point i)
  apply linearIndependent_of_pivot_values f v priority
  · intro i
    rw [hval]
    exact exp_ne_zero
  · intro i j hne hprio
    by_cases ha : point j = point i
    · have he : v i = v j := by simp [v, ha]
      rw [he, hval j, ← he, hval i, exp_lt_exp]
      exact_mod_cast hsame i j hne hprio ha
    · obtain ⟨p, q, hq, he⟩ := hother i j ha hprio
      rw [hval, he]
      exact (place_regular _ hq).trans_lt (one_lt_exp_iff.mpr (by exact_mod_cast hpos i))

end D5.S3.Analytic.RationalPoleIndependence
