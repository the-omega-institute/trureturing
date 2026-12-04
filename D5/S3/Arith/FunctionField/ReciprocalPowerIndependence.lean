/- GID: D5/S3/Arith/FunctionField/ReciprocalPowerIndependence
   generality: G
   mirror-B: D5/B/S3/Arith/FunctionField/ReciprocalPowerIndependence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Distinct valuations at infinity force independence of reciprocal powers. -/

import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace D5.S3.Arith.FunctionField.ReciprocalPowerIndependence

open RatFunc
open scoped BigOperators

/-- Index zero gives the constant one. Positive indices give the reciprocals of
the powers of the variable minus one. -/
noncomputable def reciprocalPowerTerm (K : Type*) [Field K] (n : ℕ) : RatFunc K :=
  if n = 0 then 1 else (X ^ n - 1)⁻¹

/-- The constant one and the reciprocals of `X ^ n - 1` for positive `n` are
linearly independent over the coefficient field. -/
theorem linear_independent_reciprocal_powers (K : Type*) [Field K] :
    LinearIndependent K (reciprocalPowerTerm K) := by
  classical
  let f := reciprocalPowerTerm K
  change LinearIndependent K f
  have valuation_f (n : ℕ) : inftyValuation K (f n) = WithZero.exp (-(n : ℤ)) := by
    by_cases hn : n = 0
    · simp [f, reciprocalPowerTerm, hn]
    have valuation_pow : inftyValuation K ((X : RatFunc K) ^ n) = WithZero.exp (n : ℤ) := by
      simp
    have valuation_one_lt : inftyValuation K (1 : RatFunc K) <
        inftyValuation K ((X : RatFunc K) ^ n) := by
      rw [valuation_pow, map_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [f, reciprocalPowerTerm, ite_eq_right hn]
    rw [map_inv₀, (inftyValuation K).map_sub_eq_of_lt_left valuation_one_lt,
      valuation_pow, WithZero.exp_neg]
  rw [linearIndependent_iff']
  intro s c hsum i hi
  by_contra hci
  let support := s.filter (fun j => c j ≠ 0)
  have hsupport : support.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  let m := support.min' hsupport
  have hm : m ∈ support := Finset.min'_mem support hsupport
  have valuation_term {j : ℕ} (hcj : c j ≠ 0) :
      inftyValuation K (c j • f j) = WithZero.exp (-(j : ℤ)) := by
    rw [Algebra.smul_def, algebraMap_eq_C, map_mul, inftyValuation.C K hcj, one_mul, valuation_f]
  have valuation_min := valuation_term (Finset.mem_filter.mp hm).2
  have valuation_sum :
      inftyValuation K (∑ j ∈ s, c j • f j) = inftyValuation K (c m • f m) := by
    apply (inftyValuation K).map_sum_eq_of_lt (Finset.mem_filter.mp hm).1
    intro j hj
    rw [valuation_min]
    by_cases hcj : c j = 0
    · simp [hcj]
    rw [valuation_term hcj, WithZero.exp_lt_exp, neg_lt_neg_iff]
    have hj_support : j ∈ support := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hcj⟩
    have hmj : m < j := lt_of_le_of_ne (Finset.min'_le support j hj_support) (by
      intro h
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr h.symm))
    exact_mod_cast hmj
  rw [hsum, map_zero, valuation_min] at valuation_sum
  exact (WithZero.exp_pos (a := -(m : ℤ))).ne' valuation_sum.symm

end D5.S3.Arith.FunctionField.ReciprocalPowerIndependence
