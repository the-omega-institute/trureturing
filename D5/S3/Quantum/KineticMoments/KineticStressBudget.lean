/- GID: D5/S3/Quantum/KineticMoments/KineticStressBudget
   generality: G
   mirror-B: D5/B/S3/Quantum/KineticMoments/KineticStressBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp common trace for nonnegative spectral pressures with fixed difference. -/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nonnegative pressures in the eigenbasis of the desired stress difference. -/

@[expose] public section

open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.Quantum.KineticMoments.KineticStressBudget

/-- A prescribed vector of principal stress differences is realizable by two
nonnegative pressure lists of common trace exactly when the difference has
zero trace and its absolute sum fits twice the common trace. -/
theorem pressure_trace_iff {I : Type*} [Fintype I] [Nonempty I]
    (difference : I → ℝ) (pressure : ℝ) :
    (∃ first second : I → ℝ, (∀ i, 0 ≤ first i ∧ 0 ≤ second i) ∧
      (∑ i, first i) = pressure ∧ (∑ i, second i) = pressure ∧
      ∀ i, first i - second i = difference i) ↔
    (∑ i, difference i) = 0 ∧ (∑ i, |difference i|) ≤ 2 * pressure := by
  constructor
  · rintro ⟨first, second, hn, hf, hs, hdiff⟩
    constructor
    · simp_rw [← hdiff, Finset.sum_sub_distrib, hf, hs, sub_self]
    · calc
        (∑ i, |difference i|) ≤ ∑ i, (first i + second i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← hdiff i, abs_le]
          obtain ⟨hfirst, hsecond⟩ := hn i
          constructor <;> linarith
        _ = 2 * pressure := by rw [Finset.sum_add_distrib, hf, hs]; ring
  · rintro ⟨htrace, hmass⟩
    let mass := ∑ i, |difference i|
    let dimension : ℝ := Fintype.card I
    have hdim : 0 < dimension := by
      change 0 < (Fintype.card I : ℝ)
      exact_mod_cast (Fintype.card_pos (α := I))
    let share := (pressure - mass / 2) / dimension
    have hshare : 0 ≤ share := div_nonneg (by
      change 0 ≤ pressure - (∑ i, |difference i|) / 2
      linarith only [hmass]) hdim.le
    have htotal : (∑ _ : I, share) = pressure - mass / 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change dimension * ((pressure - mass / 2) / dimension) = _
      rw [mul_comm dimension, div_mul_cancel₀ _ hdim.ne']
    let first := fun i => (|difference i| + difference i) / 2 + share
    let second := fun i => (|difference i| - difference i) / 2 + share
    refine ⟨first, second, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [first, second]
      constructor
      · linarith only [neg_abs_le (difference i), hshare]
      · linarith only [le_abs_self (difference i), hshare]
    · simp only [first, Finset.sum_add_distrib, htotal]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, htrace, add_zero]
      change mass * 2⁻¹ + (pressure - mass / 2) = pressure
      ring
    · simp only [second, Finset.sum_add_distrib, htotal]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, htrace, sub_zero]
      change mass * 2⁻¹ + (pressure - mass / 2) = pressure
      ring
    · intro i
      simp only [first, second]
      ring

end D5.S3.Quantum.KineticMoments.KineticStressBudget
