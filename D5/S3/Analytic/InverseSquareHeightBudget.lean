/- GID: D5/S3/Analytic/InverseSquareHeightBudget
   generality: G
   mirror-B: D5/B/S3/Analytic/InverseSquareHeightBudget
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: quantify dispersion of weighted inverse-square tail responses -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.InverseSquareHeightBudget

open scoped BigOperators

variable {I : Type*} (s : Finset I) (p h : I → ℝ)

/-- Total mass on the chosen finite set of heights. -/
noncomputable def mass : ℝ := ∑ i ∈ s, p i

/-- Unnormalized second-height moment. -/
noncomputable def budget : ℝ := ∑ i ∈ s, p i * h i^2

/-- Unnormalized inverse-square response. -/
noncomputable def response : ℝ := ∑ i ∈ s, p i / h i^2

/-- The squared-height budget and inverse-square response obey the sharp mass bound on any tail. -/
theorem mass_sq_le (hp : ∀ i ∈ s, 0 ≤ p i) (hh : ∀ i ∈ s, 0 < h i) :
    mass s p ^ 2 ≤ budget s p h * response s p h := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    (fun i hi => div_nonneg (hp i hi) (sq_nonneg _))
  intro i hi
  have hn := (hh i hi).ne'
  apply le_of_eq
  field_simp [hn]

/-- The slack has an exact weighted sum-of-squares expression, including the zero-mass case. -/
theorem deficit_identity (hh : ∀ i ∈ s, 0 < h i) :
    budget s p h * (budget s p h * response s p h - mass s p ^ 2) =
      ∑ i ∈ s, p i * (budget s p h / h i - mass s p * h i)^2 := by
  let A := budget s p h
  let W := mass s p
  change A*(A*response s p h-W^2) = ∑ i ∈ s, p i*(A/h i-W*h i)^2
  have expand (i : I) (hi : i ∈ s) : p i*(A/h i-W*h i)^2 =
      (p i/h i^2)*A^2 - p i*(2*A*W) + (p i*h i^2)*W^2 := by
    have hn := (hh i hi).ne'
    field_simp [hn]
    ring
  calc
    _ = response s p h*A^2 - W*(2*A*W) + A*W^2 := by ring
    _ = ∑ i ∈ s, ((p i/h i^2)*A^2 - p i*(2*A*W) + (p i*h i^2)*W^2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Finset.sum_mul]
      rfl
    _ = _ := Finset.sum_congr rfl fun i hi => (expand i hi).symm

/-- With positive total mass, equality forces each positive-weight squared height to be the
single weighted mean squared height, and this condition suffices. -/
theorem equality_iff (hp : ∀ i ∈ s, 0 ≤ p i) (hh : ∀ i ∈ s, 0 < h i)
    (hW : 0 < mass s p) :
    budget s p h * response s p h = mass s p ^ 2 ↔
      ∀ i ∈ s, 0 < p i → h i^2 = budget s p h / mass s p := by
  have pos : ∃ i ∈ s, 0 < p i := by
    by_contra! hn
    have : mass s p = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hn i hi) (hp i hi)
    linarith
  obtain ⟨j,hj,hpj⟩ := pos
  have hA : 0 < budget s p h := Finset.sum_pos' (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
    ⟨j,hj,mul_pos hpj (sq_pos_of_pos (hh j hj))⟩
  have idn := deficit_identity s p h hh
  have hn (i : I) (hi : i ∈ s) :
      0 ≤ p i*(budget s p h/h i-mass s p*h i)^2 := mul_nonneg (hp i hi) (sq_nonneg _)
  constructor
  · intro he i hi hpi
    rw [he, sub_self, mul_zero] at idn
    have z := (Finset.sum_eq_zero_iff_of_nonneg hn).mp idn.symm i hi
    have hz := (mul_eq_zero.mp z).resolve_left hpi.ne'
    have hz' : budget s p h / h i = mass s p * h i := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have heq := (div_eq_iff (hh i hi).ne').mp hz'
    apply (eq_div_iff hW.ne').mpr
    linarith
  · intro he
    have hz : ∑ i ∈ s, p i*(budget s p h/h i-mass s p*h i)^2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hpi : 0 < p i
      · have heq := (eq_div_iff hW.ne').mp (he i hi hpi)
        have hdiv : budget s p h / h i = mass s p*h i :=
          (div_eq_iff (hh i hi).ne').mpr (by linarith)
        simp [hdiv]
      · simp [le_antisymm (le_of_not_gt hpi) (hp i hi)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (idn.trans hz)).resolve_left hA.ne')

/-- On a selected part of a tail, a lower bound on the squared residual turns the observed
Cauchy--Schwarz slack into an upper bound on its total mass. -/
theorem separated_mass_le (hp : ∀ i ∈ s, 0 ≤ p i) (hh : ∀ i ∈ s, 0 < h i)
    (t : Finset I) (ht : t ⊆ s) (δ : ℝ)
    (sep : ∀ i ∈ t, δ ≤ (budget s p h / h i - mass s p * h i)^2) :
    mass t p * δ ≤ budget s p h*(budget s p h*response s p h - mass s p^2) := by
  rw [deficit_identity s p h hh, mass, Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ t, p i*(budget s p h/h i-mass s p*h i)^2 :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (sep i hi) (hp i (ht hi))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ht fun i hi _ => mul_nonneg (hp i hi) (sq_nonneg _)

end D5.S3.Analytic.InverseSquareHeightBudget
