/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathMomentRecovery
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathMomentRecovery
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Over any commutative rational algebra a fixed linear combination of repeated path networks counts each feasible public colouring once per reference frame. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMultiplicityNodes
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMomentRecovery
open Finset Polynomial KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct
open KleinOctantSATPathMultiplicityNodes
open scoped Classical
set_option autoImplicit false

noncomputable def selector (m : ℕ) : ℚ[X] :=
  1 - ∏ r ∈ nodes m, (1 - C ((r:ℚ)⁻¹)*X)

theorem degree (m : ℕ) : (selector m).natDegree ≤ (nodes m).card := by
  apply (natDegree_sub_le ..).trans
  apply max_le (by simp)
  apply (natDegree_prod_le ..).trans
  have small (r : ℕ) : (1 - C ((r:ℚ)⁻¹)*X).natDegree ≤ 1 := by
    exact (natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans_eq natDegree_X))
  simpa using sum_le_sum (s := nodes m) (fun r _ => small r)

theorem at_zero (m : ℕ) : (selector m).eval 0 = 0 := by
  simp [selector, eval_prod]

theorem at_node {m n : ℕ} (h : n ∈ nodes m) : (selector m).eval (n:ℚ) = 1 := by
  have ne : (n:ℚ) ≠ 0 := by exact_mod_cast (node_bounds h).1.ne'
  simp only [selector, eval_sub, eval_one, eval_prod, eval_mul, eval_C, eval_X]
  rw [Finset.prod_eq_zero h (by simp [ne]), sub_zero]

variable {V E : Type} [Fintype E] (d : E → V × V) (σ : E → Equiv.Perm Axis)

private theorem indicator {A : Type*} [CommRing A] [Algebra ℚ A] (a : V → Axis) :
    (∑ t ∈ range ((nodes (Fintype.card E)).card + 1),
      algebraMap ℚ A ((selector (Fintype.card E)).coeff t) * (multiplicity d σ a : A)^t) =
      if multiplicity d σ a = 0 then 0 else 1 := by
  let m := Fintype.card E
  let k := multiplicity d σ a
  have value : (selector m).eval (k:ℚ) = if k = 0 then 0 else 1 := by
    by_cases h : k = 0
    · simpa [h] using at_zero m
    · simpa [h] using at_node (multiplicity_mem d σ a h)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (degree m))] at value
  have eq := congrArg (algebraMap ℚ A) value
  simpa only [map_sum, map_mul, map_pow, map_natCast, apply_ite, map_zero, map_one, k, m] using eq

variable [Fintype V] {A : Type*} [CommRing A]

noncomputable def moment (w : (V → Axis) → A) (t : ℕ) : A :=
  ∑ z : Model (repeatPorts d t) (repeatOrient σ t), w (relative _ _ z)

theorem moment_eq (w : (V → Axis) → A) (t : ℕ) :
    moment d σ w t = 6 * ∑ a : V → Axis, (multiplicity d σ a : A)^t * w a := by
  simpa only [moment, repeat_multiplicity, Nat.cast_pow] using
    (relative_weight (repeatPorts d t) (repeatOrient σ t) w)

theorem recover [Algebra ℚ A] (w : (V → Axis) → A) :
    (∑ t ∈ range ((nodes (Fintype.card E)).card + 1),
      algebraMap ℚ A ((selector (Fintype.card E)).coeff t) * moment d σ w t) =
      6 * ∑ a : V → Axis, if multiplicity d σ a = 0 then 0 else w a := by
  let c := fun t => algebraMap ℚ A ((selector (Fintype.card E)).coeff t)
  let s := range ((nodes (Fintype.card E)).card + 1)
  calc
    _ = 6 * ∑ t ∈ s, ∑ a : V → Axis, (c t * (multiplicity d σ a : A)^t) * w a := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      rw [moment_eq, mul_left_comm, mul_sum]
      simp only [c, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      apply sum_congr rfl
      intro a _
      rw [←sum_mul]
      change (∑ t ∈ s,c t * (multiplicity d σ a : A)^t) * w a = _
      rw [show (∑ t ∈ s,c t * (multiplicity d σ a : A)^t) = _ from indicator d σ a]
      split <;> simp

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMomentRecovery
