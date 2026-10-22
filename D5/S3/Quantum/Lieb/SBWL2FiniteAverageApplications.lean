/- GID: D5/S3/Quantum/Lieb/SBWL2FiniteAverageApplications
   generality: G
   mirror-B: D5/B/S3/Quantum/Lieb/SBWL2FiniteAverageApplications
   mirror-E: none(waiver:transient-application)
   anchors: []
   utility: none
   digest: Transient finite averaging applications for the weighted partial trace. -/

import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Transient finite averaging algebra for the original weighted partial-trace route.
No complete weighted inequality or renyiCMI application is asserted in this module.
-/

noncomputable section

open scoped BigOperators Kronecker
open Matrix

namespace SBWL2FiniteAverageApplications

variable {D C : Type*} [Fintype D] [DecidableEq D]
  [Fintype C] [DecidableEq C]

private def phase (f : D → Bool) (i : D) : ℂ := if f i then -1 else 1

private theorem phase_star (f : D → Bool) (i : D) : star (phase f i) = phase f i := by
  simp only [phase]
  split <;> simp

private theorem phase_sq (f : D → Bool) (i : D) : phase f i * phase f i = 1 := by
  simp only [phase]
  split <;> norm_num

private theorem sign_sum (i j : D) :
    (∑ f : D → Bool, phase f i * phase f j) =
      if i = j then (Fintype.card (D → Bool) : ℂ) else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp [phase_sq]
  · let e : (D → Bool) ≃ (D → Bool) :=
      Equiv.piCongrRight (fun k => if k = i then Equiv.boolNot else Equiv.refl Bool)
    have hi (f : D → Bool) : phase (e f) i = -phase f i := by
      dsimp [e, Equiv.piCongrRight, phase]
      cases f i <;> norm_num
    have hj (f : D → Bool) : phase (e f) j = phase f j := by
      simp [e, Equiv.piCongrRight, phase, Ne.symm hij]
    have hs : (∑ f : D → Bool, phase f i * phase f j) =
        -(∑ f : D → Bool, phase f i * phase f j) := by
      calc
        _ = ∑ f : D → Bool, phase (e f) i * phase (e f) j :=
          (Equiv.sum_comp e (fun f => phase f i * phase f j)).symm
        _ = ∑ f : D → Bool, -(phase f i * phase f j) := by
          apply Finset.sum_congr rfl
          intro f _
          rw [hi, hj, neg_mul]
        _ = _ := Finset.sum_neg_distrib
    simp only [if_neg hij]
    linear_combination (1 / 2 : ℂ) * hs

private theorem sign_unitary (f : D → Bool) :
    Matrix.diagonal (phase f) ∈ Matrix.unitaryGroup D ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simp [phase_star, phase_sq]
  · simp [Matrix.diagonal_apply, Matrix.one_apply, h]

private theorem sign_average_entries
    (M : Matrix (D × C) (D × C) ℂ) (i j : D) (c c' : C) :
    (∑ f : D → Bool, phase f i * M (i,c) (j,c') * phase f j) =
      if i = j then (Fintype.card (D → Bool) : ℂ) * M (i,c) (j,c') else 0 := by
  have he (f : D → Bool) : phase f i * M (i,c) (j,c') * phase f j =
      (phase f i * phase f j) * M (i,c) (j,c') := by ring
  simp only [he, ← Finset.sum_mul, sign_sum]
  split <;> simp

private theorem permutation_sum_constant (g : D → ℂ) (i j : D) :
    (∑ p : Equiv.Perm D, g (p i)) = ∑ p : Equiv.Perm D, g (p j) := by
  classical
  let s : Equiv.Perm D := Equiv.swap i j
  let e : Equiv.Perm D ≃ Equiv.Perm D := Equiv.mulRight s
  have h (p : Equiv.Perm D) : (e p) i = p j := by
    simp [e, s, Equiv.Perm.mul_apply]
  calc
    _ = ∑ p : Equiv.Perm D, g ((e p) i) :=
      (Equiv.sum_comp e (fun p => g (p i))).symm
    _ = _ := by simp only [h]

private theorem permutation_average [Nonempty D] (g : D → ℂ) (i : D) :
    (∑ p : Equiv.Perm D, g (p i)) =
      (Fintype.card (Equiv.Perm D) : ℂ) / (Fintype.card D : ℂ) * ∑ j, g j := by
  have hc : (Fintype.card D : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hs : (Fintype.card D : ℂ) * (∑ p : Equiv.Perm D, g (p i)) =
      (Fintype.card (Equiv.Perm D) : ℂ) * ∑ j, g j := by
    calc
      _ = ∑ j : D, ∑ p : Equiv.Perm D, g (p j) := by
        simp only [← permutation_sum_constant g i, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      _ = ∑ p : Equiv.Perm D, ∑ j : D, g (p j) := Finset.sum_comm
      _ = _ := by simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
  apply (mul_left_cancel₀ hc)
  calc
    _ = _ := hs
    _ = _ := by field_simp

private theorem spectator_sign_unitary (f : D → Bool) :
    (Matrix.diagonal (phase f) ⊗ₖ (1 : Matrix C C ℂ)) ∈
      Matrix.unitaryGroup (D × C) ℂ := by
  exact Matrix.kronecker_mem_unitary (sign_unitary f)
    (Matrix.unitaryGroup C ℂ).one_mem

private theorem spectator_permutation_unitary (p : Equiv.Perm D) :
    Equiv.Perm.permMatrix ℂ (Equiv.prodCongr p (Equiv.refl C)) ∈
      Matrix.unitaryGroup (D × C) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

private theorem full_average_entries [Nonempty D]
    (M : Matrix (D × C) (D × C) ℂ) (i j : D) (c c' : C) :
    (∑ p : Equiv.Perm D, ∑ f : D → Bool,
      phase f (p i) * M (p i,c) (p j,c') * phase f (p j)) =
      if i = j then
        ((Fintype.card (D → Bool) : ℂ) * (Fintype.card (Equiv.Perm D) : ℂ) /
          (Fintype.card D : ℂ)) *
            (∑ k : D, M (k,c) (k,c'))
      else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [sign_average_entries, if_pos rfl, ← Finset.mul_sum]
    rw [permutation_average (fun k => M (k,c) (k,c')) i]
    ring
  · have hp (p : Equiv.Perm D) : p i ≠ p j := p.injective.ne hij
    simp [sign_average_entries, hp, hij]

#print axioms sign_sum
#print axioms sign_unitary
#print axioms sign_average_entries
#print axioms permutation_sum_constant
#print axioms permutation_average
#print axioms spectator_sign_unitary
#print axioms spectator_permutation_unitary
#print axioms full_average_entries

end SBWL2FiniteAverageApplications
