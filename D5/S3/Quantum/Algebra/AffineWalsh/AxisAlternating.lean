/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisAlternating
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisAlternating
   mirror-E: none(waiver:exact-finite-affine-action)
   anchors: []
   utility: none
   digest: The one-axis four-element affine units are exactly the even permutations. -/

import D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin

namespace D5.S3.Quantum.Algebra.AffineWalsh

private def actAxis (a : Fin 3) (b x : Fin 4) : Fin 4 := fieldAdd (fieldMul a.succ x) b

private def undoAxis (a : Fin 3) (b x : Fin 4) : Fin 4 :=
  fieldMul ((![0,1,3,2] : Fin 4 → Fin 4) a.succ) (fieldAdd x b)

private theorem axis_left_inverse : ∀ (a : Fin 3) (b x : Fin 4),
    undoAxis a b (actAxis a b x) = x := by decide +kernel

private theorem axis_right_inverse : ∀ (a : Fin 3) (b x : Fin 4),
    actAxis a b (undoAxis a b x) = x := by decide +kernel

/-- An affine permutation on one axis, in the digit order of the operator representation. -/
def axisUnitPerm (a : Fin 3) (b : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := actAxis a b
  invFun := undoAxis a b
  left_inv := axis_left_inverse a b
  right_inv := axis_right_inverse a b

private theorem mul_one_left (x : Fin 4) : fieldMul 1 x = x := by
  fin_cases x <;> decide +kernel

private theorem add_zero_right (x : Fin 4) : fieldAdd x 0 = x := by
  fin_cases x <;> decide +kernel

private theorem translation_sq (b : Fin 4) : (axisUnitPerm 0 b) ^ 2 = 1 := by
  apply Equiv.ext
  intro x
  rw [pow_two]
  change fieldAdd (fieldMul 1 (fieldAdd (fieldMul 1 x) b)) b = x
  fin_cases b <;> fin_cases x <;> decide +kernel

private theorem nonzero_translation_no_fix (b : Fin 4) (hb : b ≠ 0) (x : Fin 4) :
    axisUnitPerm 0 b x ≠ x := by
  revert hb
  fin_cases b <;> fin_cases x <;> decide +kernel

private theorem translation_even (b : Fin 4) : Equiv.Perm.sign (axisUnitPerm 0 b) = 1 := by
  by_cases hb : b = 0
  · subst b
    have h : axisUnitPerm 0 0 = 1 := by
      apply Equiv.ext
      intro x
      fin_cases x <;> decide +kernel
    rw [h, map_one]
  · let : IsEmpty (Function.fixedPoints (axisUnitPerm 0 b)) :=
      ⟨fun x => nonzero_translation_no_fix b hb x.val x.property⟩
    have hcard : Fintype.card (Function.fixedPoints (axisUnitPerm 0 b)) = 0 :=
      Fintype.card_of_isEmpty
    rw [Equiv.Perm.sign_of_pow_two_eq_one (translation_sq b), Fintype.card_fin, hcard]
    decide +kernel

private theorem scaling_cube (a : Fin 3) : (axisUnitPerm a 0) ^ 3 = 1 := by
  apply Equiv.ext
  intro x
  rw [pow_succ, pow_two]
  change actAxis a 0 (actAxis a 0 (actAxis a 0 x)) = x
  fin_cases a <;> fin_cases x <;> decide +kernel

private theorem scaling_even (a : Fin 3) : Equiv.Perm.sign (axisUnitPerm a 0) = 1 := by
  have h : (Equiv.Perm.sign (axisUnitPerm a 0)) ^ 3 = 1 := by rw [← map_pow, scaling_cube, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (axisUnitPerm a 0)) with e | e
  · exact e
  · rw [e] at h
    exact False.elim ((by decide : (-1 : ℤˣ) ^ 3 ≠ 1) h)

private theorem axisUnitPerm_even (a : Fin 3) (b : Fin 4) :
    Equiv.Perm.sign (axisUnitPerm a b) = 1 := by
  have factor : axisUnitPerm a b = axisUnitPerm 0 b * axisUnitPerm a 0 := by
    apply Equiv.ext
    intro x
    change actAxis a b x = actAxis 0 b (actAxis a 0 x)
    simp [actAxis, mul_one_left, add_zero_right]
  rw [factor, map_mul, translation_even, scaling_even, one_mul]

private theorem two_axis_unit_images : ∀ (a c : Fin 3) (b d : Fin 4),
    actAxis a b 0 = actAxis c d 0 → actAxis a b 1 = actAxis c d 1 → a = c ∧ b = d := by
  decide +kernel

/-- The twelve affine units are in bijection with the even permutations on this same axis. -/
theorem axisAffineUnits_eq_even :
    Set.range (fun p : Fin 3 × Fin 4 => axisUnitPerm p.1 p.2) =
      (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4))) := by
  let f : Fin 3 × Fin 4 → alternatingGroup (Fin 4) :=
    fun p => ⟨axisUnitPerm p.1 p.2, axisUnitPerm_even p.1 p.2⟩
  have hi : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have hp : axisUnitPerm a b = axisUnitPerm c d :=
      congrArg Subtype.val h
    exact Prod.ext (two_axis_unit_images a c b d
      (congrFun (congrArg Equiv.toFun hp) 0) (congrFun (congrArg Equiv.toFun hp) 1)).1
      (two_axis_unit_images a c b d
        (congrFun (congrArg Equiv.toFun hp) 0) (congrFun (congrArg Equiv.toFun hp) 1)).2
  have hc : Fintype.card (Fin 3 × Fin 4) = Fintype.card (alternatingGroup (Fin 4)) := by
    rw [Fintype.card_prod, card_alternatingGroup]
    decide
  have hs : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hi, hc⟩ |>.2
  ext e
  constructor
  · rintro ⟨p, rfl⟩
    exact (f p).prop
  · intro hm
    obtain ⟨p, he⟩ := hs ⟨e, hm⟩
    exact ⟨p, congrArg Subtype.val he⟩


end D5.S3.Quantum.Algebra.AffineWalsh
