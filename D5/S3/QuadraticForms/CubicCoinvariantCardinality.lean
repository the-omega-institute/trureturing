/- GID: D5/S3/QuadraticForms/CubicCoinvariantCardinality
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/CubicCoinvariantCardinality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.GroupTheory.IndexNSmul]
   utility: none
   digest: The cubic coinvariant cardinality squared is three to the rank. -/

module

public import D5.S3.QuadraticForms.CubicHeisenbergPairing
import all D5.S3.QuadraticForms.CubicHeisenbergPairing
public import Mathlib.GroupTheory.IndexNSmul

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
For a finite free integral module with cubic orbit sum zero, the image of
the square of `1-g` is exactly `3L`. Injectivity and multiplicativity of
subgroup index determine the cardinality of the native coinvariant quotient.
No bilinear form, perfectness hypothesis or determinant is needed.
proof_shape: cardinality: content
admission_basis: escape-witness
escape_witness: The integral double image is exactly `3L`; its index is the
square of the index of the single image, hence the actual quotient cardinality.
-/

public section

namespace D5.S3.QuadraticForms.CubicCoinvariantCardinality

open CubicHeisenbergPairing

set_option autoImplicit false

variable {L : Type*} [AddCommGroup L]
variable (g : L ≃ₗ[ℤ] L)

private lemma difference_square (hc : ∀ x, x + g x + g (g x) = 0) (x : L) :
    difference g (difference g x) = (-3 : ℤ) • g x := by
  simp only [difference, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_sub]
  rw [eq_neg_of_add_eq_zero_right (hc x)]
  simp only [show (3 : ℤ) = 1 + 1 + 1 by decide, add_smul, neg_smul, one_smul]
  abel

/-- The actual coinvariant cardinality has square `3^rank` and is nonzero;
in rank `2n` it is `3^n`. The subgroup index is nonzero as well. -/
theorem cardinality [Module.Free ℤ L] [Module.Finite ℤ L]
    (hc : ∀ x, x + g x + g (g x) = 0) :
    Nat.card (Coinvariants g) ^ 2 = 3 ^ Module.finrank ℤ L ∧
      (difference g).toAddMonoidHom.range.index ≠ 0 ∧
      ∀ n : ℕ, Module.finrank ℤ L = 2 * n → Nat.card (Coinvariants g) = 3 ^ n := by
  let f := (difference g).toAddMonoidHom
  have hf : Function.Injective f := by
    intro x y hxy
    apply g.injective
    apply smul_right_injective L (by norm_num : (-3 : ℤ) ≠ 0)
    exact (difference_square g hc x).symm.trans
      ((congrArg (difference g) hxy).trans (difference_square g hc y))
  have hr : f.range.map f = (nsmulAddMonoidHom (α := L) 3).range := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨-g x, ?_⟩
      change (3 : ℕ) • (-g x) = difference g (difference g x)
      rw [difference_square g hc]
      simp [neg_smul, ← natCast_zsmul]
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := g.surjective (-x)
      refine ⟨f z, ⟨z, rfl⟩, ?_⟩
      change difference g (difference g z) = (3 : ℕ) • x
      rw [difference_square g hc, hz]
      simp [neg_smul, ← natCast_zsmul]
  have hs : f.range.index ^ 2 = 3 ^ Module.finrank ℤ L := by
    rw [pow_two, ← AddSubgroup.index_map_of_injective _ hf, hr,
      AddSubgroup.index_range_nsmul]
  have hcard : f.range.index = Nat.card (Coinvariants g) := rfl
  refine ⟨by simpa only [hcard] using hs, ?_, ?_⟩
  · intro hz
    rw [hz, zero_pow (by decide)] at hs
    exact (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)) hs.symm
  · intro n hn
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    change Nat.card (Coinvariants g) ^ 2 = (3 ^ n) ^ 2
    rw [← hcard, hs, hn, Nat.mul_comm 2 n, pow_mul]

#print axioms cardinality

end D5.S3.QuadraticForms.CubicCoinvariantCardinality
