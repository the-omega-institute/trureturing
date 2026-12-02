/- GID: D5/S3/FiniteGroups/Dihedral/DscInfiniteOrder
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/Dihedral/DscInfiniteOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.GroupTheory.SpecificGroups.Dihedral]
   utility: none
   digest: The infinite dihedral group is DSC and its unit rotation has infinite order. -/

import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# A DSC group with an infinite-order element

This answers the existence question in Barber–Ruškuc,
[arXiv:2602.17286v2, §1, printed p. 2](https://arxiv.org/abs/2602.17286v2).
-/

set_option autoImplicit false

namespace BarberRuskuc

/-- Every reflexive, multiplicatively compatible relation on the carrier is an
equivalence relation. The compatible equivalence relation is then a semigroup congruence. -/
def IsDSC (G : Type*) [Mul G] : Prop :=
  ∀ R : G → G → Prop, (∀ x : G, R x x) →
    (∀ ⦃x y u v : G⦄, R x y → R u v → R (x * u) (y * v)) →
    Equivalence R

/-- A group is DSC if every element is conjugate to its inverse. -/
theorem isDSC_of_conjugate_to_inverse {G : Type*} [Group G]
    (hInv : ∀ a : G, ∃ c : G, c * a * c⁻¹ = a⁻¹) : IsDSC G := by
  intro R hRefl hMul
  refine ⟨hRefl, ?_, ?_⟩
  · intro x y hxy
    have hNormalized : R (x * y⁻¹) 1 := by
      simpa only [mul_inv_cancel] using hMul hxy (hRefl y⁻¹)
    obtain ⟨c, hc⟩ := hInv (x * y⁻¹)
    have hInverted : R ((x * y⁻¹)⁻¹) 1 := by
      simpa only [hc, mul_one, mul_inv_cancel] using
        hMul (hMul (hRefl c) hNormalized) (hRefl c⁻¹)
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, one_mul] using
      hMul hInverted (hRefl x)
  · intro x y z hxy hyz
    simpa only [mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one, one_mul] using
      hMul (hMul hxy (hRefl y⁻¹)) hyz

/-- The infinite dihedral group is DSC. The reflection `sr 0` reverses each
rotation, and each reflection equals its own inverse. -/
theorem infinite_dihedral_isDSC : IsDSC (DihedralGroup 0) := by
  apply isDSC_of_conjugate_to_inverse
  intro a
  cases a with
  | r i =>
      refine ⟨DihedralGroup.sr 0, ?_⟩
      simp only [DihedralGroup.inv_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, zero_add, zero_sub]
  | sr i =>
      refine ⟨1, ?_⟩
      simp only [inv_one, one_mul, mul_one, DihedralGroup.inv_sr]

/-- Every positive power of the unit rotation differs from the identity. -/
theorem infinite_dihedral_rotation_pow_ne_one :
    ∀ n : ℕ, 0 < n → (DihedralGroup.r 1 : DihedralGroup 0) ^ n ≠ 1 :=
  orderOf_eq_zero_iff'.mp DihedralGroup.orderOf_r_one

/-- A DSC group containing an element of infinite order exists. -/
theorem exists_dsc_group_with_infinite_order_element :
    ∃ (G : Type) (group : Group G),
      letI := group
      IsDSC G ∧ ∃ g : G, ∀ n : ℕ, 0 < n → g ^ n ≠ 1 := by
  exact ⟨DihedralGroup 0, inferInstance, infinite_dihedral_isDSC,
    DihedralGroup.r 1, infinite_dihedral_rotation_pow_ne_one⟩

end BarberRuskuc
