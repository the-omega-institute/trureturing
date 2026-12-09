/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/MarkedAxisCycleReconstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/MarkedAxisCycleReconstruction
   mirror-E: none(waiver:registration-audit-pending)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.CliffordAlgebra.Contraction]
   utility: none
   digest: Contracting along a marked axis reconstructs a unique closed lift. -/


import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
Reconstruction of a closed chain from its off-axis part.

For the zero quadratic form on a coordinate module, take the linear
forms to be the sum of coordinates and the marked-coordinate evaluation.
The marked-coordinate projection then reads the coefficients of exactly
the faces omitting that coordinate.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.SignedFlips.MarkedAxisCycleReconstruction

open CliffordAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Each chain omitting the marked coordinate has a unique closed lift.
The marked contraction of the lift is the negative of the contraction
of its off-axis component by d. -/
theorem existsUnique_closed_lift {Q : QuadraticForm R M} (d ε : Module.Dual R M)
    (e : M) (hd : d e = 1) (hε : ε e = 1) (b : CliffordAlgebra Q)
    (hb : contractLeft ε b = 0) :
    ∃! x : CliffordAlgebra Q, contractLeft d x = 0 ∧
      x - ι Q e * contractLeft ε x = b := by
  let x₀ := b - ι Q e * contractLeft d b
  have hεd : contractLeft ε (contractLeft d b) = 0 := by
    rw [contractLeft_comm, hb, map_zero, neg_zero]
  have hdx₀ : contractLeft d x₀ = 0 := by
    dsimp only [x₀]
    rw [map_sub, contractLeft_ι_mul, hd, one_smul, contractLeft_contractLeft,
      mul_zero, sub_zero, sub_self]
  have hεx₀ : contractLeft ε x₀ = -contractLeft d b := by
    dsimp only [x₀]
    rw [map_sub, contractLeft_ι_mul, hε, one_smul, hεd, mul_zero,
      sub_zero, hb, zero_sub]
  refine ⟨x₀, ⟨hdx₀, ?_⟩, ?_⟩
  · rw [hεx₀, mul_neg, sub_neg_eq_add]
    exact sub_add_cancel _ _
  · intro x hx
    have hdε : contractLeft d (contractLeft ε x) = 0 := by
      rw [contractLeft_comm, hx.1, map_zero, neg_zero]
    have hdb : contractLeft d b = -contractLeft ε x := by
      rw [← hx.2, map_sub, contractLeft_ι_mul, hd, one_smul, hdε,
        mul_zero, sub_zero, hx.1, zero_sub]
    change x = b - ι Q e * contractLeft d b
    rw [hdb, mul_neg, sub_neg_eq_add, ← hx.2, sub_add_cancel]

end D5.S3.Combinatorics.Graph.HypercubeCritical.SignedFlips.MarkedAxisCycleReconstruction
