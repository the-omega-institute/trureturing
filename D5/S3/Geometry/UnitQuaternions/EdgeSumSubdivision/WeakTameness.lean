/- GID: D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/WeakTameness
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/WeakTameness
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/WeakTameness.claim; result=D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/WeakTameness.result; claim=D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/WeakTameness.claim
   digest: For independent triples with nonnegative inner products, the cone condition on edges of squared length above two does not force every edge to be a mirror edge or a cone edge. -/

import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weak tameness does not imply tameness

The gap law holds for weakly tame tuples, where only edges of squared length above two are
restricted. The finer description of the edges with equal norms uses tameness, where every edge
is a mirror edge or a cone edge and all inner products are nonnegative. The vectors
`e₁, e₂, (3/5, 3/10, 1/10)` separate the two conditions on the edges. Their inner products are
nonnegative, and all their edges have squared length at most two, so they are weakly tame. The
vector `e₁ - e₂` has the inner product `3/10` with the third vector, so this edge is not a mirror
edge. Its inner products with `e₁` and `e₂` are `1` and `-1`, so it is not a cone edge.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped InnerProductSpace

namespace D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.WeakTameness

open D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw

/-- The assertion that every linearly independent weakly tame triple with nonnegative inner products
in Euclidean three-space is tame. -/
def claim : Prop :=
  ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ v → (∀ i j, 0 ≤ ⟪v i, v j⟫_ℝ) →
    WeaklyTame v → Tame v

/-- Weak tameness does not imply tameness, even for nonnegative inner products. The vectors
`e₁, e₂, (3/5, 3/10, 1/10)` are linearly independent and weakly tame and have nonnegative inner
products, and their edge `e₁ - e₂` is neither a mirror edge nor a cone edge. -/
theorem result : ¬ claim := by
  intro hclaim
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[3 / 5, 3 / 10, 1 / 10]]
  have hT : Tame v := by
    refine hclaim v ?_ ?_ ?_
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have h (a : Fin 3) := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z a) hg
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp [v, Fin.sum_univ_three] at h0 h1 h2
      intro i
      fin_cases i <;> simp <;> simp_all
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [v, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · intro i j hlong
      exfalso
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hlong
      fin_cases i <;> fin_cases j <;> simp [v] at hlong <;> norm_num at hlong
  rcases hT.mirror_or_cone 0 1 (by decide) with h | h | h
  · have := h.2.2 2 (by decide) (by decide)
    simp [v, PiLp.inner_apply, Fin.sum_univ_three] at this
    norm_num at this
  · have := h 1
    simp only [forwardCone, Set.mem_ofPred_eq] at this
    have h0 := mul_nonneg (Real.sqrt_nonneg (max 0 (‖v 0 - v 1‖ ^ 2 - 2))) (norm_nonneg (v 1))
    have h1 : ⟪v 0 - v 1, v 1⟫_ℝ = -1 := by
      simp [v, PiLp.inner_apply, Fin.sum_univ_three]
    linarith
  · have := h 0
    simp only [forwardCone, Set.mem_ofPred_eq] at this
    have h0 := mul_nonneg (Real.sqrt_nonneg (max 0 (‖v 1 - v 0‖ ^ 2 - 2))) (norm_nonneg (v 0))
    have h1 : ⟪v 1 - v 0, v 0⟫_ℝ = -1 := by
      simp [v, PiLp.inner_apply, Fin.sum_univ_three]
    linarith

end D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.WeakTameness
