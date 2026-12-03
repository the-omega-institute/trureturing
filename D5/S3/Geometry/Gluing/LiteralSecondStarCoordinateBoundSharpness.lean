/- GID: D5/S3/Geometry/Gluing/LiteralSecondStarCoordinateBoundSharpness
   generality: G
   mirror-B: D5/B/S3/Geometry/Gluing/LiteralSecondStarCoordinateBoundSharpness
   mirror-E: none(waiver:literal-standard-star-sharpness-core)
   anchors: []
   utility: none
   digest: The literal standard second closed star attains the sharp 25/48 coordinate bound. -/

import D5.S3.Geometry.Gluing.LiteralSecondStarCoordinateBound
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators
open D5.S3.Geometry.Gluing.BarycentricSubdivisionStar
open D5.S3.Geometry.Gluing.LiteralBarycentricSubdivisionStar
open D5.S3.Geometry.Gluing.LiteralSecondStarCoordinateBound

namespace D5.S3.Geometry.Gluing.LiteralSecondStarCoordinateBoundSharpness

theorem literal_standard_closed_star_coordinate_bound_sharp (i : Fin 4) :
    ∃ x ∈ literalClosedStar standardVertices i, x i = (25 : ℝ) / 48 := by
  let π : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hπ : π 0 = i := by
    simp [π, Equiv.swap_apply_def]
  let q : Fin 4 → (Fin 4 → ℝ) :=
    fun k => barycenter standardVertices (prefixFace π k)
  let β : Fin 4 → ℝ := fun _ => (1 / 4 : ℝ)
  let x : Fin 4 → ℝ := barycenter q (Finset.univ : Finset (Fin 4))
  have hβnonneg : ∀ j, 0 ≤ β j := by
    intro j
    simp [β]
  have hβsum : ∑ j, β j = 1 := by
    norm_num [β, Fin.sum_univ_succ]
  have hxrepr : x = ∑ j, β j • q j := by
    calc
      x = ∑ j, faceWeight (Finset.univ : Finset (Fin 4)) j • q j := by
        simpa [x] using
          (barycenter_eq_sum q (Finset.univ : Finset (Fin 4)))
      _ = ∑ j, β j • q j := by
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        simp [β, faceWeight]
  have hqaff : AffineIndependent ℝ q := by
    simpa [q] using parent_flag_affineIndependent π
  have hqstar : x ∈ closedStar q := by
    apply ((actual_closed_and_open_star_iff q hqaff β hβnonneg hβsum x hxrepr).1).2
    intro j hj
    simp [β]
  have hliteral : x ∈ literalClosedStar standardVertices i := by
    exact ((literal_second_closed_and_open_star_iff
      standardVertices standardVertices_affineIndependent i x).1).2
      ⟨π, hπ, hqstar⟩
  refine ⟨x, hliteral, ?_⟩
  have hxi := congrArg (fun v => v i) hxrepr
  simp only [Finset.sum_apply, Pi.smul_apply] at hxi
  have hqcoord : ∀ k, q k i = (((k.val + 1 : ℕ) : ℝ)⁻¹) := by
    intro k
    exact prefix_coordinate π i hπ k
  simp_rw [hqcoord] at hxi
  norm_num [β, Fin.sum_univ_succ] at hxi ⊢
  linarith

end D5.S3.Geometry.Gluing.LiteralSecondStarCoordinateBoundSharpness
