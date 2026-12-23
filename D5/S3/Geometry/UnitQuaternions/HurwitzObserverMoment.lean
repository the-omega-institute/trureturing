/- GID: D5/S3/Geometry/UnitQuaternions/HurwitzObserverMoment
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HurwitzObserverMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Homogeneous identities for the Hurwitz sixth moment and the rotation permanent. -/

import D5.S3.Geometry.UnitQuaternions.HurwitzMirrorDiscriminant
import Mathlib.LinearAlgebra.Matrix.Permanent

/-! The Hurwitz comparison moment is an affine function of the rotation
permanent on unit quaternions. The two polynomial identities extend to all
quaternions by using the rotation numerator before division by squared norm. -/

open scoped Quaternion

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.HurwitzObserverMoment

open HurwitzMirrorDiscriminant (dot reference)
open HurwitzEndpointMoment (unit sign)

/-- Unnormalized matrix of conjugation by a quaternion and its star. -/
def rotationNumerator (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  let w := q.re
  let x := q.imI
  let y := q.imJ
  let z := q.imK
  !![w^2 + x^2 - y^2 - z^2, 2 * (x*y - w*z), 2 * (x*z + w*y);
     2 * (x*y + w*z), w^2 - x^2 + y^2 - z^2, 2 * (y*z - w*x);
     2 * (x*z - w*y), 2 * (y*z + w*x), w^2 - x^2 - y^2 + z^2]

/-- Sum over the twenty-four signed Hurwitz references, using even powers. -/
def sixthMoment (q : ℍ[ℝ]) : ℝ :=
  2 * ∑ r : Fin 12, dot (reference r) q ^ 6

/-- Entrywise power sum of the homogeneous rotation matrix. -/
def powerSum (q : ℍ[ℝ]) (d : ℕ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, rotationNumerator q i j ^ d

private def permutations : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2),
    (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

private theorem permutations_bijective : Function.Bijective permutations := by
  apply (Fintype.bijective_iff_injective_and_card permutations).mpr
  constructor
  · change ∀ x y : Fin 6, permutations x = permutations y → x = y
    decide
  · norm_num [Fintype.card_perm]

private theorem permanent_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.permanent M =
      M 0 0 * M 1 1 * M 2 2 + M 1 0 * M 0 1 * M 2 2 +
      M 2 0 * M 1 1 * M 0 2 + M 0 0 * M 2 1 * M 1 2 +
      M 2 0 * M 0 1 * M 1 2 + M 1 0 * M 2 1 * M 0 2 := by
  rw [Matrix.permanent, ← permutations_bijective.sum_comp
    (fun σ => ∏ i : Fin 3, M (σ i) i)]
  simp [permutations, Fin.sum_univ_succ, Fin.prod_univ_three, Equiv.swap_apply_def]
  ring

private theorem reference_coordinates :
    reference = ![(1 : ℍ[ℝ]), ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩,
      unit (false, false, false), unit (false, false, true),
      unit (false, true, false), unit (false, true, true),
      unit (true, false, false), unit (true, false, true),
      unit (true, true, false), unit (true, true, true)] := rfl

set_option maxRecDepth 2048 in
/-- The sixth Hurwitz comparison moment recovers the permanent on unit spinors. -/
theorem sixthMoment_eq_permanent (q : ℍ[ℝ]) :
    sixthMoment q = (15 / 8) * Quaternion.normSq q ^ 3 +
      (3 / 8) * Matrix.permanent (rotationNumerator q) := by
  rw [sixthMoment, reference_coordinates]
  simp [Fin.sum_univ_succ, dot, unit, sign,
    permanent_fin_three, rotationNumerator, Quaternion.normSq_def']
  ring

/-- The permanent square is determined by the fourth and sixth entrywise sums. -/
theorem permanent_sq_eq_powerSums (q : ℍ[ℝ]) :
    Matrix.permanent (rotationNumerator q) ^ 2 =
      4 * Quaternion.normSq q ^ 6 - 5 * Quaternion.normSq q ^ 2 * powerSum q 4 +
        4 * powerSum q 6 := by
  simp [permanent_fin_three, powerSum, rotationNumerator, Fin.sum_univ_three,
    Quaternion.normSq_def']
  ring

end D5.S3.Geometry.UnitQuaternions.HurwitzObserverMoment
