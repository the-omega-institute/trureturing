/- GID: D5/S3/Analytic/OrderedHamiltonTurnResponse
   generality: G
   mirror-B: D5/B/S3/Analytic/OrderedHamiltonTurnResponse
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: reconstruct a Hamilton commutator from three ordered scalar readings -/

import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.OrderedHamiltonTurnResponse

/-- The imaginary cross product of the two Hamilton factors, represented as a pure quaternion. -/
noncomputable def normal (a b : Quaternion ℝ) : Quaternion ℝ :=
  ⟨0, a.imJ*b.imK - a.imK*b.imJ, a.imK*b.imI - a.imI*b.imK,
    a.imI*b.imJ - a.imJ*b.imI⟩

/-- Signed scalar triple product of the three imaginary components. -/
noncomputable def triple (a b t : Quaternion ℝ) : ℝ :=
  (normal a b).imI*t.imI + (normal a b).imJ*t.imJ + (normal a b).imK*t.imK

noncomputable def rightGap (a b t : Quaternion ℝ) : ℝ := ((a*b)*t).re - ((b*a)*t).re

noncomputable def leftGap (a b t : Quaternion ℝ) : ℝ := (t*(a*b)).re - (t*(b*a)).re

/-- Two products in opposite orders have the same scalar part. -/
theorem scalar_swap (a b : Quaternion ℝ) : (a*b).re = (b*a).re := by
  simp only [Quaternion.re_mul]
  ring

/-- The additive commutator is twice the pure cross product. -/
theorem commutator_eq (a b : Quaternion ℝ) : a*b - b*a = normal a b + normal a b := by
  ext <;> simp [normal, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

/-- Right continuation measures the oriented scalar triple product. -/
theorem right_response (a b t : Quaternion ℝ) : rightGap a b t = -2*triple a b t := by
  simp [rightGap, triple, normal, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

/-- Left continuation gives the same signed difference. -/
theorem left_response (a b t : Quaternion ℝ) : leftGap a b t = -2*triple a b t := by
  unfold leftGap
  rw [scalar_swap t (a*b), scalar_swap t (b*a)]
  exact right_response a b t

noncomputable def axisI : Quaternion ℝ := ⟨1,1,0,0⟩
noncomputable def axisJ : Quaternion ℝ := ⟨1,0,1,0⟩
noncomputable def axisK : Quaternion ℝ := ⟨1,0,0,1⟩

/-- The three coordinate continuations reconstruct all imaginary commutator components. -/
theorem reconstruct (a b : Quaternion ℝ) : a*b-b*a =
    ⟨0,-rightGap a b axisI,-rightGap a b axisJ,-rightGap a b axisK⟩ := by
  rw [commutator_eq, right_response, right_response, right_response]
  ext <;> simp [normal, triple, axisI, axisJ, axisK] <;> ring

/-- The coordinate readouts agree in both orders exactly when the Hamilton factors commute. -/
theorem references_iff_commute (a b : Quaternion ℝ) :
    (rightGap a b axisI = 0 ∧ rightGap a b axisJ = 0 ∧ rightGap a b axisK = 0) ↔
      a*b = b*a := by
  constructor
  · rintro ⟨hi,hj,hk⟩
    apply sub_eq_zero.mp
    rw [reconstruct, hi, hj, hk]
    ext <;> simp <;> rfl
  · intro h
    simp [rightGap, h]

end D5.S3.Analytic.OrderedHamiltonTurnResponse
