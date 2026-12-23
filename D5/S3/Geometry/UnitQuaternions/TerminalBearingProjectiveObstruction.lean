/- GID: D5/S3/Geometry/UnitQuaternions/TerminalBearingProjectiveObstruction
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/TerminalBearingProjectiveObstruction
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Geometry/UnitQuaternions/TerminalBearingProjectiveObstruction.claim; result=D5/S3/Geometry/UnitQuaternions/TerminalBearingProjectiveObstruction.result; claim=D5/S3/Geometry/UnitQuaternions/TerminalBearingProjectiveObstruction.claim
   digest: Two signed native gate routes through the same projective samples and positive Gram determinant have different squared terminal tangent comparisons. -/

import D5.S3.Geometry.UnitQuaternions.TerminalTangentBearing
import D5.S3.Quantum.AURICOmega.HurwitzGateRelation

open scoped Quaternion

namespace D5.S3.Geometry.UnitQuaternions.TerminalBearingProjectiveObstruction

open D5.S3.Quantum.AURICOmega.HurwitzGateRelation (Gate action)
open TerminalTangentBearing (dot comparison gramDet terminal_tangent_bearing)

private abbrev Schedule := Gate × Gate

private def midpoint (x : ℍ[ℚ]) (route : Schedule) : ℍ[ℚ] :=
  action route.1 x

private def endpoint (x : ℍ[ℚ]) (route : Schedule) : ℍ[ℚ] :=
  action route.2 (midpoint x route)

private def admissible (x m y : ℍ[ℚ]) : Prop :=
  Quaternion.normSq x = 1 ∧ Quaternion.normSq m = 1 ∧ Quaternion.normSq y = 1 ∧
    dot x y = 0 ∧ -1 < dot x m ∧ -1 < dot m y

/-- The projective samples, signed endpoints and positive Gram determinant
determine the squared terminal comparison on admissible two-gate schedules. -/
def claim : Prop :=
  ∀ (x : ℍ[ℚ]) (first second : Schedule),
    let m₁ := midpoint x first
    let m₂ := midpoint x second
    let y₁ := endpoint x first
    let y₂ := endpoint x second
    admissible x m₁ y₁ → admissible x m₂ y₂ →
    y₁ = y₂ → (m₁ = m₂ ∨ m₁ = -m₂) →
    0 < gramDet x m₁ y₁ → gramDet x m₁ y₁ = gramDet x m₂ y₂ →
    comparison x m₁ y₁ ^ 2 = comparison x m₂ y₂ ^ 2

/-- The native schedules (21, 52) and (59, 41) violate projective determinacy. -/
theorem result : ¬ claim := by
  intro h
  let first : Schedule := (21, 52)
  let second : Schedule := (59, 41)
  have firstOK : admissible 1 (midpoint 1 first) (endpoint 1 first) := by
    unfold admissible
    decide +kernel
  have secondOK : admissible 1 (midpoint 1 second) (endpoint 1 second) := by
    unfold admissible
    decide +kernel
  have gram_eq (m y : ℍ[ℚ]) (valid : admissible 1 m y) :
      gramDet 1 m y = 1 - dot 1 m ^ 2 - dot m y ^ 2 := by
    obtain ⟨hx, hm, hy, hxy, hp, hq⟩ := valid
    exact (terminal_tangent_bearing 1 m y hx hm hy hxy hp hq).1
  have gramFirst : gramDet 1 (midpoint 1 first) (endpoint 1 first) = 1 / 2 := by
    rw [gram_eq _ _ firstOK]
    decide +kernel
  have gramSecond : gramDet 1 (midpoint 1 second) (endpoint 1 second) = 1 / 2 := by
    rw [gram_eq _ _ secondOK]
    decide +kernel
  have agrees := h 1 first second firstOK secondOK
    (by apply Quaternion.ext <;> decide +kernel)
    (Or.inr (by apply Quaternion.ext <;> decide +kernel))
    (gramFirst ▸ (by decide +kernel : (0 : ℚ) < 1 / 2))
    (gramFirst.trans gramSecond.symm)
  have differs : comparison 1 (midpoint 1 first) (endpoint 1 first) ^ 2 ≠
      comparison 1 (midpoint 1 second) (endpoint 1 second) ^ 2 := by
    decide +kernel
  exact differs agrees

end D5.S3.Geometry.UnitQuaternions.TerminalBearingProjectiveObstruction
