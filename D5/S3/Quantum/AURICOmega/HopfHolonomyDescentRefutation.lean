/- GID: D5/S3/Quantum/AURICOmega/HopfHolonomyDescentRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfHolonomyDescentRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/AURICOmega/HopfHolonomyDescentRefutation.claim; result=D5/S3/Quantum/AURICOmega/HopfHolonomyDescentRefutation.result; claim=D5/S3/Quantum/AURICOmega/HopfHolonomyDescentRefutation.claim
   digest: A rational shortest-edge holonomy separates two representatives of one fixed-axis Hopf ray. -/

/- The result is the designated refutation of the fixed-axis descent claim.
   It is a concrete exact witness for the transport/composition boundary in books issue #8453.
-/

import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

set_option autoImplicit false
open scoped Quaternion

namespace D5.S3.Quantum.AURICOmega.HopfHolonomyDescentRefutation

noncomputable section

private def axis : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The rational quaternion rotation recorded by the §39.13 shortest-edge loop. -/
def holonomy (q : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨q.re, (15 / 17 : ℝ) * q.imI - (8 / 17 : ℝ) * q.imJ,
    (8 / 17 : ℝ) * q.imI + (15 / 17 : ℝ) * q.imJ, q.imK⟩

/-- The fixed-axis Hopf readout used by the quaternion ray kernel. -/
def hopf (q : ℍ[ℝ]) : ℍ[ℝ] := q * axis * star q

def claim : Prop := hopf (holonomy 1) = hopf (holonomy axis)

theorem result : ¬ claim := by
  intro h
  have hI := congrArg (fun q : ℍ[ℝ] => q.imI) h
  have hJ := congrArg (fun q : ℍ[ℝ] => q.imJ) h
  norm_num [claim, hopf, holonomy, axis, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star] at hI

end
end D5.S3.Quantum.AURICOmega.HopfHolonomyDescentRefutation
