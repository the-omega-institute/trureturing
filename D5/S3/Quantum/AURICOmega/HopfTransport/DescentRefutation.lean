/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.claim; result=D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.result; claim=D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.claim
   digest: A rational shortest-edge holonomy separates two representatives of one fixed-axis Hopf ray. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

set_option autoImplicit false
open scoped Quaternion
noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.DescentRefutation

private def axis : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
private def b : ℍ[ℝ] := ⟨3/5, 4/5, 0, 0⟩
private def c : ℍ[ℝ] := ⟨3/5, 0, 4/5, 0⟩

/-- Shortest-edge transport given by two point reflections. -/
private def edge (a b x : ℍ[ℝ]) : ℍ[ℝ] :=
  (Quaternion.normSq (a + b))⁻¹ • ((a + b) * star a * x * star a * (a + b))

private def loop (x : ℍ[ℝ]) : ℍ[ℝ] := edge c 1 (edge b c (edge 1 b x))
private def hopf (q : ℍ[ℝ]) : ℍ[ℝ] := q * axis * star q

local macro "quat" : tactic =>
  `(tactic| norm_num [axis, b, c, edge, loop, hopf, Quaternion.normSq_def',
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star])

/-- Existence of a map on Hopf images realizing the closed transport. -/
def claim : Prop :=
  ∃ f : ℍ[ℝ] → ℍ[ℝ], ∀ q : ℍ[ℝ],
    Quaternion.normSq q = 1 → f (hopf q) = hopf (loop q)

private theorem loop_one : loop 1 = 1 := by
  ext <;> quat

private theorem loop_axis : loop axis = ⟨0, 15 / 17, 8 / 17, 0⟩ := by
  ext <;> quat

private theorem transported_axis_readout :
    hopf (loop axis) = ⟨0, 161 / 289, 240 / 289, 0⟩ := by
  rw [loop_axis]
  ext <;> quat

/-- The input phase representatives 1 and i contradict the proposed map. -/
theorem result : ¬ claim := by
  rintro ⟨f, hf⟩
  have hOne : Quaternion.normSq (1 : ℍ[ℝ]) = 1 := by quat
  have hAxis : Quaternion.normSq axis = 1 := by quat
  have hSame : hopf 1 = hopf axis := by ext <;> quat
  have hOut := (hf 1 hOne).symm.trans ((congrArg f hSame).trans (hf axis hAxis))
  rw [loop_one, transported_axis_readout] at hOut
  have hReadout : (hopf 1).imI = 1 := by quat
  have hGap := congrArg (fun q : ℍ[ℝ] => q.imI) hOut
  change (hopf 1).imI = 161 / 289 at hGap
  rw [hReadout] at hGap
  norm_num at hGap

end D5.S3.Quantum.AURICOmega.HopfTransport.DescentRefutation
