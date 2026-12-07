/- GID: D5/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PrimeRotorTwoBeat
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two adjacent rational quaternion frames distinguish the direction and lift of a norm-five rotor. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Quaternion

namespace D5.S3.Geometry.UnitQuaternions.PrimeRotorTwoBeat

/-- The bit true denotes the positive sign. -/
def sign (bit : Bool) : ℚ := if bit then 1 else -1

private def axial (a b : ℚ) : ℍ[ℚ] := ⟨a, 0, 0, b⟩

/-- The four lifts are the rational unit z=(-3+4k)/5, its conjugate and their negatives. -/
def step (lift forward : Bool) : ℍ[ℚ] :=
  axial (-3 / 5 * sign lift) (4 / 5 * sign lift * sign forward)

/-- The four possible fixed left factors, in the order 1,i,j,k. -/
def basis : Bool × Bool → ℍ[ℚ]
  | (false, false) => 1
  | (false, true) => ⟨0, 1, 0, 0⟩
  | (true, false) => ⟨0, 0, 1, 0⟩
  | (true, true) => ⟨0, 0, 0, 1⟩

/-- The two lifted frames at consecutive natural times. -/
def frames (h : Bool × Bool) (lift forward : Bool) (m : ℕ) : ℍ[ℚ] × ℍ[ℚ] :=
  (basis h * step lift forward ^ m, basis h * step lift forward ^ (m+1))

/-- Rotate the spatial diagonal i+j+k by quaternion conjugation. -/
def position (q : ℍ[ℚ]) : ℍ[ℚ] := q * ⟨0, 1, 1, 1⟩ * star q

/-- Horizontal squared radius, first height times signed area, and scalar of the lifted relative step. -/
def readings (pair : ℍ[ℚ] × ℍ[ℚ]) : ℚ × ℚ × ℚ :=
  let x := position pair.1
  let y := position pair.2
  (x.imI ^ 2 + x.imJ ^ 2, x.imK * (x.imI * y.imJ - x.imJ * y.imI),
    (star pair.1 * pair.2).re)

private theorem axial_mul (a b c d : ℚ) :
    axial a b * axial c d = axial (a*c-b*d) (a*d+b*c) := by
  ext <;> simp [axial]

private theorem step_powers (lift forward : Bool) (m : ℕ) :
    ∃ a b : ℚ, step lift forward ^ m = axial a b ∧ a ^ 2 + b ^ 2 = 1 := by
  induction m with
  | zero => exact ⟨1, 0, by rfl, by norm_num⟩
  | succ m ih =>
    obtain ⟨a, b, hab, unit⟩ := ih
    rw [pow_succ, hab, step, axial_mul]
    refine ⟨_, _, rfl, ?_⟩
    cases lift <;> cases forward <;> norm_num [sign] <;> linarith only [unit]

private theorem basis_readings (h : Bool × Bool) (a b c d : ℚ) :
    readings (basis h * axial a b, basis h * (axial a b * axial c d)) =
      (2 * (a^2+b^2)^2, 4*c*d*(a^2+b^2)^3, c*(a^2+b^2)) := by
  obtain ⟨u,v⟩ := h
  cases u <;> cases v <;> apply Prod.ext <;> try apply Prod.ext
  all_goals
    simp [readings, position, basis, axial]
    ring

/-- A fixed basis, direction bit, and observation time. -/
structure Setting where
  initial : Bool × Bool
  forward : Bool
  time : ℕ

/-- Three observations as a function of the experimental setting and lift bit. -/
def observe (setting : Setting) (lift : Bool) : ℚ × ℚ × ℚ :=
  readings (frames setting.initial lift setting.forward setting.time)

/-- Every initial basis and every adjacent pair give both signs, with fixed horizontal squared radius two. -/
theorem two_beat_sign_readings (setting : Setting) (lift : Bool) :
    observe setting lift = (2, -48/25 * sign setting.forward, -3/5 * sign lift) := by
  obtain ⟨h, forward, m⟩ := setting
  change readings (frames h lift forward m) = (2, -48/25 * sign forward, -3/5 * sign lift)
  obtain ⟨a, b, hab, unit⟩ := step_powers lift forward m
  rw [frames, pow_succ, hab, step, basis_readings, unit]
  cases lift <;> cases forward <;> norm_num [sign]

end D5.S3.Geometry.UnitQuaternions.PrimeRotorTwoBeat
