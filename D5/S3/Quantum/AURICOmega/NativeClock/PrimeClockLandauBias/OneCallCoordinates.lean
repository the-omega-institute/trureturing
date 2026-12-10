/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias/OneCallCoordinates
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Walsh coordinates of the normalized one-call Choi matrix. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Fourier
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Walsh coordinates of the normalized one-call Choi matrix. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh
open scoped Quaternion

abbrev Axis := Fin 4
abbrev Label := Fin 8

private def axis : Axis → ℍ[ℚ] :=
  ![⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]

private def coord (x : ℍ[ℚ]) : Axis → ℚ := ![x.re,x.imI,x.imJ,x.imK]

private def mask : Axis → Label := ![0,1,2,4]

private def unit (s : Label) : ℍ[ℚ] :=
  ⟨1/2, (walsh 1 s : ℚ)/2, (walsh 2 s : ℚ)/2, (walsh 4 s : ℚ)/2⟩

private def bilat (l r : ℍ[ℚ]) (io : Axis × Axis) : ℚ :=
  coord (l * axis io.2 * star r) io.1

def basis (u : Axis × Axis) : Axis × Axis → ℚ :=
  fun io => bilat (axis u.1) (axis u.2) io / 2

private def gateVector (s t : Label) : Axis × Axis → ℚ :=
  fun io => bilat (unit s) (unit t) io / 2

def inner (f g : Axis × Axis → ℚ) : ℚ := ∑ io, f io * g io

/-- The sixteen normalized vectorized coordinate actions are orthonormal. -/
theorem basis_orthonormal (a b : Axis × Axis) :
    inner (basis a) (basis b) = if a = b then 1 else 0 := by
  revert a b
  decide +kernel

/-- The normalized vectorized gate coordinate is the product of its two
quaternion signs, divided by four. -/
theorem gate_coordinate (s t : Label) (a : Axis × Axis) :
    inner (basis a) (gateVector s t) =
      (walsh (mask a.1) s : ℚ) * (walsh (mask a.2) t : ℚ) / 4 := by
  revert s t a
  decide +kernel

private def xor (a b : Label) : Label := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩

private theorem character_mul (a b s : Label) :
    walsh (xor a b) s = walsh a s * walsh b s := by
  revert a b s
  decide +kernel

/-- One-use normalized Choi entries are exactly visible Walsh moments divided
by sixteen, for arbitrary real signed gate weights. -/
theorem choi_entry (weight : Label → Label → ℝ) (a b : Axis × Axis) :
    (∑ s, ∑ t, weight s t * (inner (basis a) (gateVector s t) : ℝ) *
      (inner (basis b) (gateVector s t) : ℝ)) =
      (∑ s, ∑ t, weight s t * (walsh (xor (mask a.1) (mask b.1)) s : ℝ) *
        (walsh (xor (mask a.2) (mask b.2)) t : ℝ)) / 16 := by
  simp only [gate_coordinate, character_mul, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast,
    Rat.cast_ofNat, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Exactly the masks zero through six occur on each side of the Choi matrix. -/
theorem one_side_visible (j : Label) :
    (∃ a b : Axis, xor (mask a) (mask b) = j) ↔ j.val ≤ 6 := by
  revert j
  decide +kernel


/-- A Walsh pair occurs in an ordinary one-call Choi matrix when both coordinates
are differences of one quaternion coordinate mask. -/
def oneQueryVisible (first second : Label) : Prop :=
  ∃ a b : Axis × Axis, xor (mask a.1) (mask b.1) = first ∧
    xor (mask a.2) (mask b.2) = second

theorem oneQueryVisible_iff (first second : Label) :
    oneQueryVisible first second ↔ first.val ≤ 6 ∧ second.val ≤ 6 := by
  constructor
  · rintro ⟨a, b, h₁, h₂⟩
    exact ⟨(one_side_visible first).1 ⟨a.1,b.1,h₁⟩,
      (one_side_visible second).1 ⟨a.2,b.2,h₂⟩⟩
  · rintro ⟨firstLt, secondLt⟩
    obtain ⟨a,b,h₁⟩ := (one_side_visible first).2 firstLt
    obtain ⟨c,d,h₂⟩ := (one_side_visible second).2 secondLt
    exact ⟨(a,c),(b,d),h₁,h₂⟩

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates
