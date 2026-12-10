/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATNegativeDiagonalWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATNegativeDiagonalWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compute the complete scalar curve of a single negative diagonal cell amid zeros, and bound the precision of the nonnegative diagonal interpolation grid. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATWeightedArrowSamples
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPolynomialQueryTradeoff

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeDiagonalWitness
open Finset
open KleinOctantSATArrowBoardModels (I)
open KleinOctantSATArrowBoardSum (weightedMatrix top)
open KleinOctantSATTwoClauseRookCurve (curve)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open KleinOctantSATRationalBoardClearing (inputBits entryBits)
open KleinOctantSATScalarGridExtension (grid)
set_option autoImplicit false

def diagonal (d : ℕ) (i : I d) : ℚ := if i=0 then -1 else 0
def witness (d : ℕ) := Matrix.diagonal (diagonal d)
def value (d : ℕ) (t : ℚ) := (1+t)^(d+1)+t*(1+t)^d

private theorem as_arrow (d : ℕ) : witness d=weightedMatrix (diagonal d) (fun _ => 0) := by
  funext i j
  by_cases e : i=j <;> by_cases hi : i=0 <;> simp_all [witness,weightedMatrix,diagonal]
  exact Ne.symm e

theorem curve_value (d : ℕ) (t : ℚ) : (curve (witness d)).eval t=value d t := by
  rw [as_arrow,KleinOctantSATWeightedArrowSamples.evaluate _ _ rfl (fun _ => le_rfl)]
  rw [sum_eq_single (0 : I d)]
  · simp [value,top,diagonal,SignedPermanentInterpolation.entry,KleinOctantSATWeightedArrowSamples.omitted]
  · intro j _ hj
    simp [top,diagonal,hj,SignedPermanentInterpolation.entry]
  · simp

theorem file_value (d : ℕ) (t : ℚ) : fileValue (witness d) t=value d t := by
  simpa only [fileValue,KleinOctantSATTwoClauseNonnegativeQueries.sample,Option.getD_some]
    using curve_value d t

theorem at_permanent (d : ℕ) : (witness d).permanent=value d (-1) := by
  rw [←KleinOctantSATTwoClauseRookCurve.at_signed,curve_value]

private theorem diagonal_cost {k h : ℕ} (x : Fin k → ℚ)
    (hdiag : ∀ i,entryBits (x i)≤1+h) : inputBits (Matrix.diagonal x)≤k*k+k*h := by
  have cell (i j : Fin k) : entryBits (Matrix.diagonal x i j)≤1+(if i=j then h else 0) := by
    by_cases eq : i=j
    · subst j; simpa using hdiag i
    · simp [eq,entryBits,Nat.size_one]
  have h := sum_le_sum (s:=univ) (fun (j : Fin k) _ => sum_le_sum (s:=univ) (fun i _ => cell i j))
  simpa [inputBits,sum_add_distrib,Nat.mul_add] using h

theorem grid_cost {k h : ℕ} (x : Fin k → ℚ) (hx : ∀ i,x i∈grid (2^h)) :
    inputBits (Matrix.diagonal x)≤k*k+k*h := by
  apply diagonal_cost
  intro i
  obtain ⟨a,ha,he⟩ := mem_image.mp (hx i)
  have bits := Nat.size_le.mpr (mem_range.mp ha)
  simpa [←he,entryBits,Nat.add_comm] using bits

theorem witness_cost (d : ℕ) {h : ℕ} (hh : 0<h) : inputBits (witness d)≤(d+1)*(d+1)+(d+1)*h := by
  apply diagonal_cost
  intro i
  by_cases hi : i=0 <;> simp [diagonal,hi,entryBits,Nat.size_one]; omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeDiagonalWitness
