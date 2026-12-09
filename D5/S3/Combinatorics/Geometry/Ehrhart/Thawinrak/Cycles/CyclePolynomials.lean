/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/CyclePolynomials
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cycle Polynomials for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.AnchoredPermutations
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Equiv Equiv.Perm Finset
open scoped BigOperators
open Polynomial

namespace ThawinrakCycles

noncomputable def geom (n : ℕ) : ℚ[X] := ∑ j ∈ range (n + 1), X ^ j

noncomputable def principalSum (r : ℕ) : ℚ[X] :=
  ∑ σ : Anchored r, X * cycleWeight geom (remainingLengths σ)

noncomputable def phi (a : ℕ) : ℚ[X] :=
  C ((a.factorial : ℚ)⁻¹) * ∏ i ∈ range a, (1 - C (i : ℚ) * (1 - X))

noncomputable def sourceT (r : ℕ) : ℚ[X] :=
  ∑ s ∈ range (r + 1), C (r.choose s : ℚ) * phi (s + 2)

end ThawinrakCycles
