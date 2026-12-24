/- GID: D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/MixedWordTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordered signed matrix product of a finite mixed Tribonacci edge word avoids the exponent minus one trace. -/

import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.Proof

/-!
# The Tribonacci edge trace at exponent minus one

This statement is sourced by Requests #2048 and the archived Octant Tribonacci
experiment at revision `10a60338a37a08423a693f26b4550fe5d9fabef7`.
Neither higher negative exponents nor nonperiodic escape is asserted here.
-/

namespace D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.MixedWordTrace
set_option autoImplicit false

open TribonacciEdgeWord

/-- Ordered trace of the raw word, with false for the matrix with first row
`(1, -1)`, and true for the matrix with first row `(θ, 0)`. -/
def orderedTrace (θ : ℝ) (w : List Bool) : ℝ :=
  TribonacciEdgeWord.trace
    (TribonacciEdgeMany.pairs (w.map (TribonacciEdgeWord.raw θ)))

/-- Every finite mixed word misses the exponent-minus-one trace. -/
theorem mixed_word_trace_ne_exponent_minus_one (θ : ℝ)
    (hLower : 1 < θ) (hUpper : θ < 2) (hCubic : θ ^ 3 = θ ^ 2 + θ + 1)
    (w : List Bool) (hA : false ∈ w) (hB : true ∈ w) :
    orderedTrace θ w ≠ 1 / θ + θ ^ (w.length + 1) := by
  apply raw_trace_mixed_exclusion θ _ w hA hB
  intro ps hne hp
  by_cases hh : 6 ≤ ps.length
  · exact raw_many_run_trace_exclusion θ hLower hCubic ps hh hp
  by_cases ho : ps.length = 1
  · obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp ho
    obtain ⟨i,j⟩ := p
    have hz := hp (i,j) (by simp)
    exact raw_two_run_trace_exclusion θ hLower hUpper hCubic i j hz.1 hz.2
  have hpos : ps.length ≠ 0 := by simpa using hne
  exact middle_runs θ hLower hUpper hCubic ps (by omega) (by omega) hp

end D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.MixedWordTrace
