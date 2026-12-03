/- GID: D5/S3/Quantum/QuantumChannels/SkewKrausThirdMoment
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: The real skew Kraus third moment is a sum of squared internal bracket pairings. -/

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
For an arbitrary finite family of real skew matrices, the trace of the cube of
`∑ i, E i ⊗ₖ E i` is the sum of the squared pairings
`-trace ((E a * E b - E b * E a) * E c) / 2`.

The cube expansion follows from distributivity, Kronecker multiplication and
`Matrix.trace_kronecker`. Transposition and trace cyclicity identify the triple
trace with the negative internal bracket pairing on the same proof path.
No orthogonality, normalization, bracket closure or nonemptiness is required.
This is an internal finite-matrix ingredient; the VOA realization and the c=72
calculation are separate applications. `utility: none` records that this general
identity has no standalone numerical certificate or bounded enumeration.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.Quantum.QuantumChannels.SkewKrausThirdMoment

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- The tensor operator associated with a finite real matrix family. -/
def tensorSum (E : ι → Matrix n n ℝ) : Matrix (n × n) (n × n) ℝ :=
  ∑ i, E i ⊗ₖ E i

/-- Pair the actual matrix commutator with a third matrix using `-trace / 2`. -/
def internalBracketPairing (A B C : Matrix n n ℝ) : ℝ :=
  -trace ((A * B - B * A) * C) / 2

private theorem trace_triple_swap (A B C : Matrix n n ℝ)
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hC : Cᵀ = -C) :
    trace (B * A * C) = -trace (A * B * C) := by
  calc
    trace (B * A * C) = trace ((B * A * C)ᵀ) := (trace_transpose _).symm
    _ = -trace (C * A * B) := by
      simp only [transpose_mul, hA, hB, hC, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, Matrix.mul_assoc, trace_neg]
    _ = -trace (A * B * C) :=
      congrArg (fun t : ℝ => -t) (trace_mul_cycle A B C).symm

/-- Skewness converts the commutator pairing into the negative triple trace.
This is the sign and factor-of-two bridge used in the third-moment identity. -/
theorem internalBracketPairing_eq_neg_trace (A B C : Matrix n n ℝ)
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hC : Cᵀ = -C) :
    internalBracketPairing A B C = -trace (A * B * C) := by
  unfold internalBracketPairing
  rw [Matrix.sub_mul, trace_sub, trace_triple_swap A B C hA hB hC]
  ring

private theorem trace_tensorSum_cube_expansion [DecidableEq n]
    (E : ι → Matrix n n ℝ) :
    trace (tensorSum E ^ 3) = ∑ a, ∑ b, ∑ c, trace (E a * E b * E c) ^ 2 := by
  classical
  rw [pow_succ, pow_two]
  simp only [tensorSum, Matrix.sum_mul, Matrix.mul_sum, trace_sum,
    ← mul_kronecker_mul, trace_kronecker, pow_two]
  calc
    _ = ∑ b, ∑ c, ∑ a, trace (E a * E b * E c) * trace (E a * E b * E c) :=
      Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ c, trace (E a * E b * E c) * trace (E a * E b * E c) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The exact third moment equals the sum of squared internal bracket pairings
for any finite family of real skew matrices, with no assumed moment expansion. -/
theorem trace_tensorSum_cube_eq_sum_sq_bracket [DecidableEq n]
    (E : ι → Matrix n n ℝ) (hE : ∀ i, (E i)ᵀ = -E i) :
    trace (tensorSum E ^ 3) =
      ∑ a, ∑ b, ∑ c, internalBracketPairing (E a) (E b) (E c) ^ 2 := by
  rw [trace_tensorSum_cube_expansion]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [internalBracketPairing_eq_neg_trace (E a) (E b) (E c) (hE a) (hE b) (hE c)]
  ring

end D5.S3.Quantum.QuantumChannels.SkewKrausThirdMoment
