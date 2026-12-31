/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/DegreeTwoMomentConclusion
   generality: I
   mirror-B: none(waiver:Internal DegreeTwoMomentConclusion definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticIntLiterals
import D5.S3.Quantum.Algebra.Pauli.DirectGram.NativeDegreeTwoEnumeration
import D5.S3.Quantum.Algebra.Pauli.DirectGram.MatrixMomentConcentration

/- Final uncompiled source assembly. The hypotheses below are explicit finite
literal checks, not the mathematical moment or nuclear-norm conclusions. -/

noncomputable section

open scoped Matrix BigOperators

namespace PauliDirectGramDraft.DegreeTwoMomentConclusion

open D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank

abbrev actualData := Quartic.Generated.directData
abbrev integerData := Quartic.Generated.integerGrams

/-- Complete finite acceptance input for the supplied literal certificate.
Concrete kernel proofs of these facts remain to be produced. -/
structure FiniteCertificate : Prop where
  compatible : integerData.Compatible actualData
  rows : ∀ p : Quartic.Pair,
    Quartic.checkIntSupportedRow integerData actualData p = true
  pairCoverage : Quartic.checkAllPairCoverage actualData = true
  blocks : DirectBlockAssembly.LiteralKernelObligations

/-- Conditional final matrix consumer. No spectral-vector assumption is
present; the certificate hypotheses contain only finite literal checks. -/
theorem quantitative_of_finite_certificate (h : FiniteCertificate)
    (B : RegisterMatrix 4) (hB : HasDegree 2 B) :
    3200 * (Matrix.trace ((Bᴴ * B)^2)).re ≤
      1599 * ((Matrix.trace (Bᴴ * B)).re)^2 := by
  apply NativeDegreeTwoEnumeration.literal_native_degree_two_from_supported
    ?_ (DirectBlockAssembly.literal_gramCoefficient_lower_bound h.blocks) B hB
  intro p q hpq
  obtain ⟨k, hk⟩ :=
    Quartic.checkAllPairCoverage_sound actualData h.pairCoverage p q hpq
  exact Quartic.checkIntRowColumns_sound integerData actualData h.compatible p
    _ (h.rows p) k q hk

open scoped Matrix.Norms.L2Operator in
/-- The exact same certificate feeds the actual nuclear/operator-norm gap.
The universal original UDP-to-UDA problem is not this theorem. -/
theorem nuclear_gap_of_finite_certificate (h : FiniteCertificate)
    (B : RegisterMatrix 4) (hB : HasDegree 2 B) (hne : B ≠ 0) :
    2 * ‖B‖ < D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm B := by
  exact MatrixMomentConcentration.twice_operatorNorm_lt_traceNorm_of_quantitative
    B hne (quantitative_of_finite_certificate h B hB)

end PauliDirectGramDraft.DegreeTwoMomentConclusion
