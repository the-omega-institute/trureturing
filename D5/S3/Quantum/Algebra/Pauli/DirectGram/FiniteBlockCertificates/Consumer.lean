/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/SupportedCoefficients.supported_coefficients_checked,D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.literal_kernel_obligations
   digest: Exact Pauli certificate assembly yields a complex four-qubit moment bound and nuclear norm gap. -/

/-
This source candidate adds delivery metadata to the existing consumer only.
All four original public theorem types and their proof bodies are preserved.
The numeric reduction consumes the full actual coefficient identities and
block-map/residual checks on the same 67-coordinate four-qubit carrier.
Its utility classification and live dependencies still require the current
compiler report and independent review. No acceptance is asserted here.
Four-slot audits for the four declarations remain unfinished under
https://github.com/the-omega-institute/trureturing/issues/48369.
-/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.MomentConsumer

/- Closed certificate source only. No Lean elaboration or kernel acceptance is claimed. -/

noncomputable section

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly

open D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank
open scoped Matrix BigOperators

/-- The finite literal obligations are now supplied by closed certificate sources. -/
theorem literal_kernel_obligations : LiteralKernelObligations :=
  ⟨block_maps_checked, FiniteResidualCertificates.all_representatives_checked⟩

theorem finite_certificate : DegreeTwoMomentConclusion.FiniteCertificate :=
  Quartic.Generated.FiniteRowCertificates.finite_certificate_of_blocks
    literal_kernel_obligations

/-- The matrix theorem has only its original degree premise. -/
theorem degree_two_quantitative (B : RegisterMatrix 4) (hB : HasDegree 2 B) :
    3200 * (Matrix.trace ((Bᴴ * B)^2)).re ≤
      1599 * ((Matrix.trace (Bᴴ * B)).re)^2 := by
  exact Quartic.Generated.FiniteRowCertificates.quantitative_of_blocks
    literal_kernel_obligations B hB

open scoped Matrix.Norms.L2Operator in
theorem degree_two_nuclear_gap (B : RegisterMatrix 4)
    (hB : HasDegree 2 B) (hne : B ≠ 0) :
    2 * ‖B‖ < D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm B := by
  exact DegreeTwoMomentConclusion.nuclear_gap_of_finite_certificate
    finite_certificate B hB hne

/-- A compiled nonzero inhabitant of the original hypothesis domain. -/
example : ∃ B : RegisterMatrix 4, HasDegree 2 B ∧ B ≠ 0 := by
  obtain ⟨B, hB, hne, _⟩ :=
    D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank.exists_sharp_degree_rank 4 2 (by decide)
  exact ⟨B, hB, hne⟩

end PauliDirectGramDraft.FiniteBlockCertificates
