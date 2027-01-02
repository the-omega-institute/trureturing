/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/MomentConsumer
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite quantitative_of_blocks consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/MomentConsumer.quantitative_of_blocks
   digest: Exact quantitative_of_blocks prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.SupportedCoefficients
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DegreeTwoMomentConclusion

/- Generated proof source. Elaboration and kernel checking have not run. -/

noncomputable section

open scoped Matrix BigOperators

open D5.S3.Quantum.Algebra.Pauli.PauliDegreeRank

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

/-- Rows, coverage and scaling are supplied by closed proof declarations.
The independent block-map/residual obligations remain explicit. -/
theorem finite_certificate_of_blocks
    (hblocks : PauliDirectGramDraft.DirectBlockAssembly.LiteralKernelObligations) :
    PauliDirectGramDraft.DegreeTwoMomentConclusion.FiniteCertificate := by
  exact {
    compatible := common_integer_Grams_compatible
    rows := integer_rows_checked
    pairCoverage := all_pair_coverage_checked
    blocks := hblocks
  }

theorem quantitative_of_blocks
    (hblocks : PauliDirectGramDraft.DirectBlockAssembly.LiteralKernelObligations)
    (B : RegisterMatrix 4) (hB : HasDegree 2 B) :
    3200 * (Matrix.trace ((Bᴴ * B)^2)).re ≤
      1599 * ((Matrix.trace (Bᴴ * B)).re)^2 := by
  exact PauliDirectGramDraft.NativeDegreeTwoEnumeration.literal_native_degree_two_from_supported
    supported_coefficients_checked
    (PauliDirectGramDraft.DirectBlockAssembly.literal_gramCoefficient_lower_bound hblocks) B hB


end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
