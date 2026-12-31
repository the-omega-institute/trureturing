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

open scoped Matrix.Norms.L2Operator in
theorem nuclear_gap_of_blocks
    (hblocks : PauliDirectGramDraft.DirectBlockAssembly.LiteralKernelObligations)
    (B : RegisterMatrix 4) (hB : HasDegree 2 B) (hne : B ≠ 0) :
    2 * ‖B‖ < D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm B := by
  exact PauliDirectGramDraft.DegreeTwoMomentConclusion.nuclear_gap_of_finite_certificate
    (finite_certificate_of_blocks hblocks) B hB hne

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
