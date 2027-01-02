/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/GramCompatibility
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite mixed0_actual_gram_identity consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/GramCompatibility.mixed0_actual_gram_identity
   digest: Exact mixed0_actual_gram_identity prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.GramCompatibilitySegments

/-! K0 source-only metadata using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

theorem gram_span_0_512 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 0 512 =
      IntegerResidualData.k0Gram.extract 0 512 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_segment00 gram_segment01

theorem gram_span_512_1024 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 512 1024 =
      IntegerResidualData.k0Gram.extract 512 1024 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_segment02 gram_segment03

theorem gram_span_0_1024 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 0 1024 =
      IntegerResidualData.k0Gram.extract 0 1024 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_span_0_512 gram_span_512_1024

theorem gram_span_1024_1536 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 1024 1536 =
      IntegerResidualData.k0Gram.extract 1024 1536 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_segment04 gram_segment05

theorem gram_span_1792_2304 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 1792 2304 =
      IntegerResidualData.k0Gram.extract 1792 2304 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_segment07 gram_segment08

theorem gram_span_1536_2304 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 1536 2304 =
      IntegerResidualData.k0Gram.extract 1536 2304 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_segment06 gram_span_1792_2304

theorem gram_span_1024_2304 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 1024 2304 =
      IntegerResidualData.k0Gram.extract 1024 2304 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_span_1024_1536 gram_span_1536_2304

theorem gram_span_0_2304 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 0 2304 =
      IntegerResidualData.k0Gram.extract 0 2304 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_span_0_1024 gram_span_1024_2304

theorem gram_span_2304_2816 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 2304 2816 =
      IntegerResidualData.k0Gram.extract 2304 2816 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_segment09 gram_segment10

theorem gram_span_2816_3328 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 2816 3328 =
      IntegerResidualData.k0Gram.extract 2816 3328 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_segment11 gram_segment12

theorem gram_span_2304_3328 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 2304 3328 =
      IntegerResidualData.k0Gram.extract 2304 3328 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_span_2304_2816 gram_span_2816_3328

theorem gram_span_3328_3840 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 3328 3840 =
      IntegerResidualData.k0Gram.extract 3328 3840 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_segment13 gram_segment14

theorem gram_span_4096_4489 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 4096 4489 =
      IntegerResidualData.k0Gram.extract 4096 4489 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_segment16 gram_segment17

theorem gram_span_3840_4489 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 3840 4489 =
      IntegerResidualData.k0Gram.extract 3840 4489 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_segment15 gram_span_4096_4489

theorem gram_span_3328_4489 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 3328 4489 =
      IntegerResidualData.k0Gram.extract 3328 4489 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_span_3328_3840 gram_span_3840_4489

theorem gram_span_2304_4489 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 2304 4489 =
      IntegerResidualData.k0Gram.extract 2304 4489 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_span_2304_3328 gram_span_3328_4489

theorem gram_span_0_4489 :
    Quartic.Generated.LiteralData.mixedGram0.numerators.extract 0 4489 =
      IntegerResidualData.k0Gram.extract 0 4489 := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_join (by decide +kernel) (by decide +kernel) gram_span_0_2304 gram_span_2304_4489

theorem literal_mixed0_size :
    Quartic.Generated.LiteralData.mixedGram0.numerators.size = 4489 := by
  unfold Quartic.Generated.LiteralData.mixedGram0
  simp only [Array.size_append]
  decide +kernel

theorem k0Gram_size :
    IntegerResidualData.k0Gram.size = 4489 := by
  simp only [IntegerResidualData.k0Gram, Array.size_append,
    k0Gram_rows000_size, k0Gram_rows032_size, k0Gram_rows064_size]

theorem mixed0_actual_gram_identity :
    Quartic.Generated.LiteralData.mixedGram0.numerators = IntegerResidualData.k0Gram := by
  exact PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.extract_complete literal_mixed0_size k0Gram_size gram_span_0_4489

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
