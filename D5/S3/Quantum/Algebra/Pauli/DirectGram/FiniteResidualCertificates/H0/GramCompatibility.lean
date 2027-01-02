/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/GramCompatibility
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo0_actual_gram_identity consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/GramCompatibility.holo0_actual_gram_identity
   digest: Exact holo0_actual_gram_identity prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.GramCompatibilitySegments

/-! H0 source-only pilot using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

theorem gram_span_0_512 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 0 512 =
      IntegerResidualData.h0Gram.extract 0 512 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_segment00 gram_segment01

theorem gram_span_512_1024 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 512 1024 =
      IntegerResidualData.h0Gram.extract 512 1024 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_segment02 gram_segment03

theorem gram_span_0_1024 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 0 1024 =
      IntegerResidualData.h0Gram.extract 0 1024 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_span_0_512 gram_span_512_1024

theorem gram_span_1024_1536 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 1024 1536 =
      IntegerResidualData.h0Gram.extract 1024 1536 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_segment04 gram_segment05

theorem gram_span_1792_2304 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 1792 2304 =
      IntegerResidualData.h0Gram.extract 1792 2304 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_segment07 gram_segment08

theorem gram_span_1536_2304 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 1536 2304 =
      IntegerResidualData.h0Gram.extract 1536 2304 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_segment06 gram_span_1792_2304

theorem gram_span_1024_2304 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 1024 2304 =
      IntegerResidualData.h0Gram.extract 1024 2304 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_span_1024_1536 gram_span_1536_2304

theorem gram_span_0_2304 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 0 2304 =
      IntegerResidualData.h0Gram.extract 0 2304 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_span_0_1024 gram_span_1024_2304

theorem gram_span_2304_2816 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 2304 2816 =
      IntegerResidualData.h0Gram.extract 2304 2816 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_segment09 gram_segment10

theorem gram_span_2816_3328 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 2816 3328 =
      IntegerResidualData.h0Gram.extract 2816 3328 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_segment11 gram_segment12

theorem gram_span_2304_3328 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 2304 3328 =
      IntegerResidualData.h0Gram.extract 2304 3328 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_span_2304_2816 gram_span_2816_3328

theorem gram_span_3328_3840 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 3328 3840 =
      IntegerResidualData.h0Gram.extract 3328 3840 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_segment13 gram_segment14

theorem gram_span_4096_4489 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 4096 4489 =
      IntegerResidualData.h0Gram.extract 4096 4489 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_segment16 gram_segment17

theorem gram_span_3840_4489 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 3840 4489 =
      IntegerResidualData.h0Gram.extract 3840 4489 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_segment15 gram_span_4096_4489

theorem gram_span_3328_4489 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 3328 4489 =
      IntegerResidualData.h0Gram.extract 3328 4489 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_span_3328_3840 gram_span_3840_4489

theorem gram_span_2304_4489 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 2304 4489 =
      IntegerResidualData.h0Gram.extract 2304 4489 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_span_2304_3328 gram_span_3328_4489

theorem gram_span_0_4489 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 0 4489 =
      IntegerResidualData.h0Gram.extract 0 4489 := by
  exact extract_join (by decide +kernel) (by decide +kernel) gram_span_0_2304 gram_span_2304_4489

theorem literal_holo0_size :
    Quartic.Generated.LiteralData.holoGram0.numerators.size = 4489 := by
  unfold Quartic.Generated.LiteralData.holoGram0
  simp only [Array.size_append]
  decide +kernel

theorem h0Gram_size :
    IntegerResidualData.h0Gram.size = 4489 := by
  simp only [IntegerResidualData.h0Gram, Array.size_append,
    h0Gram_rows000_size, h0Gram_rows032_size, h0Gram_rows064_size]

theorem holo0_actual_gram_identity :
    Quartic.Generated.LiteralData.holoGram0.numerators = IntegerResidualData.h0Gram := by
  exact extract_complete literal_holo0_size h0Gram_size gram_span_0_4489

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
