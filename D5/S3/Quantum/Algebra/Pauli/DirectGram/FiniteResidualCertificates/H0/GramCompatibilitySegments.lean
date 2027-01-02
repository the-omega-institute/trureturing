/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/GramCompatibilitySegments
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite gram_segment00 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/GramCompatibilitySegments.gram_segment00
   digest: Exact gram_segment00 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.ArraySizes
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticLiterals

/-! H0 source-only pilot using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

theorem gram_segment00 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 0 256 =
      IntegerResidualData.h0Gram.extract 0 256 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment01 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 256 512 =
      IntegerResidualData.h0Gram.extract 256 512 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment02 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 512 768 =
      IntegerResidualData.h0Gram.extract 512 768 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment03 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 768 1024 =
      IntegerResidualData.h0Gram.extract 768 1024 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment04 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 1024 1280 =
      IntegerResidualData.h0Gram.extract 1024 1280 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment05 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 1280 1536 =
      IntegerResidualData.h0Gram.extract 1280 1536 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment06 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 1536 1792 =
      IntegerResidualData.h0Gram.extract 1536 1792 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment07 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 1792 2048 =
      IntegerResidualData.h0Gram.extract 1792 2048 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment08 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 2048 2304 =
      IntegerResidualData.h0Gram.extract 2048 2304 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment09 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 2304 2560 =
      IntegerResidualData.h0Gram.extract 2304 2560 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment10 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 2560 2816 =
      IntegerResidualData.h0Gram.extract 2560 2816 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment11 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 2816 3072 =
      IntegerResidualData.h0Gram.extract 2816 3072 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment12 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 3072 3328 =
      IntegerResidualData.h0Gram.extract 3072 3328 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment13 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 3328 3584 =
      IntegerResidualData.h0Gram.extract 3328 3584 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment14 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 3584 3840 =
      IntegerResidualData.h0Gram.extract 3584 3840 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment15 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 3840 4096 =
      IntegerResidualData.h0Gram.extract 3840 4096 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment16 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 4096 4352 =
      IntegerResidualData.h0Gram.extract 4096 4352 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

theorem gram_segment17 :
    Quartic.Generated.LiteralData.holoGram0.numerators.extract 4352 4489 =
      IntegerResidualData.h0Gram.extract 4352 4489 := by
  unfold Quartic.Generated.LiteralData.holoGram0 IntegerResidualData.h0Gram
  unfold IntegerResidualData.h0GramRows000 IntegerResidualData.h0GramRows032
    IntegerResidualData.h0GramRows064
  simp only [Array.extract_append, Array.size_append]
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
