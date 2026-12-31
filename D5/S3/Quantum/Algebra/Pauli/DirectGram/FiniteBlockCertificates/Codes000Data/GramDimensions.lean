/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/GramDimensions
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_gram_dimension000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/GramDimensions.holo_gram_dimension000
   digest: Exact holo_gram_dimension000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CodeQueries

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_gram_dimension000 : directData.holoGrams[0]!.dimension = 67 := by
  exact projection_of_list_query directData.holoGrams 0 ExactGram.dimension 67
    (by decide +kernel)

theorem holo_gram_dimension001 : directData.holoGrams[1]!.dimension = 20 := by
  exact projection_of_list_query directData.holoGrams 1 ExactGram.dimension 20
    (by decide +kernel)

theorem holo_gram_dimension002 : directData.holoGrams[2]!.dimension = 14 := by
  exact projection_of_list_query directData.holoGrams 2 ExactGram.dimension 14
    (by decide +kernel)

theorem holo_gram_dimension003 : directData.holoGrams[3]!.dimension = 9 := by
  exact projection_of_list_query directData.holoGrams 3 ExactGram.dimension 9
    (by decide +kernel)

theorem holo_gram_dimension004 : directData.holoGrams[4]!.dimension = 3 := by
  exact projection_of_list_query directData.holoGrams 4 ExactGram.dimension 3
    (by decide +kernel)

theorem mixed_gram_dimension000 : directData.mixedGrams[0]!.dimension = 67 := by
  exact projection_of_list_query directData.mixedGrams 0 ExactGram.dimension 67
    (by decide +kernel)

theorem mixed_gram_dimension001 : directData.mixedGrams[1]!.dimension = 40 := by
  exact projection_of_list_query directData.mixedGrams 1 ExactGram.dimension 40
    (by decide +kernel)

theorem mixed_gram_dimension002 : directData.mixedGrams[2]!.dimension = 28 := by
  exact projection_of_list_query directData.mixedGrams 2 ExactGram.dimension 28
    (by decide +kernel)

theorem mixed_gram_dimension003 : directData.mixedGrams[3]!.dimension = 18 := by
  exact projection_of_list_query directData.mixedGrams 3 ExactGram.dimension 18
    (by decide +kernel)

theorem mixed_gram_dimension004 : directData.mixedGrams[4]!.dimension = 6 := by
  exact projection_of_list_query directData.mixedGrams 4 ExactGram.dimension 6
    (by decide +kernel)


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
