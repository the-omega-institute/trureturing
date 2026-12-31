/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code005Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code005 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code005Facts.holo_dimension_code005
   digest: Exact holo_dimension_code005 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code005 :
    directData.holoMaps[5]!.representative = 2 := by
  exact projection_of_list_query directData.holoMaps 5 BlockMap.representative 2
    (by decide +kernel)

theorem holo_dimension_code005 :
    ((holoCoordinates directData).gram 5).dimension = 14 :=
  holo_dimension_of_queries directData 5 2 14
    holo_representative_code005 holo_gram_dimension002

theorem holo_shape_code005 :
    directData.holoMaps[5]!.representative < 5 ∧
      directData.holoMaps[5]!.signs.size = directData.holoMaps[5]!.pairNumbers.size ∧
      directData.holoMaps[5]!.pairNumbers.size =
        ((holoCoordinates directData).gram 5).dimension := by
  apply holo_shape_of_queries directData 5 2 14
    holo_representative_code005 (by decide)
  · exact projection_of_list_query directData.holoMaps 5
      (fun m : BlockMap => m.signs.size) 14 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 5
      (fun m : BlockMap => m.pairNumbers.size) 14 (by decide +kernel)
  · exact holo_gram_dimension002

theorem mixed_representative_code005 :
    directData.mixedMaps[5]!.representative = 2 := by
  exact projection_of_list_query directData.mixedMaps 5 BlockMap.representative 2
    (by decide +kernel)

theorem mixed_dimension_code005 :
    ((mixedCoordinates directData).gram 5).dimension = 28 :=
  mixed_dimension_of_queries directData 5 2 28
    mixed_representative_code005 mixed_gram_dimension002

theorem mixed_shape_code005 :
    directData.mixedMaps[5]!.representative < 5 ∧
      directData.mixedMaps[5]!.signs.size = directData.mixedMaps[5]!.pairNumbers.size ∧
      directData.mixedMaps[5]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 5).dimension := by
  apply mixed_shape_of_queries directData 5 2 28
    mixed_representative_code005 (by decide)
  · exact projection_of_list_query directData.mixedMaps 5
      (fun m : BlockMap => m.signs.size) 28 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 5
      (fun m : BlockMap => m.pairNumbers.size) 28 (by decide +kernel)
  · exact mixed_gram_dimension002


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
