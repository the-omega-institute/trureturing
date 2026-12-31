/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code010Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code010 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code010Facts.holo_dimension_code010
   digest: Exact holo_dimension_code010 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code010 :
    directData.holoMaps[10]!.representative = 2 := by
  exact projection_of_list_query directData.holoMaps 10 BlockMap.representative 2
    (by decide +kernel)

theorem holo_dimension_code010 :
    ((holoCoordinates directData).gram 10).dimension = 14 :=
  holo_dimension_of_queries directData 10 2 14
    holo_representative_code010 holo_gram_dimension002

theorem holo_shape_code010 :
    directData.holoMaps[10]!.representative < 5 ∧
      directData.holoMaps[10]!.signs.size = directData.holoMaps[10]!.pairNumbers.size ∧
      directData.holoMaps[10]!.pairNumbers.size =
        ((holoCoordinates directData).gram 10).dimension := by
  apply holo_shape_of_queries directData 10 2 14
    holo_representative_code010 (by decide)
  · exact projection_of_list_query directData.holoMaps 10
      (fun m : BlockMap => m.signs.size) 14 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 10
      (fun m : BlockMap => m.pairNumbers.size) 14 (by decide +kernel)
  · exact holo_gram_dimension002

theorem mixed_representative_code010 :
    directData.mixedMaps[10]!.representative = 2 := by
  exact projection_of_list_query directData.mixedMaps 10 BlockMap.representative 2
    (by decide +kernel)

theorem mixed_dimension_code010 :
    ((mixedCoordinates directData).gram 10).dimension = 28 :=
  mixed_dimension_of_queries directData 10 2 28
    mixed_representative_code010 mixed_gram_dimension002

theorem mixed_shape_code010 :
    directData.mixedMaps[10]!.representative < 5 ∧
      directData.mixedMaps[10]!.signs.size = directData.mixedMaps[10]!.pairNumbers.size ∧
      directData.mixedMaps[10]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 10).dimension := by
  apply mixed_shape_of_queries directData 10 2 28
    mixed_representative_code010 (by decide)
  · exact projection_of_list_query directData.mixedMaps 10
      (fun m : BlockMap => m.signs.size) 28 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 10
      (fun m : BlockMap => m.pairNumbers.size) 28 (by decide +kernel)
  · exact mixed_gram_dimension002


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
