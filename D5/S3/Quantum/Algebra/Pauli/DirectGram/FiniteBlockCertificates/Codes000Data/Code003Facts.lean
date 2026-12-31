/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code003Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code003 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code003Facts.holo_dimension_code003
   digest: Exact holo_dimension_code003 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code003 :
    directData.holoMaps[3]!.representative = 2 := by
  exact projection_of_list_query directData.holoMaps 3 BlockMap.representative 2
    (by decide +kernel)

theorem holo_dimension_code003 :
    ((holoCoordinates directData).gram 3).dimension = 14 :=
  holo_dimension_of_queries directData 3 2 14
    holo_representative_code003 holo_gram_dimension002

theorem holo_shape_code003 :
    directData.holoMaps[3]!.representative < 5 ∧
      directData.holoMaps[3]!.signs.size = directData.holoMaps[3]!.pairNumbers.size ∧
      directData.holoMaps[3]!.pairNumbers.size =
        ((holoCoordinates directData).gram 3).dimension := by
  apply holo_shape_of_queries directData 3 2 14
    holo_representative_code003 (by decide)
  · exact projection_of_list_query directData.holoMaps 3
      (fun m : BlockMap => m.signs.size) 14 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 3
      (fun m : BlockMap => m.pairNumbers.size) 14 (by decide +kernel)
  · exact holo_gram_dimension002

theorem mixed_representative_code003 :
    directData.mixedMaps[3]!.representative = 2 := by
  exact projection_of_list_query directData.mixedMaps 3 BlockMap.representative 2
    (by decide +kernel)

theorem mixed_dimension_code003 :
    ((mixedCoordinates directData).gram 3).dimension = 28 :=
  mixed_dimension_of_queries directData 3 2 28
    mixed_representative_code003 mixed_gram_dimension002

theorem mixed_shape_code003 :
    directData.mixedMaps[3]!.representative < 5 ∧
      directData.mixedMaps[3]!.signs.size = directData.mixedMaps[3]!.pairNumbers.size ∧
      directData.mixedMaps[3]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 3).dimension := by
  apply mixed_shape_of_queries directData 3 2 28
    mixed_representative_code003 (by decide)
  · exact projection_of_list_query directData.mixedMaps 3
      (fun m : BlockMap => m.signs.size) 28 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 3
      (fun m : BlockMap => m.pairNumbers.size) 28 (by decide +kernel)
  · exact mixed_gram_dimension002


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
