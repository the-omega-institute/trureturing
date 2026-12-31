/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code015Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code015 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code015Facts.holo_dimension_code015
   digest: Exact holo_dimension_code015 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code015 :
    directData.holoMaps[15]!.representative = 4 := by
  exact projection_of_list_query directData.holoMaps 15 BlockMap.representative 4
    (by decide +kernel)

theorem holo_dimension_code015 :
    ((holoCoordinates directData).gram 15).dimension = 3 :=
  holo_dimension_of_queries directData 15 4 3
    holo_representative_code015 holo_gram_dimension004

theorem holo_shape_code015 :
    directData.holoMaps[15]!.representative < 5 ∧
      directData.holoMaps[15]!.signs.size = directData.holoMaps[15]!.pairNumbers.size ∧
      directData.holoMaps[15]!.pairNumbers.size =
        ((holoCoordinates directData).gram 15).dimension := by
  apply holo_shape_of_queries directData 15 4 3
    holo_representative_code015 (by decide)
  · exact projection_of_list_query directData.holoMaps 15
      (fun m : BlockMap => m.signs.size) 3 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 15
      (fun m : BlockMap => m.pairNumbers.size) 3 (by decide +kernel)
  · exact holo_gram_dimension004

theorem mixed_representative_code015 :
    directData.mixedMaps[15]!.representative = 4 := by
  exact projection_of_list_query directData.mixedMaps 15 BlockMap.representative 4
    (by decide +kernel)

theorem mixed_dimension_code015 :
    ((mixedCoordinates directData).gram 15).dimension = 6 :=
  mixed_dimension_of_queries directData 15 4 6
    mixed_representative_code015 mixed_gram_dimension004

theorem mixed_shape_code015 :
    directData.mixedMaps[15]!.representative < 5 ∧
      directData.mixedMaps[15]!.signs.size = directData.mixedMaps[15]!.pairNumbers.size ∧
      directData.mixedMaps[15]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 15).dimension := by
  apply mixed_shape_of_queries directData 15 4 6
    mixed_representative_code015 (by decide)
  · exact projection_of_list_query directData.mixedMaps 15
      (fun m : BlockMap => m.signs.size) 6 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 15
      (fun m : BlockMap => m.pairNumbers.size) 6 (by decide +kernel)
  · exact mixed_gram_dimension004


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
