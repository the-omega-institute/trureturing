/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code014Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code014 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code014Facts.holo_dimension_code014
   digest: Exact holo_dimension_code014 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code014 :
    directData.holoMaps[14]!.representative = 3 := by
  exact projection_of_list_query directData.holoMaps 14 BlockMap.representative 3
    (by decide +kernel)

theorem holo_dimension_code014 :
    ((holoCoordinates directData).gram 14).dimension = 9 :=
  holo_dimension_of_queries directData 14 3 9
    holo_representative_code014 holo_gram_dimension003

theorem holo_shape_code014 :
    directData.holoMaps[14]!.representative < 5 ∧
      directData.holoMaps[14]!.signs.size = directData.holoMaps[14]!.pairNumbers.size ∧
      directData.holoMaps[14]!.pairNumbers.size =
        ((holoCoordinates directData).gram 14).dimension := by
  apply holo_shape_of_queries directData 14 3 9
    holo_representative_code014 (by decide)
  · exact projection_of_list_query directData.holoMaps 14
      (fun m : BlockMap => m.signs.size) 9 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 14
      (fun m : BlockMap => m.pairNumbers.size) 9 (by decide +kernel)
  · exact holo_gram_dimension003

theorem mixed_representative_code014 :
    directData.mixedMaps[14]!.representative = 3 := by
  exact projection_of_list_query directData.mixedMaps 14 BlockMap.representative 3
    (by decide +kernel)

theorem mixed_dimension_code014 :
    ((mixedCoordinates directData).gram 14).dimension = 18 :=
  mixed_dimension_of_queries directData 14 3 18
    mixed_representative_code014 mixed_gram_dimension003

theorem mixed_shape_code014 :
    directData.mixedMaps[14]!.representative < 5 ∧
      directData.mixedMaps[14]!.signs.size = directData.mixedMaps[14]!.pairNumbers.size ∧
      directData.mixedMaps[14]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 14).dimension := by
  apply mixed_shape_of_queries directData 14 3 18
    mixed_representative_code014 (by decide)
  · exact projection_of_list_query directData.mixedMaps 14
      (fun m : BlockMap => m.signs.size) 18 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 14
      (fun m : BlockMap => m.pairNumbers.size) 18 (by decide +kernel)
  · exact mixed_gram_dimension003


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
