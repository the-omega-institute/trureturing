/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code011Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code011 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code011Facts.holo_dimension_code011
   digest: Exact holo_dimension_code011 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code011 :
    directData.holoMaps[11]!.representative = 3 := by
  exact projection_of_list_query directData.holoMaps 11 BlockMap.representative 3
    (by decide +kernel)

theorem holo_dimension_code011 :
    ((holoCoordinates directData).gram 11).dimension = 9 :=
  holo_dimension_of_queries directData 11 3 9
    holo_representative_code011 holo_gram_dimension003

theorem holo_shape_code011 :
    directData.holoMaps[11]!.representative < 5 ∧
      directData.holoMaps[11]!.signs.size = directData.holoMaps[11]!.pairNumbers.size ∧
      directData.holoMaps[11]!.pairNumbers.size =
        ((holoCoordinates directData).gram 11).dimension := by
  apply holo_shape_of_queries directData 11 3 9
    holo_representative_code011 (by decide)
  · exact projection_of_list_query directData.holoMaps 11
      (fun m : BlockMap => m.signs.size) 9 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 11
      (fun m : BlockMap => m.pairNumbers.size) 9 (by decide +kernel)
  · exact holo_gram_dimension003

theorem mixed_representative_code011 :
    directData.mixedMaps[11]!.representative = 3 := by
  exact projection_of_list_query directData.mixedMaps 11 BlockMap.representative 3
    (by decide +kernel)

theorem mixed_dimension_code011 :
    ((mixedCoordinates directData).gram 11).dimension = 18 :=
  mixed_dimension_of_queries directData 11 3 18
    mixed_representative_code011 mixed_gram_dimension003

theorem mixed_shape_code011 :
    directData.mixedMaps[11]!.representative < 5 ∧
      directData.mixedMaps[11]!.signs.size = directData.mixedMaps[11]!.pairNumbers.size ∧
      directData.mixedMaps[11]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 11).dimension := by
  apply mixed_shape_of_queries directData 11 3 18
    mixed_representative_code011 (by decide)
  · exact projection_of_list_query directData.mixedMaps 11
      (fun m : BlockMap => m.signs.size) 18 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 11
      (fun m : BlockMap => m.pairNumbers.size) 18 (by decide +kernel)
  · exact mixed_gram_dimension003


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
