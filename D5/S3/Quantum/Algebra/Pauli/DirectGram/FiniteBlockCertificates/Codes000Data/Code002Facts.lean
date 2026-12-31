/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code002Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code002 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code002Facts.holo_dimension_code002
   digest: Exact holo_dimension_code002 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code002 :
    directData.holoMaps[2]!.representative = 1 := by
  exact projection_of_list_query directData.holoMaps 2 BlockMap.representative 1
    (by decide +kernel)

theorem holo_dimension_code002 :
    ((holoCoordinates directData).gram 2).dimension = 20 :=
  holo_dimension_of_queries directData 2 1 20
    holo_representative_code002 holo_gram_dimension001

theorem holo_shape_code002 :
    directData.holoMaps[2]!.representative < 5 ∧
      directData.holoMaps[2]!.signs.size = directData.holoMaps[2]!.pairNumbers.size ∧
      directData.holoMaps[2]!.pairNumbers.size =
        ((holoCoordinates directData).gram 2).dimension := by
  apply holo_shape_of_queries directData 2 1 20
    holo_representative_code002 (by decide)
  · exact projection_of_list_query directData.holoMaps 2
      (fun m : BlockMap => m.signs.size) 20 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 2
      (fun m : BlockMap => m.pairNumbers.size) 20 (by decide +kernel)
  · exact holo_gram_dimension001

theorem mixed_representative_code002 :
    directData.mixedMaps[2]!.representative = 1 := by
  exact projection_of_list_query directData.mixedMaps 2 BlockMap.representative 1
    (by decide +kernel)

theorem mixed_dimension_code002 :
    ((mixedCoordinates directData).gram 2).dimension = 40 :=
  mixed_dimension_of_queries directData 2 1 40
    mixed_representative_code002 mixed_gram_dimension001

theorem mixed_shape_code002 :
    directData.mixedMaps[2]!.representative < 5 ∧
      directData.mixedMaps[2]!.signs.size = directData.mixedMaps[2]!.pairNumbers.size ∧
      directData.mixedMaps[2]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 2).dimension := by
  apply mixed_shape_of_queries directData 2 1 40
    mixed_representative_code002 (by decide)
  · exact projection_of_list_query directData.mixedMaps 2
      (fun m : BlockMap => m.signs.size) 40 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 2
      (fun m : BlockMap => m.pairNumbers.size) 40 (by decide +kernel)
  · exact mixed_gram_dimension001


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
