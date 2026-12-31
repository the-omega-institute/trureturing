/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code001Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code001 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code001Facts.holo_dimension_code001
   digest: Exact holo_dimension_code001 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code001 :
    directData.holoMaps[1]!.representative = 1 := by
  exact projection_of_list_query directData.holoMaps 1 BlockMap.representative 1
    (by decide +kernel)

theorem holo_dimension_code001 :
    ((holoCoordinates directData).gram 1).dimension = 20 :=
  holo_dimension_of_queries directData 1 1 20
    holo_representative_code001 holo_gram_dimension001

theorem holo_shape_code001 :
    directData.holoMaps[1]!.representative < 5 ∧
      directData.holoMaps[1]!.signs.size = directData.holoMaps[1]!.pairNumbers.size ∧
      directData.holoMaps[1]!.pairNumbers.size =
        ((holoCoordinates directData).gram 1).dimension := by
  apply holo_shape_of_queries directData 1 1 20
    holo_representative_code001 (by decide)
  · exact projection_of_list_query directData.holoMaps 1
      (fun m : BlockMap => m.signs.size) 20 (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 1
      (fun m : BlockMap => m.pairNumbers.size) 20 (by decide +kernel)
  · exact holo_gram_dimension001

theorem mixed_representative_code001 :
    directData.mixedMaps[1]!.representative = 1 := by
  exact projection_of_list_query directData.mixedMaps 1 BlockMap.representative 1
    (by decide +kernel)

theorem mixed_dimension_code001 :
    ((mixedCoordinates directData).gram 1).dimension = 40 :=
  mixed_dimension_of_queries directData 1 1 40
    mixed_representative_code001 mixed_gram_dimension001

theorem mixed_shape_code001 :
    directData.mixedMaps[1]!.representative < 5 ∧
      directData.mixedMaps[1]!.signs.size = directData.mixedMaps[1]!.pairNumbers.size ∧
      directData.mixedMaps[1]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 1).dimension := by
  apply mixed_shape_of_queries directData 1 1 40
    mixed_representative_code001 (by decide)
  · exact projection_of_list_query directData.mixedMaps 1
      (fun m : BlockMap => m.signs.size) 40 (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 1
      (fun m : BlockMap => m.pairNumbers.size) 40 (by decide +kernel)
  · exact mixed_gram_dimension001


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
