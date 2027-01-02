/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code000Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes000Data/Code000Facts.holo_dimension_code000
   digest: Exact holo_dimension_code000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Code000Pilot

/-! Source-only exact finite query composition; successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_representative_code000 :
    directData.holoMaps[0]!.representative = 0 := by
  exact projection_of_list_query directData.holoMaps 0 BlockMap.representative 0
    (by decide +kernel)

theorem holo_dimension_code000 :
    ((holoCoordinates directData).gram 0).dimension = 67 :=
  holo_dimension_of_queries directData 0 0 67
    holo_representative_code000 holo_gram_dimension000

theorem holo_shape_code000 :
    directData.holoMaps[0]!.representative < 5 ∧
      directData.holoMaps[0]!.signs.size = directData.holoMaps[0]!.pairNumbers.size ∧
      directData.holoMaps[0]!.pairNumbers.size =
        ((holoCoordinates directData).gram 0).dimension := by
  exact Code000Pilot.holo_shape

theorem mixed_representative_code000 :
    directData.mixedMaps[0]!.representative = 0 := by
  exact projection_of_list_query directData.mixedMaps 0 BlockMap.representative 0
    (by decide +kernel)

theorem mixed_dimension_code000 :
    ((mixedCoordinates directData).gram 0).dimension = 67 :=
  mixed_dimension_of_queries directData 0 0 67
    mixed_representative_code000 mixed_gram_dimension000

theorem mixed_shape_code000 :
    directData.mixedMaps[0]!.representative < 5 ∧
      directData.mixedMaps[0]!.signs.size = directData.mixedMaps[0]!.pairNumbers.size ∧
      directData.mixedMaps[0]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 0).dimension := by
  exact Code000Pilot.mixed_shape


end PauliDirectGramDraft.FiniteBlockCertificates.Codes000Data
