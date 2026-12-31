/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code051Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code051 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code051Facts.holo_dimension_code051
   digest: Exact holo_dimension_code051 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers051 : Array Nat := #[55, 1312, 1356, 1399, 1441, 1482, 1522, 1561, 992, 1599, 1841, 2037, 2024, 2065]
def holoSigns051 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code051 :
    (directData.holoMaps[51]!.representative,
      directData.holoMaps[51]!.pairNumbers,
      directData.holoMaps[51]!.signs) =
        (2,holoNumbers051,holoSigns051) := by
  exact projection_of_list_query directData.holoMaps 51
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers051,holoSigns051) (by decide +kernel)

theorem holo_representative_code051 : directData.holoMaps[51]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers051 holoSigns051 holo_map_data_code051

theorem holo_numbers_code051 : directData.holoMaps[51]!.pairNumbers = holoNumbers051 :=
  map_numbers_of_tuple _ 2 holoNumbers051 holoSigns051 holo_map_data_code051

theorem holo_signs_code051 : directData.holoMaps[51]!.signs = holoSigns051 :=
  map_signs_of_tuple _ 2 holoNumbers051 holoSigns051 holo_map_data_code051

theorem holo_dimension_code051 :
    ((holoCoordinates directData).gram 51).dimension = 14 :=
  holo_dimension_of_queries directData 51 2 14
    holo_representative_code051 holo_gram_dimension002

theorem holo_shape_code051 :
    directData.holoMaps[51]!.representative < 5 ∧
      directData.holoMaps[51]!.signs.size = directData.holoMaps[51]!.pairNumbers.size ∧
      directData.holoMaps[51]!.pairNumbers.size =
        ((holoCoordinates directData).gram 51).dimension := by
  apply holo_shape_of_queries directData 51 2 14
    holo_representative_code051 (by decide)
  · rw [holo_signs_code051]
    decide
  · rw [holo_numbers_code051]
    decide
  · exact holo_gram_dimension002

def mixedNumbers051 : Array Nat := #[55, 1588, 1656, 1724, 1792, 1860, 1928, 1996, 1128, 2064, 3172, 3240, 3308, 3376, 3444, 3512, 3580, 3685, 3648, 3768, 2544, 3072, 3014, 3146, 3864, 4392, 4334, 4466]
def mixedSigns051 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code051 :
    (directData.mixedMaps[51]!.representative,
      directData.mixedMaps[51]!.pairNumbers,
      directData.mixedMaps[51]!.signs) =
        (2,mixedNumbers051,mixedSigns051) := by
  exact projection_of_list_query directData.mixedMaps 51
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers051,mixedSigns051) (by decide +kernel)

theorem mixed_representative_code051 : directData.mixedMaps[51]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers051 mixedSigns051 mixed_map_data_code051

theorem mixed_numbers_code051 : directData.mixedMaps[51]!.pairNumbers = mixedNumbers051 :=
  map_numbers_of_tuple _ 2 mixedNumbers051 mixedSigns051 mixed_map_data_code051

theorem mixed_signs_code051 : directData.mixedMaps[51]!.signs = mixedSigns051 :=
  map_signs_of_tuple _ 2 mixedNumbers051 mixedSigns051 mixed_map_data_code051

theorem mixed_dimension_code051 :
    ((mixedCoordinates directData).gram 51).dimension = 28 :=
  mixed_dimension_of_queries directData 51 2 28
    mixed_representative_code051 mixed_gram_dimension002

theorem mixed_shape_code051 :
    directData.mixedMaps[51]!.representative < 5 ∧
      directData.mixedMaps[51]!.signs.size = directData.mixedMaps[51]!.pairNumbers.size ∧
      directData.mixedMaps[51]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 51).dimension := by
  apply mixed_shape_of_queries directData 51 2 28
    mixed_representative_code051 (by decide)
  · rw [mixed_signs_code051]
    decide
  · rw [mixed_numbers_code051]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
