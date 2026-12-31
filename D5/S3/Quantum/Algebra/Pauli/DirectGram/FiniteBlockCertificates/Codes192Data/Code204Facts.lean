/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code204Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code204 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code204Facts.holo_dimension_code204
   digest: Exact holo_dimension_code204 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers204 : Array Nat := #[10, 139, 1056, 1378, 1651, 1875, 2110, 2245, 77, 204, 272, 393, 335, 454]
def holoSigns204 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code204 :
    (directData.holoMaps[204]!.representative,
      directData.holoMaps[204]!.pairNumbers,
      directData.holoMaps[204]!.signs) =
        (2,holoNumbers204,holoSigns204) := by
  exact projection_of_list_query directData.holoMaps 204
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers204,holoSigns204) (by decide +kernel)

theorem holo_representative_code204 : directData.holoMaps[204]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers204 holoSigns204 holo_map_data_code204

theorem holo_numbers_code204 : directData.holoMaps[204]!.pairNumbers = holoNumbers204 :=
  map_numbers_of_tuple _ 2 holoNumbers204 holoSigns204 holo_map_data_code204

theorem holo_signs_code204 : directData.holoMaps[204]!.signs = holoSigns204 :=
  map_signs_of_tuple _ 2 holoNumbers204 holoSigns204 holo_map_data_code204

theorem holo_dimension_code204 :
    ((holoCoordinates directData).gram 204).dimension = 14 :=
  holo_dimension_of_queries directData 204 2 14
    holo_representative_code204 holo_gram_dimension002

theorem holo_shape_code204 :
    directData.holoMaps[204]!.representative < 5 ∧
      directData.holoMaps[204]!.signs.size = directData.holoMaps[204]!.pairNumbers.size ∧
      directData.holoMaps[204]!.pairNumbers.size =
        ((holoCoordinates directData).gram 204).dimension := by
  apply holo_shape_of_queries directData 204 2 14
    holo_representative_code204 (by decide)
  · rw [holo_signs_code204]
    decide
  · rw [holo_numbers_code204]
    decide
  · exact holo_gram_dimension002

def mixedNumbers204 : Array Nat := #[10, 142, 1227, 1703, 2179, 2655, 3335, 4015, 78, 210, 538, 1425, 1901, 2377, 2853, 3533, 4213, 670, 606, 738, 282, 414, 350, 482, 810, 942, 878, 1010]
def mixedSigns204 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code204 :
    (directData.mixedMaps[204]!.representative,
      directData.mixedMaps[204]!.pairNumbers,
      directData.mixedMaps[204]!.signs) =
        (2,mixedNumbers204,mixedSigns204) := by
  exact projection_of_list_query directData.mixedMaps 204
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers204,mixedSigns204) (by decide +kernel)

theorem mixed_representative_code204 : directData.mixedMaps[204]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers204 mixedSigns204 mixed_map_data_code204

theorem mixed_numbers_code204 : directData.mixedMaps[204]!.pairNumbers = mixedNumbers204 :=
  map_numbers_of_tuple _ 2 mixedNumbers204 mixedSigns204 mixed_map_data_code204

theorem mixed_signs_code204 : directData.mixedMaps[204]!.signs = mixedSigns204 :=
  map_signs_of_tuple _ 2 mixedNumbers204 mixedSigns204 mixed_map_data_code204

theorem mixed_dimension_code204 :
    ((mixedCoordinates directData).gram 204).dimension = 28 :=
  mixed_dimension_of_queries directData 204 2 28
    mixed_representative_code204 mixed_gram_dimension002

theorem mixed_shape_code204 :
    directData.mixedMaps[204]!.representative < 5 ∧
      directData.mixedMaps[204]!.signs.size = directData.mixedMaps[204]!.pairNumbers.size ∧
      directData.mixedMaps[204]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 204).dimension := by
  apply mixed_shape_of_queries directData 204 2 28
    mixed_representative_code204 (by decide)
  · rw [mixed_signs_code204]
    decide
  · rw [mixed_numbers_code204]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
