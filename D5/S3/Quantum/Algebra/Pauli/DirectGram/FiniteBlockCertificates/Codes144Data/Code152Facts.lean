/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code152Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code152 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code152Facts.holo_dimension_code152
   digest: Exact holo_dimension_code152 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers152 : Array Nat := #[59, 188, 442, 677, 896, 1099, 1415, 1682, 126, 253, 1880, 1825, 1908, 1855]
def holoSigns152 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code152 :
    (directData.holoMaps[152]!.representative,
      directData.holoMaps[152]!.pairNumbers,
      directData.holoMaps[152]!.signs) =
        (2,holoNumbers152,holoSigns152) := by
  exact projection_of_list_query directData.holoMaps 152
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers152,holoSigns152) (by decide +kernel)

theorem holo_representative_code152 : directData.holoMaps[152]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers152 holoSigns152 holo_map_data_code152

theorem holo_numbers_code152 : directData.holoMaps[152]!.pairNumbers = holoNumbers152 :=
  map_numbers_of_tuple _ 2 holoNumbers152 holoSigns152 holo_map_data_code152

theorem holo_signs_code152 : directData.holoMaps[152]!.signs = holoSigns152 :=
  map_signs_of_tuple _ 2 holoNumbers152 holoSigns152 holo_map_data_code152

theorem holo_dimension_code152 :
    ((holoCoordinates directData).gram 152).dimension = 14 :=
  holo_dimension_of_queries directData 152 2 14
    holo_representative_code152 holo_gram_dimension002

theorem holo_shape_code152 :
    directData.holoMaps[152]!.representative < 5 ∧
      directData.holoMaps[152]!.signs.size = directData.holoMaps[152]!.pairNumbers.size ∧
      directData.holoMaps[152]!.pairNumbers.size =
        ((holoCoordinates directData).gram 152).dimension := by
  apply holo_shape_of_queries directData 152 2 14
    holo_representative_code152 (by decide)
  · rw [holo_signs_code152]
    decide
  · rw [holo_numbers_code152]
    decide
  · exact holo_gram_dimension002

def mixedNumbers152 : Array Nat := #[59, 191, 463, 732, 1001, 1270, 1740, 2210, 127, 259, 3821, 4093, 4164, 4235, 4306, 4380, 4454, 3953, 3889, 4021, 3188, 3320, 3256, 3388, 2528, 2660, 2596, 2728]
def mixedSigns152 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code152 :
    (directData.mixedMaps[152]!.representative,
      directData.mixedMaps[152]!.pairNumbers,
      directData.mixedMaps[152]!.signs) =
        (2,mixedNumbers152,mixedSigns152) := by
  exact projection_of_list_query directData.mixedMaps 152
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers152,mixedSigns152) (by decide +kernel)

theorem mixed_representative_code152 : directData.mixedMaps[152]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers152 mixedSigns152 mixed_map_data_code152

theorem mixed_numbers_code152 : directData.mixedMaps[152]!.pairNumbers = mixedNumbers152 :=
  map_numbers_of_tuple _ 2 mixedNumbers152 mixedSigns152 mixed_map_data_code152

theorem mixed_signs_code152 : directData.mixedMaps[152]!.signs = mixedSigns152 :=
  map_signs_of_tuple _ 2 mixedNumbers152 mixedSigns152 mixed_map_data_code152

theorem mixed_dimension_code152 :
    ((mixedCoordinates directData).gram 152).dimension = 28 :=
  mixed_dimension_of_queries directData 152 2 28
    mixed_representative_code152 mixed_gram_dimension002

theorem mixed_shape_code152 :
    directData.mixedMaps[152]!.representative < 5 ∧
      directData.mixedMaps[152]!.signs.size = directData.mixedMaps[152]!.pairNumbers.size ∧
      directData.mixedMaps[152]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 152).dimension := by
  apply mixed_shape_of_queries directData 152 2 28
    mixed_representative_code152 (by decide)
  · rw [mixed_signs_code152]
    decide
  · rw [mixed_numbers_code152]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
