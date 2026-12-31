/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code019Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code019 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code019Facts.holo_dimension_code019
   digest: Exact holo_dimension_code019 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers019 : Array Nat := #[54, 983, 1034, 1084, 1133, 1181, 1228, 1274, 1321, 1600, 1840, 2015, 2046, 2066]
def holoSigns019 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code019 :
    (directData.holoMaps[19]!.representative,
      directData.holoMaps[19]!.pairNumbers,
      directData.holoMaps[19]!.signs) =
        (2,holoNumbers019,holoSigns019) := by
  exact projection_of_list_query directData.holoMaps 19
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers019,holoSigns019) (by decide +kernel)

theorem holo_representative_code019 : directData.holoMaps[19]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers019 holoSigns019 holo_map_data_code019

theorem holo_numbers_code019 : directData.holoMaps[19]!.pairNumbers = holoNumbers019 :=
  map_numbers_of_tuple _ 2 holoNumbers019 holoSigns019 holo_map_data_code019

theorem holo_signs_code019 : directData.holoMaps[19]!.signs = holoSigns019 :=
  map_signs_of_tuple _ 2 holoNumbers019 holoSigns019 holo_map_data_code019

theorem holo_dimension_code019 :
    ((holoCoordinates directData).gram 19).dimension = 14 :=
  holo_dimension_of_queries directData 19 2 14
    holo_representative_code019 holo_gram_dimension002

theorem holo_shape_code019 :
    directData.holoMaps[19]!.representative < 5 ∧
      directData.holoMaps[19]!.signs.size = directData.holoMaps[19]!.pairNumbers.size ∧
      directData.holoMaps[19]!.pairNumbers.size =
        ((holoCoordinates directData).gram 19).dimension := by
  apply holo_shape_of_queries directData 19 2 14
    holo_representative_code019 (by decide)
  · rw [holo_signs_code019]
    decide
  · rw [holo_numbers_code019]
    decide
  · exact holo_gram_dimension002

def mixedNumbers019 : Array Nat := #[54, 1119, 1187, 1255, 1323, 1391, 1459, 1527, 1597, 2065, 3165, 3233, 3301, 3369, 3437, 3505, 3573, 3618, 3715, 3775, 2543, 3005, 3081, 3147, 3863, 4325, 4401, 4467]
def mixedSigns019 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code019 :
    (directData.mixedMaps[19]!.representative,
      directData.mixedMaps[19]!.pairNumbers,
      directData.mixedMaps[19]!.signs) =
        (2,mixedNumbers019,mixedSigns019) := by
  exact projection_of_list_query directData.mixedMaps 19
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers019,mixedSigns019) (by decide +kernel)

theorem mixed_representative_code019 : directData.mixedMaps[19]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers019 mixedSigns019 mixed_map_data_code019

theorem mixed_numbers_code019 : directData.mixedMaps[19]!.pairNumbers = mixedNumbers019 :=
  map_numbers_of_tuple _ 2 mixedNumbers019 mixedSigns019 mixed_map_data_code019

theorem mixed_signs_code019 : directData.mixedMaps[19]!.signs = mixedSigns019 :=
  map_signs_of_tuple _ 2 mixedNumbers019 mixedSigns019 mixed_map_data_code019

theorem mixed_dimension_code019 :
    ((mixedCoordinates directData).gram 19).dimension = 28 :=
  mixed_dimension_of_queries directData 19 2 28
    mixed_representative_code019 mixed_gram_dimension002

theorem mixed_shape_code019 :
    directData.mixedMaps[19]!.representative < 5 ∧
      directData.mixedMaps[19]!.signs.size = directData.mixedMaps[19]!.pairNumbers.size ∧
      directData.mixedMaps[19]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 19).dimension := by
  apply mixed_shape_of_queries directData 19 2 28
    mixed_representative_code019 (by decide)
  · rw [mixed_signs_code019]
    decide
  · rw [mixed_numbers_code019]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
