/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code022Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code022 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code022Facts.holo_dimension_code022
   digest: Exact holo_dimension_code022 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers022 : Array Nat := #[322, 997, 1187, 1239, 1283, 1497, 1748, 2009, 1940]
def holoSigns022 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code022 :
    (directData.holoMaps[22]!.representative,
      directData.holoMaps[22]!.pairNumbers,
      directData.holoMaps[22]!.signs) =
        (3,holoNumbers022,holoSigns022) := by
  exact projection_of_list_query directData.holoMaps 22
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers022,holoSigns022) (by decide +kernel)

theorem holo_representative_code022 : directData.holoMaps[22]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers022 holoSigns022 holo_map_data_code022

theorem holo_numbers_code022 : directData.holoMaps[22]!.pairNumbers = holoNumbers022 :=
  map_numbers_of_tuple _ 3 holoNumbers022 holoSigns022 holo_map_data_code022

theorem holo_signs_code022 : directData.holoMaps[22]!.signs = holoSigns022 :=
  map_signs_of_tuple _ 3 holoNumbers022 holoSigns022 holo_map_data_code022

theorem holo_dimension_code022 :
    ((holoCoordinates directData).gram 22).dimension = 9 :=
  holo_dimension_of_queries directData 22 3 9
    holo_representative_code022 holo_gram_dimension003

theorem holo_shape_code022 :
    directData.holoMaps[22]!.representative < 5 ∧
      directData.holoMaps[22]!.signs.size = directData.holoMaps[22]!.pairNumbers.size ∧
      directData.holoMaps[22]!.pairNumbers.size =
        ((holoCoordinates directData).gram 22).dimension := by
  apply holo_shape_of_queries directData 22 3 9
    holo_representative_code022 (by decide)
  · rw [holo_signs_code022]
    decide
  · rw [holo_numbers_code022]
    decide
  · exact holo_gram_dimension003

def mixedNumbers022 : Array Nat := #[332, 1133, 1397, 1470, 1536, 1875, 2343, 3839, 4103, 4176, 4242, 4292, 4389, 4449, 3461, 3659, 2801, 2999]
def mixedSigns022 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code022 :
    (directData.mixedMaps[22]!.representative,
      directData.mixedMaps[22]!.pairNumbers,
      directData.mixedMaps[22]!.signs) =
        (3,mixedNumbers022,mixedSigns022) := by
  exact projection_of_list_query directData.mixedMaps 22
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers022,mixedSigns022) (by decide +kernel)

theorem mixed_representative_code022 : directData.mixedMaps[22]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers022 mixedSigns022 mixed_map_data_code022

theorem mixed_numbers_code022 : directData.mixedMaps[22]!.pairNumbers = mixedNumbers022 :=
  map_numbers_of_tuple _ 3 mixedNumbers022 mixedSigns022 mixed_map_data_code022

theorem mixed_signs_code022 : directData.mixedMaps[22]!.signs = mixedSigns022 :=
  map_signs_of_tuple _ 3 mixedNumbers022 mixedSigns022 mixed_map_data_code022

theorem mixed_dimension_code022 :
    ((mixedCoordinates directData).gram 22).dimension = 18 :=
  mixed_dimension_of_queries directData 22 3 18
    mixed_representative_code022 mixed_gram_dimension003

theorem mixed_shape_code022 :
    directData.mixedMaps[22]!.representative < 5 ∧
      directData.mixedMaps[22]!.signs.size = directData.mixedMaps[22]!.pairNumbers.size ∧
      directData.mixedMaps[22]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 22).dimension := by
  apply mixed_shape_of_queries directData 22 3 18
    mixed_representative_code022 (by decide)
  · rw [mixed_signs_code022]
    decide
  · rw [mixed_numbers_code022]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
