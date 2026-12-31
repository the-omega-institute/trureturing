/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code169Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code169 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code169Facts.holo_dimension_code169
   digest: Exact holo_dimension_code169 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers169 : Array Nat := #[177, 1584, 1653, 1621, 1688, 1394, 1080, 2124, 2215]
def holoSigns169 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code169 :
    (directData.holoMaps[169]!.representative,
      directData.holoMaps[169]!.pairNumbers,
      directData.holoMaps[169]!.signs) =
        (3,holoNumbers169,holoSigns169) := by
  exact projection_of_list_query directData.holoMaps 169
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers169,holoSigns169) (by decide +kernel)

theorem holo_representative_code169 : directData.holoMaps[169]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers169 holoSigns169 holo_map_data_code169

theorem holo_numbers_code169 : directData.holoMaps[169]!.pairNumbers = holoNumbers169 :=
  map_numbers_of_tuple _ 3 holoNumbers169 holoSigns169 holo_map_data_code169

theorem holo_signs_code169 : directData.holoMaps[169]!.signs = holoSigns169 :=
  map_signs_of_tuple _ 3 holoNumbers169 holoSigns169 holo_map_data_code169

theorem holo_dimension_code169 :
    ((holoCoordinates directData).gram 169).dimension = 9 :=
  holo_dimension_of_queries directData 169 3 9
    holo_representative_code169 holo_gram_dimension003

theorem holo_shape_code169 :
    directData.holoMaps[169]!.representative < 5 ∧
      directData.holoMaps[169]!.signs.size = directData.holoMaps[169]!.pairNumbers.size ∧
      directData.holoMaps[169]!.pairNumbers.size =
        ((holoCoordinates directData).gram 169).dimension := by
  apply holo_shape_of_queries directData 169 3 9
    holo_representative_code169 (by decide)
  · rw [holo_signs_code169]
    decide
  · rw [holo_numbers_code169]
    decide
  · exact holo_gram_dimension003

def mixedNumbers169 : Array Nat := #[180, 2049, 2181, 2117, 2249, 1719, 1251, 2511, 2643, 2579, 2711, 3084, 3033, 2973, 3349, 3811, 4009, 4471]
def mixedSigns169 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code169 :
    (directData.mixedMaps[169]!.representative,
      directData.mixedMaps[169]!.pairNumbers,
      directData.mixedMaps[169]!.signs) =
        (3,mixedNumbers169,mixedSigns169) := by
  exact projection_of_list_query directData.mixedMaps 169
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers169,mixedSigns169) (by decide +kernel)

theorem mixed_representative_code169 : directData.mixedMaps[169]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers169 mixedSigns169 mixed_map_data_code169

theorem mixed_numbers_code169 : directData.mixedMaps[169]!.pairNumbers = mixedNumbers169 :=
  map_numbers_of_tuple _ 3 mixedNumbers169 mixedSigns169 mixed_map_data_code169

theorem mixed_signs_code169 : directData.mixedMaps[169]!.signs = mixedSigns169 :=
  map_signs_of_tuple _ 3 mixedNumbers169 mixedSigns169 mixed_map_data_code169

theorem mixed_dimension_code169 :
    ((mixedCoordinates directData).gram 169).dimension = 18 :=
  mixed_dimension_of_queries directData 169 3 18
    mixed_representative_code169 mixed_gram_dimension003

theorem mixed_shape_code169 :
    directData.mixedMaps[169]!.representative < 5 ∧
      directData.mixedMaps[169]!.signs.size = directData.mixedMaps[169]!.pairNumbers.size ∧
      directData.mixedMaps[169]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 169).dimension := by
  apply mixed_shape_of_queries directData 169 3 18
    mixed_representative_code169 (by decide)
  · rw [mixed_signs_code169]
    decide
  · rw [mixed_numbers_code169]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
