/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code059Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code059 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code059Facts.holo_dimension_code059
   digest: Exact holo_dimension_code059 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers059 : Array Nat := #[121, 1313, 1355, 1400, 1440, 1042, 1635, 1870, 2038]
def holoSigns059 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code059 :
    (directData.holoMaps[59]!.representative,
      directData.holoMaps[59]!.pairNumbers,
      directData.holoMaps[59]!.signs) =
        (3,holoNumbers059,holoSigns059) := by
  exact projection_of_list_query directData.holoMaps 59
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers059,holoSigns059) (by decide +kernel)

theorem holo_representative_code059 : directData.holoMaps[59]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers059 holoSigns059 holo_map_data_code059

theorem holo_numbers_code059 : directData.holoMaps[59]!.pairNumbers = holoNumbers059 :=
  map_numbers_of_tuple _ 3 holoNumbers059 holoSigns059 holo_map_data_code059

theorem holo_signs_code059 : directData.holoMaps[59]!.signs = holoSigns059 :=
  map_signs_of_tuple _ 3 holoNumbers059 holoSigns059 holo_map_data_code059

theorem holo_dimension_code059 :
    ((holoCoordinates directData).gram 59).dimension = 9 :=
  holo_dimension_of_queries directData 59 3 9
    holo_representative_code059 holo_gram_dimension003

theorem holo_shape_code059 :
    directData.holoMaps[59]!.representative < 5 ∧
      directData.holoMaps[59]!.signs.size = directData.holoMaps[59]!.pairNumbers.size ∧
      directData.holoMaps[59]!.pairNumbers.size =
        ((holoCoordinates directData).gram 59).dimension := by
  apply holo_shape_of_queries directData 59 3 9
    holo_representative_code059 (by decide)
  · rw [holo_signs_code059]
    decide
  · rw [holo_numbers_code059]
    decide
  · exact holo_gram_dimension003

def mixedNumbers059 : Array Nat := #[122, 1589, 1655, 1725, 1791, 1195, 2131, 3173, 3239, 3309, 3375, 3686, 3649, 3769, 2611, 3073, 3931, 4393]
def mixedSigns059 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code059 :
    (directData.mixedMaps[59]!.representative,
      directData.mixedMaps[59]!.pairNumbers,
      directData.mixedMaps[59]!.signs) =
        (3,mixedNumbers059,mixedSigns059) := by
  exact projection_of_list_query directData.mixedMaps 59
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers059,mixedSigns059) (by decide +kernel)

theorem mixed_representative_code059 : directData.mixedMaps[59]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers059 mixedSigns059 mixed_map_data_code059

theorem mixed_numbers_code059 : directData.mixedMaps[59]!.pairNumbers = mixedNumbers059 :=
  map_numbers_of_tuple _ 3 mixedNumbers059 mixedSigns059 mixed_map_data_code059

theorem mixed_signs_code059 : directData.mixedMaps[59]!.signs = mixedSigns059 :=
  map_signs_of_tuple _ 3 mixedNumbers059 mixedSigns059 mixed_map_data_code059

theorem mixed_dimension_code059 :
    ((mixedCoordinates directData).gram 59).dimension = 18 :=
  mixed_dimension_of_queries directData 59 3 18
    mixed_representative_code059 mixed_gram_dimension003

theorem mixed_shape_code059 :
    directData.mixedMaps[59]!.representative < 5 ∧
      directData.mixedMaps[59]!.signs.size = directData.mixedMaps[59]!.pairNumbers.size ∧
      directData.mixedMaps[59]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 59).dimension := by
  apply mixed_shape_of_queries directData 59 3 18
    mixed_representative_code059 (by decide)
  · rw [mixed_signs_code059]
    decide
  · rw [mixed_numbers_code059]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
