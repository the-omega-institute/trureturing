/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code186Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code186 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code186Facts.holo_dimension_code186
   digest: Exact holo_dimension_code186 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers186 : Array Nat := #[196, 1324, 1407, 1368, 1449, 1101, 1680, 2029, 1888]
def holoSigns186 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code186 :
    (directData.holoMaps[186]!.representative,
      directData.holoMaps[186]!.pairNumbers,
      directData.holoMaps[186]!.signs) =
        (3,holoNumbers186,holoSigns186) := by
  exact projection_of_list_query directData.holoMaps 186
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers186,holoSigns186) (by decide +kernel)

theorem holo_representative_code186 : directData.holoMaps[186]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers186 holoSigns186 holo_map_data_code186

theorem holo_numbers_code186 : directData.holoMaps[186]!.pairNumbers = holoNumbers186 :=
  map_numbers_of_tuple _ 3 holoNumbers186 holoSigns186 holo_map_data_code186

theorem holo_signs_code186 : directData.holoMaps[186]!.signs = holoSigns186 :=
  map_signs_of_tuple _ 3 holoNumbers186 holoSigns186 holo_map_data_code186

theorem holo_dimension_code186 :
    ((holoCoordinates directData).gram 186).dimension = 9 :=
  holo_dimension_of_queries directData 186 3 9
    holo_representative_code186 holo_gram_dimension003

theorem holo_shape_code186 :
    directData.holoMaps[186]!.representative < 5 ∧
      directData.holoMaps[186]!.signs.size = directData.holoMaps[186]!.pairNumbers.size ∧
      directData.holoMaps[186]!.pairNumbers.size =
        ((holoCoordinates directData).gram 186).dimension := by
  apply holo_shape_of_queries directData 186 3 9
    holo_representative_code186 (by decide)
  · rw [holo_signs_code186]
    decide
  · rw [holo_numbers_code186]
    decide
  · exact holo_gram_dimension003

def mixedNumbers186 : Array Nat := #[199, 1600, 1732, 1668, 1800, 1272, 2208, 3844, 3976, 3912, 4044, 4357, 4320, 4440, 3328, 3724, 2668, 3064]
def mixedSigns186 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code186 :
    (directData.mixedMaps[186]!.representative,
      directData.mixedMaps[186]!.pairNumbers,
      directData.mixedMaps[186]!.signs) =
        (3,mixedNumbers186,mixedSigns186) := by
  exact projection_of_list_query directData.mixedMaps 186
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers186,mixedSigns186) (by decide +kernel)

theorem mixed_representative_code186 : directData.mixedMaps[186]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers186 mixedSigns186 mixed_map_data_code186

theorem mixed_numbers_code186 : directData.mixedMaps[186]!.pairNumbers = mixedNumbers186 :=
  map_numbers_of_tuple _ 3 mixedNumbers186 mixedSigns186 mixed_map_data_code186

theorem mixed_signs_code186 : directData.mixedMaps[186]!.signs = mixedSigns186 :=
  map_signs_of_tuple _ 3 mixedNumbers186 mixedSigns186 mixed_map_data_code186

theorem mixed_dimension_code186 :
    ((mixedCoordinates directData).gram 186).dimension = 18 :=
  mixed_dimension_of_queries directData 186 3 18
    mixed_representative_code186 mixed_gram_dimension003

theorem mixed_shape_code186 :
    directData.mixedMaps[186]!.representative < 5 ∧
      directData.mixedMaps[186]!.signs.size = directData.mixedMaps[186]!.pairNumbers.size ∧
      directData.mixedMaps[186]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 186).dimension := by
  apply mixed_shape_of_queries directData 186 3 18
    mixed_representative_code186 (by decide)
  · rw [mixed_signs_code186]
    decide
  · rw [mixed_numbers_code186]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
