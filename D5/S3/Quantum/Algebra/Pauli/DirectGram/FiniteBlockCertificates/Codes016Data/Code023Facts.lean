/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code023Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code023 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code023Facts.holo_dimension_code023
   digest: Exact holo_dimension_code023 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers023 : Array Nat := #[312, 987, 1177, 1229, 1273, 1487, 1738, 1950, 2019]
def holoSigns023 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code023 :
    (directData.holoMaps[23]!.representative,
      directData.holoMaps[23]!.pairNumbers,
      directData.holoMaps[23]!.signs) =
        (3,holoNumbers023,holoSigns023) := by
  exact projection_of_list_query directData.holoMaps 23
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers023,holoSigns023) (by decide +kernel)

theorem holo_representative_code023 : directData.holoMaps[23]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers023 holoSigns023 holo_map_data_code023

theorem holo_numbers_code023 : directData.holoMaps[23]!.pairNumbers = holoNumbers023 :=
  map_numbers_of_tuple _ 3 holoNumbers023 holoSigns023 holo_map_data_code023

theorem holo_signs_code023 : directData.holoMaps[23]!.signs = holoSigns023 :=
  map_signs_of_tuple _ 3 holoNumbers023 holoSigns023 holo_map_data_code023

theorem holo_dimension_code023 :
    ((holoCoordinates directData).gram 23).dimension = 9 :=
  holo_dimension_of_queries directData 23 3 9
    holo_representative_code023 holo_gram_dimension003

theorem holo_shape_code023 :
    directData.holoMaps[23]!.representative < 5 ∧
      directData.holoMaps[23]!.signs.size = directData.holoMaps[23]!.pairNumbers.size ∧
      directData.holoMaps[23]!.pairNumbers.size =
        ((holoCoordinates directData).gram 23).dimension := by
  apply holo_shape_of_queries directData 23 3 9
    holo_representative_code023 (by decide)
  · rw [holo_signs_code023]
    decide
  · rw [holo_numbers_code023]
    decide
  · exact holo_gram_dimension003

def mixedNumbers023 : Array Nat := #[322, 1123, 1387, 1460, 1526, 1865, 2333, 3169, 3433, 3506, 3572, 3622, 3719, 3779, 2811, 3009, 4131, 4329]
def mixedSigns023 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code023 :
    (directData.mixedMaps[23]!.representative,
      directData.mixedMaps[23]!.pairNumbers,
      directData.mixedMaps[23]!.signs) =
        (3,mixedNumbers023,mixedSigns023) := by
  exact projection_of_list_query directData.mixedMaps 23
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers023,mixedSigns023) (by decide +kernel)

theorem mixed_representative_code023 : directData.mixedMaps[23]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers023 mixedSigns023 mixed_map_data_code023

theorem mixed_numbers_code023 : directData.mixedMaps[23]!.pairNumbers = mixedNumbers023 :=
  map_numbers_of_tuple _ 3 mixedNumbers023 mixedSigns023 mixed_map_data_code023

theorem mixed_signs_code023 : directData.mixedMaps[23]!.signs = mixedSigns023 :=
  map_signs_of_tuple _ 3 mixedNumbers023 mixedSigns023 mixed_map_data_code023

theorem mixed_dimension_code023 :
    ((mixedCoordinates directData).gram 23).dimension = 18 :=
  mixed_dimension_of_queries directData 23 3 18
    mixed_representative_code023 mixed_gram_dimension003

theorem mixed_shape_code023 :
    directData.mixedMaps[23]!.representative < 5 ∧
      directData.mixedMaps[23]!.signs.size = directData.mixedMaps[23]!.pairNumbers.size ∧
      directData.mixedMaps[23]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 23).dimension := by
  apply mixed_shape_of_queries directData 23 3 18
    mixed_representative_code023 (by decide)
  · rw [mixed_signs_code023]
    decide
  · rw [mixed_numbers_code023]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
