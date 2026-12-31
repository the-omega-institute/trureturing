/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code174Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code174 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code174Facts.holo_dimension_code174
   digest: Exact holo_dimension_code174 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers174 : Array Nat := #[158, 283, 404, 346, 465, 644, 861, 1069, 1162]
def holoSigns174 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code174 :
    (directData.holoMaps[174]!.representative,
      directData.holoMaps[174]!.pairNumbers,
      directData.holoMaps[174]!.signs) =
        (3,holoNumbers174,holoSigns174) := by
  exact projection_of_list_query directData.holoMaps 174
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers174,holoSigns174) (by decide +kernel)

theorem holo_representative_code174 : directData.holoMaps[174]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers174 holoSigns174 holo_map_data_code174

theorem holo_numbers_code174 : directData.holoMaps[174]!.pairNumbers = holoNumbers174 :=
  map_numbers_of_tuple _ 3 holoNumbers174 holoSigns174 holo_map_data_code174

theorem holo_signs_code174 : directData.holoMaps[174]!.signs = holoSigns174 :=
  map_signs_of_tuple _ 3 holoNumbers174 holoSigns174 holo_map_data_code174

theorem holo_dimension_code174 :
    ((holoCoordinates directData).gram 174).dimension = 9 :=
  holo_dimension_of_queries directData 174 3 9
    holo_representative_code174 holo_gram_dimension003

theorem holo_shape_code174 :
    directData.holoMaps[174]!.representative < 5 ∧
      directData.holoMaps[174]!.signs.size = directData.holoMaps[174]!.pairNumbers.size ∧
      directData.holoMaps[174]!.pairNumbers.size =
        ((holoCoordinates directData).gram 174).dimension := by
  apply holo_shape_of_queries directData 174 3 9
    holo_representative_code174 (by decide)
  · rw [holo_signs_code174]
    decide
  · rw [holo_numbers_code174]
    decide
  · exact holo_gram_dimension003

def mixedNumbers174 : Array Nat := #[161, 293, 425, 361, 493, 699, 966, 1547, 1679, 1615, 1747, 1811, 1890, 1953, 1240, 1372, 2164, 2296]
def mixedSigns174 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code174 :
    (directData.mixedMaps[174]!.representative,
      directData.mixedMaps[174]!.pairNumbers,
      directData.mixedMaps[174]!.signs) =
        (3,mixedNumbers174,mixedSigns174) := by
  exact projection_of_list_query directData.mixedMaps 174
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers174,mixedSigns174) (by decide +kernel)

theorem mixed_representative_code174 : directData.mixedMaps[174]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers174 mixedSigns174 mixed_map_data_code174

theorem mixed_numbers_code174 : directData.mixedMaps[174]!.pairNumbers = mixedNumbers174 :=
  map_numbers_of_tuple _ 3 mixedNumbers174 mixedSigns174 mixed_map_data_code174

theorem mixed_signs_code174 : directData.mixedMaps[174]!.signs = mixedSigns174 :=
  map_signs_of_tuple _ 3 mixedNumbers174 mixedSigns174 mixed_map_data_code174

theorem mixed_dimension_code174 :
    ((mixedCoordinates directData).gram 174).dimension = 18 :=
  mixed_dimension_of_queries directData 174 3 18
    mixed_representative_code174 mixed_gram_dimension003

theorem mixed_shape_code174 :
    directData.mixedMaps[174]!.representative < 5 ∧
      directData.mixedMaps[174]!.signs.size = directData.mixedMaps[174]!.pairNumbers.size ∧
      directData.mixedMaps[174]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 174).dimension := by
  apply mixed_shape_of_queries directData 174 3 18
    mixed_representative_code174 (by decide)
  · rw [mixed_signs_code174]
    decide
  · rw [mixed_numbers_code174]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
