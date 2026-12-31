/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code119Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code119 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code119Facts.holo_dimension_code119
   digest: Exact holo_dimension_code119 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers119 : Array Nat := #[555, 1317, 1517, 1484, 1559, 1232, 1769, 1976, 2042]
def holoSigns119 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code119 :
    (directData.holoMaps[119]!.representative,
      directData.holoMaps[119]!.pairNumbers,
      directData.holoMaps[119]!.signs) =
        (3,holoNumbers119,holoSigns119) := by
  exact projection_of_list_query directData.holoMaps 119
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers119,holoSigns119) (by decide +kernel)

theorem holo_representative_code119 : directData.holoMaps[119]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers119 holoSigns119 holo_map_data_code119

theorem holo_numbers_code119 : directData.holoMaps[119]!.pairNumbers = holoNumbers119 :=
  map_numbers_of_tuple _ 3 holoNumbers119 holoSigns119 holo_map_data_code119

theorem holo_signs_code119 : directData.holoMaps[119]!.signs = holoSigns119 :=
  map_signs_of_tuple _ 3 holoNumbers119 holoSigns119 holo_map_data_code119

theorem holo_dimension_code119 :
    ((holoCoordinates directData).gram 119).dimension = 9 :=
  holo_dimension_of_queries directData 119 3 9
    holo_representative_code119 holo_gram_dimension003

theorem holo_shape_code119 :
    directData.holoMaps[119]!.representative < 5 ∧
      directData.holoMaps[119]!.signs.size = directData.holoMaps[119]!.pairNumbers.size ∧
      directData.holoMaps[119]!.pairNumbers.size =
        ((holoCoordinates directData).gram 119).dimension := by
  apply holo_shape_of_queries directData 119 3 9
    holo_representative_code119 (by decide)
  · rw [holo_signs_code119]
    decide
  · rw [holo_numbers_code119]
    decide
  · exact holo_gram_dimension003

def mixedNumbers119 : Array Nat := #[591, 1593, 1923, 1862, 1994, 1463, 2399, 3177, 3507, 3446, 3578, 3693, 3653, 3773, 2879, 3077, 4199, 4397]
def mixedSigns119 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code119 :
    (directData.mixedMaps[119]!.representative,
      directData.mixedMaps[119]!.pairNumbers,
      directData.mixedMaps[119]!.signs) =
        (3,mixedNumbers119,mixedSigns119) := by
  exact projection_of_list_query directData.mixedMaps 119
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers119,mixedSigns119) (by decide +kernel)

theorem mixed_representative_code119 : directData.mixedMaps[119]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers119 mixedSigns119 mixed_map_data_code119

theorem mixed_numbers_code119 : directData.mixedMaps[119]!.pairNumbers = mixedNumbers119 :=
  map_numbers_of_tuple _ 3 mixedNumbers119 mixedSigns119 mixed_map_data_code119

theorem mixed_signs_code119 : directData.mixedMaps[119]!.signs = mixedSigns119 :=
  map_signs_of_tuple _ 3 mixedNumbers119 mixedSigns119 mixed_map_data_code119

theorem mixed_dimension_code119 :
    ((mixedCoordinates directData).gram 119).dimension = 18 :=
  mixed_dimension_of_queries directData 119 3 18
    mixed_representative_code119 mixed_gram_dimension003

theorem mixed_shape_code119 :
    directData.mixedMaps[119]!.representative < 5 ∧
      directData.mixedMaps[119]!.signs.size = directData.mixedMaps[119]!.pairNumbers.size ∧
      directData.mixedMaps[119]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 119).dimension := by
  apply mixed_shape_of_queries directData 119 3 18
    mixed_representative_code119 (by decide)
  · rw [mixed_signs_code119]
    decide
  · rw [mixed_numbers_code119]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
