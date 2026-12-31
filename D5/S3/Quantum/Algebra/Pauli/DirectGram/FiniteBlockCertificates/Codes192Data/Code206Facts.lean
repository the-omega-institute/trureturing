/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code206Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code206 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code206Facts.holo_dimension_code206
   digest: Exact holo_dimension_code206 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers206 : Array Nat := #[152, 518, 631, 577, 688, 403, 853, 1385, 1502]
def holoSigns206 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code206 :
    (directData.holoMaps[206]!.representative,
      directData.holoMaps[206]!.pairNumbers,
      directData.holoMaps[206]!.signs) =
        (3,holoNumbers206,holoSigns206) := by
  exact projection_of_list_query directData.holoMaps 206
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers206,holoSigns206) (by decide +kernel)

theorem holo_representative_code206 : directData.holoMaps[206]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers206 holoSigns206 holo_map_data_code206

theorem holo_numbers_code206 : directData.holoMaps[206]!.pairNumbers = holoNumbers206 :=
  map_numbers_of_tuple _ 3 holoNumbers206 holoSigns206 holo_map_data_code206

theorem holo_signs_code206 : directData.holoMaps[206]!.signs = holoSigns206 :=
  map_signs_of_tuple _ 3 holoNumbers206 holoSigns206 holo_map_data_code206

theorem holo_dimension_code206 :
    ((holoCoordinates directData).gram 206).dimension = 9 :=
  holo_dimension_of_queries directData 206 3 9
    holo_representative_code206 holo_gram_dimension003

theorem holo_shape_code206 :
    directData.holoMaps[206]!.representative < 5 ∧
      directData.holoMaps[206]!.signs.size = directData.holoMaps[206]!.pairNumbers.size ∧
      directData.holoMaps[206]!.pairNumbers.size =
        ((holoCoordinates directData).gram 206).dimension := by
  apply holo_shape_of_queries directData 206 3 9
    holo_representative_code206 (by decide)
  · rw [holo_signs_code206]
    decide
  · rw [holo_numbers_code206]
    decide
  · exact holo_gram_dimension003

def mixedNumbers206 : Array Nat := #[155, 554, 686, 622, 754, 424, 958, 1082, 1214, 1150, 1282, 1409, 1354, 1480, 1710, 1908, 2172, 2370]
def mixedSigns206 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code206 :
    (directData.mixedMaps[206]!.representative,
      directData.mixedMaps[206]!.pairNumbers,
      directData.mixedMaps[206]!.signs) =
        (3,mixedNumbers206,mixedSigns206) := by
  exact projection_of_list_query directData.mixedMaps 206
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers206,mixedSigns206) (by decide +kernel)

theorem mixed_representative_code206 : directData.mixedMaps[206]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers206 mixedSigns206 mixed_map_data_code206

theorem mixed_numbers_code206 : directData.mixedMaps[206]!.pairNumbers = mixedNumbers206 :=
  map_numbers_of_tuple _ 3 mixedNumbers206 mixedSigns206 mixed_map_data_code206

theorem mixed_signs_code206 : directData.mixedMaps[206]!.signs = mixedSigns206 :=
  map_signs_of_tuple _ 3 mixedNumbers206 mixedSigns206 mixed_map_data_code206

theorem mixed_dimension_code206 :
    ((mixedCoordinates directData).gram 206).dimension = 18 :=
  mixed_dimension_of_queries directData 206 3 18
    mixed_representative_code206 mixed_gram_dimension003

theorem mixed_shape_code206 :
    directData.mixedMaps[206]!.representative < 5 ∧
      directData.mixedMaps[206]!.signs.size = directData.mixedMaps[206]!.pairNumbers.size ∧
      directData.mixedMaps[206]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 206).dimension := by
  apply mixed_shape_of_queries directData 206 3 18
    mixed_representative_code206 (by decide)
  · rw [mixed_signs_code206]
    decide
  · rw [mixed_numbers_code206]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
