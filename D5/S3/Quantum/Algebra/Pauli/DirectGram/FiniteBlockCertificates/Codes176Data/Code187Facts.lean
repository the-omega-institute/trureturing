/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code187Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code187 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code187Facts.holo_dimension_code187
   digest: Exact holo_dimension_code187 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers187 : Array Nat := #[186, 1314, 1397, 1358, 1439, 1091, 1670, 1898, 2039]
def holoSigns187 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code187 :
    (directData.holoMaps[187]!.representative,
      directData.holoMaps[187]!.pairNumbers,
      directData.holoMaps[187]!.signs) =
        (3,holoNumbers187,holoSigns187) := by
  exact projection_of_list_query directData.holoMaps 187
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers187,holoSigns187) (by decide +kernel)

theorem holo_representative_code187 : directData.holoMaps[187]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers187 holoSigns187 holo_map_data_code187

theorem holo_numbers_code187 : directData.holoMaps[187]!.pairNumbers = holoNumbers187 :=
  map_numbers_of_tuple _ 3 holoNumbers187 holoSigns187 holo_map_data_code187

theorem holo_signs_code187 : directData.holoMaps[187]!.signs = holoSigns187 :=
  map_signs_of_tuple _ 3 holoNumbers187 holoSigns187 holo_map_data_code187

theorem holo_dimension_code187 :
    ((holoCoordinates directData).gram 187).dimension = 9 :=
  holo_dimension_of_queries directData 187 3 9
    holo_representative_code187 holo_gram_dimension003

theorem holo_shape_code187 :
    directData.holoMaps[187]!.representative < 5 ∧
      directData.holoMaps[187]!.signs.size = directData.holoMaps[187]!.pairNumbers.size ∧
      directData.holoMaps[187]!.pairNumbers.size =
        ((holoCoordinates directData).gram 187).dimension := by
  apply holo_shape_of_queries directData 187 3 9
    holo_representative_code187 (by decide)
  · rw [holo_signs_code187]
    decide
  · rw [holo_numbers_code187]
    decide
  · exact holo_gram_dimension003

def mixedNumbers187 : Array Nat := #[189, 1590, 1722, 1658, 1790, 1262, 2198, 3174, 3306, 3242, 3374, 3687, 3650, 3770, 2678, 3074, 3998, 4394]
def mixedSigns187 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code187 :
    (directData.mixedMaps[187]!.representative,
      directData.mixedMaps[187]!.pairNumbers,
      directData.mixedMaps[187]!.signs) =
        (3,mixedNumbers187,mixedSigns187) := by
  exact projection_of_list_query directData.mixedMaps 187
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers187,mixedSigns187) (by decide +kernel)

theorem mixed_representative_code187 : directData.mixedMaps[187]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers187 mixedSigns187 mixed_map_data_code187

theorem mixed_numbers_code187 : directData.mixedMaps[187]!.pairNumbers = mixedNumbers187 :=
  map_numbers_of_tuple _ 3 mixedNumbers187 mixedSigns187 mixed_map_data_code187

theorem mixed_signs_code187 : directData.mixedMaps[187]!.signs = mixedSigns187 :=
  map_signs_of_tuple _ 3 mixedNumbers187 mixedSigns187 mixed_map_data_code187

theorem mixed_dimension_code187 :
    ((mixedCoordinates directData).gram 187).dimension = 18 :=
  mixed_dimension_of_queries directData 187 3 18
    mixed_representative_code187 mixed_gram_dimension003

theorem mixed_shape_code187 :
    directData.mixedMaps[187]!.representative < 5 ∧
      directData.mixedMaps[187]!.signs.size = directData.mixedMaps[187]!.pairNumbers.size ∧
      directData.mixedMaps[187]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 187).dimension := by
  apply mixed_shape_of_queries directData 187 3 18
    mixed_representative_code187 (by decide)
  · rw [mixed_signs_code187]
    decide
  · rw [mixed_numbers_code187]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
