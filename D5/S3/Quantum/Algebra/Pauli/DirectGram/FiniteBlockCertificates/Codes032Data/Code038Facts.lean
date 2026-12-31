/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code038Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code038 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code038Facts.holo_dimension_code038
   digest: Exact holo_dimension_code038 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers038 : Array Nat := #[27, 281, 344, 406, 467, 1931, 2146, 2261, 529, 754, 970, 1160, 1212, 1256]
def holoSigns038 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code038 :
    (directData.holoMaps[38]!.representative,
      directData.holoMaps[38]!.pairNumbers,
      directData.holoMaps[38]!.signs) =
        (2,holoNumbers038,holoSigns038) := by
  exact projection_of_list_query directData.holoMaps 38
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers038,holoSigns038) (by decide +kernel)

theorem holo_representative_code038 : directData.holoMaps[38]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers038 holoSigns038 holo_map_data_code038

theorem holo_numbers_code038 : directData.holoMaps[38]!.pairNumbers = holoNumbers038 :=
  map_numbers_of_tuple _ 2 holoNumbers038 holoSigns038 holo_map_data_code038

theorem holo_signs_code038 : directData.holoMaps[38]!.signs = holoSigns038 :=
  map_signs_of_tuple _ 2 holoNumbers038 holoSigns038 holo_map_data_code038

theorem holo_dimension_code038 :
    ((holoCoordinates directData).gram 38).dimension = 14 :=
  holo_dimension_of_queries directData 38 2 14
    holo_representative_code038 holo_gram_dimension002

theorem holo_shape_code038 :
    directData.holoMaps[38]!.representative < 5 ∧
      directData.holoMaps[38]!.signs.size = directData.holoMaps[38]!.pairNumbers.size ∧
      directData.holoMaps[38]!.pairNumbers.size =
        ((holoCoordinates directData).gram 38).dimension := by
  apply holo_shape_of_queries directData 38 2 14
    holo_representative_code038 (by decide)
  · rw [holo_signs_code038]
    decide
  · rw [holo_numbers_code038]
    decide
  · exact holo_gram_dimension002

def mixedNumbers038 : Array Nat := #[27, 291, 359, 427, 495, 2792, 3472, 4152, 565, 832, 1545, 1613, 1681, 1749, 3056, 3736, 4416, 1809, 1888, 1951, 1106, 1370, 1443, 1509, 2030, 2294, 2367, 2433]
def mixedSigns038 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code038 :
    (directData.mixedMaps[38]!.representative,
      directData.mixedMaps[38]!.pairNumbers,
      directData.mixedMaps[38]!.signs) =
        (2,mixedNumbers038,mixedSigns038) := by
  exact projection_of_list_query directData.mixedMaps 38
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers038,mixedSigns038) (by decide +kernel)

theorem mixed_representative_code038 : directData.mixedMaps[38]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers038 mixedSigns038 mixed_map_data_code038

theorem mixed_numbers_code038 : directData.mixedMaps[38]!.pairNumbers = mixedNumbers038 :=
  map_numbers_of_tuple _ 2 mixedNumbers038 mixedSigns038 mixed_map_data_code038

theorem mixed_signs_code038 : directData.mixedMaps[38]!.signs = mixedSigns038 :=
  map_signs_of_tuple _ 2 mixedNumbers038 mixedSigns038 mixed_map_data_code038

theorem mixed_dimension_code038 :
    ((mixedCoordinates directData).gram 38).dimension = 28 :=
  mixed_dimension_of_queries directData 38 2 28
    mixed_representative_code038 mixed_gram_dimension002

theorem mixed_shape_code038 :
    directData.mixedMaps[38]!.representative < 5 ∧
      directData.mixedMaps[38]!.signs.size = directData.mixedMaps[38]!.pairNumbers.size ∧
      directData.mixedMaps[38]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 38).dimension := by
  apply mixed_shape_of_queries directData 38 2 28
    mixed_representative_code038 (by decide)
  · rw [mixed_signs_code038]
    decide
  · rw [mixed_numbers_code038]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
