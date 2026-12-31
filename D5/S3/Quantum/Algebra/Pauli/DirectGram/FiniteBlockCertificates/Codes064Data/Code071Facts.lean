/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code071Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code071 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code071Facts.holo_dimension_code071
   digest: Exact holo_dimension_code071 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers071 : Array Nat := #[544, 978, 1213, 1173, 1262, 1516, 1760, 2170, 2195]
def holoSigns071 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code071 :
    (directData.holoMaps[71]!.representative,
      directData.holoMaps[71]!.pairNumbers,
      directData.holoMaps[71]!.signs) =
        (3,holoNumbers071,holoSigns071) := by
  exact projection_of_list_query directData.holoMaps 71
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers071,holoSigns071) (by decide +kernel)

theorem holo_representative_code071 : directData.holoMaps[71]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers071 holoSigns071 holo_map_data_code071

theorem holo_numbers_code071 : directData.holoMaps[71]!.pairNumbers = holoNumbers071 :=
  map_numbers_of_tuple _ 3 holoNumbers071 holoSigns071 holo_map_data_code071

theorem holo_signs_code071 : directData.holoMaps[71]!.signs = holoSigns071 :=
  map_signs_of_tuple _ 3 holoNumbers071 holoSigns071 holo_map_data_code071

theorem holo_dimension_code071 :
    ((holoCoordinates directData).gram 71).dimension = 9 :=
  holo_dimension_of_queries directData 71 3 9
    holo_representative_code071 holo_gram_dimension003

theorem holo_shape_code071 :
    directData.holoMaps[71]!.representative < 5 ∧
      directData.holoMaps[71]!.signs.size = directData.holoMaps[71]!.pairNumbers.size ∧
      directData.holoMaps[71]!.pairNumbers.size =
        ((holoCoordinates directData).gram 71).dimension := by
  apply holo_shape_of_queries directData 71 3 9
    holo_representative_code071 (by decide)
  · rw [holo_signs_code071]
    decide
  · rw [holo_numbers_code071]
    decide
  · exact holo_gram_dimension003

def mixedNumbers071 : Array Nat := #[580, 1114, 1444, 1383, 1515, 1922, 2390, 2500, 2830, 2769, 2901, 2956, 3050, 3110, 3548, 3680, 4208, 4340]
def mixedSigns071 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code071 :
    (directData.mixedMaps[71]!.representative,
      directData.mixedMaps[71]!.pairNumbers,
      directData.mixedMaps[71]!.signs) =
        (3,mixedNumbers071,mixedSigns071) := by
  exact projection_of_list_query directData.mixedMaps 71
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers071,mixedSigns071) (by decide +kernel)

theorem mixed_representative_code071 : directData.mixedMaps[71]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers071 mixedSigns071 mixed_map_data_code071

theorem mixed_numbers_code071 : directData.mixedMaps[71]!.pairNumbers = mixedNumbers071 :=
  map_numbers_of_tuple _ 3 mixedNumbers071 mixedSigns071 mixed_map_data_code071

theorem mixed_signs_code071 : directData.mixedMaps[71]!.signs = mixedSigns071 :=
  map_signs_of_tuple _ 3 mixedNumbers071 mixedSigns071 mixed_map_data_code071

theorem mixed_dimension_code071 :
    ((mixedCoordinates directData).gram 71).dimension = 18 :=
  mixed_dimension_of_queries directData 71 3 18
    mixed_representative_code071 mixed_gram_dimension003

theorem mixed_shape_code071 :
    directData.mixedMaps[71]!.representative < 5 ∧
      directData.mixedMaps[71]!.signs.size = directData.mixedMaps[71]!.pairNumbers.size ∧
      directData.mixedMaps[71]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 71).dimension := by
  apply mixed_shape_of_queries directData 71 3 18
    mixed_representative_code071 (by decide)
  · rw [mixed_signs_code071]
    decide
  · rw [mixed_numbers_code071]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
