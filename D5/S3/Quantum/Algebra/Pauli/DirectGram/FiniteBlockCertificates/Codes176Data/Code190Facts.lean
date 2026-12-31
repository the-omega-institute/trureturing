/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code190Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code190 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code190Facts.holo_dimension_code190
   digest: Exact holo_dimension_code190 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers190 : Array Nat := #[446, 1411, 1490]
def holoSigns190 : Array Int := #[1, 1, 1]

theorem holo_map_data_code190 :
    (directData.holoMaps[190]!.representative,
      directData.holoMaps[190]!.pairNumbers,
      directData.holoMaps[190]!.signs) =
        (4,holoNumbers190,holoSigns190) := by
  exact projection_of_list_query directData.holoMaps 190
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers190,holoSigns190) (by decide +kernel)

theorem holo_representative_code190 : directData.holoMaps[190]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers190 holoSigns190 holo_map_data_code190

theorem holo_numbers_code190 : directData.holoMaps[190]!.pairNumbers = holoNumbers190 :=
  map_numbers_of_tuple _ 4 holoNumbers190 holoSigns190 holo_map_data_code190

theorem holo_signs_code190 : directData.holoMaps[190]!.signs = holoSigns190 :=
  map_signs_of_tuple _ 4 holoNumbers190 holoSigns190 holo_map_data_code190

theorem holo_dimension_code190 :
    ((holoCoordinates directData).gram 190).dimension = 3 :=
  holo_dimension_of_queries directData 190 4 3
    holo_representative_code190 holo_gram_dimension004

theorem holo_shape_code190 :
    directData.holoMaps[190]!.representative < 5 ∧
      directData.holoMaps[190]!.signs.size = directData.holoMaps[190]!.pairNumbers.size ∧
      directData.holoMaps[190]!.pairNumbers.size =
        ((holoCoordinates directData).gram 190).dimension := by
  apply holo_shape_of_queries directData 190 4 3
    holo_representative_code190 (by decide)
  · rw [holo_signs_code190]
    decide
  · rw [holo_numbers_code190]
    decide
  · exact holo_gram_dimension004

def mixedNumbers190 : Array Nat := #[467, 1736, 1868, 3980, 4112, 4361]
def mixedSigns190 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code190 :
    (directData.mixedMaps[190]!.representative,
      directData.mixedMaps[190]!.pairNumbers,
      directData.mixedMaps[190]!.signs) =
        (4,mixedNumbers190,mixedSigns190) := by
  exact projection_of_list_query directData.mixedMaps 190
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers190,mixedSigns190) (by decide +kernel)

theorem mixed_representative_code190 : directData.mixedMaps[190]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers190 mixedSigns190 mixed_map_data_code190

theorem mixed_numbers_code190 : directData.mixedMaps[190]!.pairNumbers = mixedNumbers190 :=
  map_numbers_of_tuple _ 4 mixedNumbers190 mixedSigns190 mixed_map_data_code190

theorem mixed_signs_code190 : directData.mixedMaps[190]!.signs = mixedSigns190 :=
  map_signs_of_tuple _ 4 mixedNumbers190 mixedSigns190 mixed_map_data_code190

theorem mixed_dimension_code190 :
    ((mixedCoordinates directData).gram 190).dimension = 6 :=
  mixed_dimension_of_queries directData 190 4 6
    mixed_representative_code190 mixed_gram_dimension004

theorem mixed_shape_code190 :
    directData.mixedMaps[190]!.representative < 5 ∧
      directData.mixedMaps[190]!.signs.size = directData.mixedMaps[190]!.pairNumbers.size ∧
      directData.mixedMaps[190]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 190).dimension := by
  apply mixed_shape_of_queries directData 190 4 6
    mixed_representative_code190 (by decide)
  · rw [mixed_signs_code190]
    decide
  · rw [mixed_numbers_code190]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
