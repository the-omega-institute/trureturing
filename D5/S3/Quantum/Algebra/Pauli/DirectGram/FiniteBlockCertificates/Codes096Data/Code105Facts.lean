/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code105Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code105 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code105Facts.holo_dimension_code105
   digest: Exact holo_dimension_code105 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers105 : Array Nat := #[826, 1624, 1784]
def holoSigns105 : Array Int := #[1, 1, 1]

theorem holo_map_data_code105 :
    (directData.holoMaps[105]!.representative,
      directData.holoMaps[105]!.pairNumbers,
      directData.holoMaps[105]!.signs) =
        (4,holoNumbers105,holoSigns105) := by
  exact projection_of_list_query directData.holoMaps 105
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers105,holoSigns105) (by decide +kernel)

theorem holo_representative_code105 : directData.holoMaps[105]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers105 holoSigns105 holo_map_data_code105

theorem holo_numbers_code105 : directData.holoMaps[105]!.pairNumbers = holoNumbers105 :=
  map_numbers_of_tuple _ 4 holoNumbers105 holoSigns105 holo_map_data_code105

theorem holo_signs_code105 : directData.holoMaps[105]!.signs = holoSigns105 :=
  map_signs_of_tuple _ 4 holoNumbers105 holoSigns105 holo_map_data_code105

theorem holo_dimension_code105 :
    ((holoCoordinates directData).gram 105).dimension = 3 :=
  holo_dimension_of_queries directData 105 4 3
    holo_representative_code105 holo_gram_dimension004

theorem holo_shape_code105 :
    directData.holoMaps[105]!.representative < 5 ∧
      directData.holoMaps[105]!.signs.size = directData.holoMaps[105]!.pairNumbers.size ∧
      directData.holoMaps[105]!.pairNumbers.size =
        ((holoCoordinates directData).gram 105).dimension := by
  apply holo_shape_of_queries directData 105 4 3
    holo_representative_code105 (by decide)
  · rw [holo_signs_code105]
    decide
  · rw [holo_numbers_code105]
    decide
  · exact holo_gram_dimension004

def mixedNumbers105 : Array Nat := #[917, 2120, 2450, 2582, 2912, 3095]
def mixedSigns105 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code105 :
    (directData.mixedMaps[105]!.representative,
      directData.mixedMaps[105]!.pairNumbers,
      directData.mixedMaps[105]!.signs) =
        (4,mixedNumbers105,mixedSigns105) := by
  exact projection_of_list_query directData.mixedMaps 105
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers105,mixedSigns105) (by decide +kernel)

theorem mixed_representative_code105 : directData.mixedMaps[105]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers105 mixedSigns105 mixed_map_data_code105

theorem mixed_numbers_code105 : directData.mixedMaps[105]!.pairNumbers = mixedNumbers105 :=
  map_numbers_of_tuple _ 4 mixedNumbers105 mixedSigns105 mixed_map_data_code105

theorem mixed_signs_code105 : directData.mixedMaps[105]!.signs = mixedSigns105 :=
  map_signs_of_tuple _ 4 mixedNumbers105 mixedSigns105 mixed_map_data_code105

theorem mixed_dimension_code105 :
    ((mixedCoordinates directData).gram 105).dimension = 6 :=
  mixed_dimension_of_queries directData 105 4 6
    mixed_representative_code105 mixed_gram_dimension004

theorem mixed_shape_code105 :
    directData.mixedMaps[105]!.representative < 5 ∧
      directData.mixedMaps[105]!.signs.size = directData.mixedMaps[105]!.pairNumbers.size ∧
      directData.mixedMaps[105]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 105).dimension := by
  apply mixed_shape_of_queries directData 105 4 6
    mixed_representative_code105 (by decide)
  · rw [mixed_signs_code105]
    decide
  · rw [mixed_numbers_code105]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
