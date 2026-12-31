/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code175Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code175 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code175Facts.holo_dimension_code175
   digest: Exact holo_dimension_code175 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers175 : Array Nat := #[426, 1391, 1470]
def holoSigns175 : Array Int := #[1, 1, 1]

theorem holo_map_data_code175 :
    (directData.holoMaps[175]!.representative,
      directData.holoMaps[175]!.pairNumbers,
      directData.holoMaps[175]!.signs) =
        (4,holoNumbers175,holoSigns175) := by
  exact projection_of_list_query directData.holoMaps 175
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers175,holoSigns175) (by decide +kernel)

theorem holo_representative_code175 : directData.holoMaps[175]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers175 holoSigns175 holo_map_data_code175

theorem holo_numbers_code175 : directData.holoMaps[175]!.pairNumbers = holoNumbers175 :=
  map_numbers_of_tuple _ 4 holoNumbers175 holoSigns175 holo_map_data_code175

theorem holo_signs_code175 : directData.holoMaps[175]!.signs = holoSigns175 :=
  map_signs_of_tuple _ 4 holoNumbers175 holoSigns175 holo_map_data_code175

theorem holo_dimension_code175 :
    ((holoCoordinates directData).gram 175).dimension = 3 :=
  holo_dimension_of_queries directData 175 4 3
    holo_representative_code175 holo_gram_dimension004

theorem holo_shape_code175 :
    directData.holoMaps[175]!.representative < 5 ∧
      directData.holoMaps[175]!.signs.size = directData.holoMaps[175]!.pairNumbers.size ∧
      directData.holoMaps[175]!.pairNumbers.size =
        ((holoCoordinates directData).gram 175).dimension := by
  apply holo_shape_of_queries directData 175 4 3
    holo_representative_code175 (by decide)
  · rw [holo_signs_code175]
    decide
  · rw [holo_numbers_code175]
    decide
  · exact holo_gram_dimension004

def mixedNumbers175 : Array Nat := #[447, 1716, 1848, 2640, 2772, 3021]
def mixedSigns175 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code175 :
    (directData.mixedMaps[175]!.representative,
      directData.mixedMaps[175]!.pairNumbers,
      directData.mixedMaps[175]!.signs) =
        (4,mixedNumbers175,mixedSigns175) := by
  exact projection_of_list_query directData.mixedMaps 175
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers175,mixedSigns175) (by decide +kernel)

theorem mixed_representative_code175 : directData.mixedMaps[175]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers175 mixedSigns175 mixed_map_data_code175

theorem mixed_numbers_code175 : directData.mixedMaps[175]!.pairNumbers = mixedNumbers175 :=
  map_numbers_of_tuple _ 4 mixedNumbers175 mixedSigns175 mixed_map_data_code175

theorem mixed_signs_code175 : directData.mixedMaps[175]!.signs = mixedSigns175 :=
  map_signs_of_tuple _ 4 mixedNumbers175 mixedSigns175 mixed_map_data_code175

theorem mixed_dimension_code175 :
    ((mixedCoordinates directData).gram 175).dimension = 6 :=
  mixed_dimension_of_queries directData 175 4 6
    mixed_representative_code175 mixed_gram_dimension004

theorem mixed_shape_code175 :
    directData.mixedMaps[175]!.representative < 5 ∧
      directData.mixedMaps[175]!.signs.size = directData.mixedMaps[175]!.pairNumbers.size ∧
      directData.mixedMaps[175]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 175).dimension := by
  apply mixed_shape_of_queries directData 175 4 6
    mixed_representative_code175 (by decide)
  · rw [mixed_signs_code175]
    decide
  · rw [mixed_numbers_code175]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
