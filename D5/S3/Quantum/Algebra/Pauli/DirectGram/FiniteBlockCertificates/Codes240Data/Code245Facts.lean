/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code245Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code245 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code245Facts.holo_dimension_code245
   digest: Exact holo_dimension_code245 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers245 : Array Nat := #[727, 1702, 1765]
def holoSigns245 : Array Int := #[1, 1, 1]

theorem holo_map_data_code245 :
    (directData.holoMaps[245]!.representative,
      directData.holoMaps[245]!.pairNumbers,
      directData.holoMaps[245]!.signs) =
        (4,holoNumbers245,holoSigns245) := by
  exact projection_of_list_query directData.holoMaps 245
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers245,holoSigns245) (by decide +kernel)

theorem holo_representative_code245 : directData.holoMaps[245]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers245 holoSigns245 holo_map_data_code245

theorem holo_numbers_code245 : directData.holoMaps[245]!.pairNumbers = holoNumbers245 :=
  map_numbers_of_tuple _ 4 holoNumbers245 holoSigns245 holo_map_data_code245

theorem holo_signs_code245 : directData.holoMaps[245]!.signs = holoSigns245 :=
  map_signs_of_tuple _ 4 holoNumbers245 holoSigns245 holo_map_data_code245

theorem holo_dimension_code245 :
    ((holoCoordinates directData).gram 245).dimension = 3 :=
  holo_dimension_of_queries directData 245 4 3
    holo_representative_code245 holo_gram_dimension004

theorem holo_shape_code245 :
    directData.holoMaps[245]!.representative < 5 ∧
      directData.holoMaps[245]!.signs.size = directData.holoMaps[245]!.pairNumbers.size ∧
      directData.holoMaps[245]!.pairNumbers.size =
        ((holoCoordinates directData).gram 245).dimension := by
  apply holo_shape_of_queries directData 245 4 3
    holo_representative_code245 (by decide)
  · rw [holo_signs_code245]
    decide
  · rw [holo_numbers_code245]
    decide
  · exact holo_gram_dimension004

def mixedNumbers245 : Array Nat := #[793, 2263, 2395, 3385, 3517, 3763]
def mixedSigns245 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code245 :
    (directData.mixedMaps[245]!.representative,
      directData.mixedMaps[245]!.pairNumbers,
      directData.mixedMaps[245]!.signs) =
        (4,mixedNumbers245,mixedSigns245) := by
  exact projection_of_list_query directData.mixedMaps 245
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers245,mixedSigns245) (by decide +kernel)

theorem mixed_representative_code245 : directData.mixedMaps[245]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers245 mixedSigns245 mixed_map_data_code245

theorem mixed_numbers_code245 : directData.mixedMaps[245]!.pairNumbers = mixedNumbers245 :=
  map_numbers_of_tuple _ 4 mixedNumbers245 mixedSigns245 mixed_map_data_code245

theorem mixed_signs_code245 : directData.mixedMaps[245]!.signs = mixedSigns245 :=
  map_signs_of_tuple _ 4 mixedNumbers245 mixedSigns245 mixed_map_data_code245

theorem mixed_dimension_code245 :
    ((mixedCoordinates directData).gram 245).dimension = 6 :=
  mixed_dimension_of_queries directData 245 4 6
    mixed_representative_code245 mixed_gram_dimension004

theorem mixed_shape_code245 :
    directData.mixedMaps[245]!.representative < 5 ∧
      directData.mixedMaps[245]!.signs.size = directData.mixedMaps[245]!.pairNumbers.size ∧
      directData.mixedMaps[245]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 245).dimension := by
  apply mixed_shape_of_queries directData 245 4 6
    mixed_representative_code245 (by decide)
  · rw [mixed_signs_code245]
    decide
  · rw [mixed_numbers_code245]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
