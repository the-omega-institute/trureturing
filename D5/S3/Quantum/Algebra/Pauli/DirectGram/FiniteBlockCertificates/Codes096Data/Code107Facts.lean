/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code107Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code107 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code107Facts.holo_dimension_code107
   digest: Exact holo_dimension_code107 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers107 : Array Nat := #[825, 1351, 1546]
def holoSigns107 : Array Int := #[1, 1, 1]

theorem holo_map_data_code107 :
    (directData.holoMaps[107]!.representative,
      directData.holoMaps[107]!.pairNumbers,
      directData.holoMaps[107]!.signs) =
        (4,holoNumbers107,holoSigns107) := by
  exact projection_of_list_query directData.holoMaps 107
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers107,holoSigns107) (by decide +kernel)

theorem holo_representative_code107 : directData.holoMaps[107]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers107 holoSigns107 holo_map_data_code107

theorem holo_numbers_code107 : directData.holoMaps[107]!.pairNumbers = holoNumbers107 :=
  map_numbers_of_tuple _ 4 holoNumbers107 holoSigns107 holo_map_data_code107

theorem holo_signs_code107 : directData.holoMaps[107]!.signs = holoSigns107 :=
  map_signs_of_tuple _ 4 holoNumbers107 holoSigns107 holo_map_data_code107

theorem holo_dimension_code107 :
    ((holoCoordinates directData).gram 107).dimension = 3 :=
  holo_dimension_of_queries directData 107 4 3
    holo_representative_code107 holo_gram_dimension004

theorem holo_shape_code107 :
    directData.holoMaps[107]!.representative < 5 ∧
      directData.holoMaps[107]!.signs.size = directData.holoMaps[107]!.pairNumbers.size ∧
      directData.holoMaps[107]!.pairNumbers.size =
        ((holoCoordinates directData).gram 107).dimension := by
  apply holo_shape_of_queries directData 107 4 3
    holo_representative_code107 (by decide)
  · rw [holo_signs_code107]
    decide
  · rw [holo_numbers_code107]
    decide
  · exact holo_gram_dimension004

def mixedNumbers107 : Array Nat := #[916, 1651, 1981, 2575, 2905, 3028]
def mixedSigns107 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code107 :
    (directData.mixedMaps[107]!.representative,
      directData.mixedMaps[107]!.pairNumbers,
      directData.mixedMaps[107]!.signs) =
        (4,mixedNumbers107,mixedSigns107) := by
  exact projection_of_list_query directData.mixedMaps 107
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers107,mixedSigns107) (by decide +kernel)

theorem mixed_representative_code107 : directData.mixedMaps[107]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers107 mixedSigns107 mixed_map_data_code107

theorem mixed_numbers_code107 : directData.mixedMaps[107]!.pairNumbers = mixedNumbers107 :=
  map_numbers_of_tuple _ 4 mixedNumbers107 mixedSigns107 mixed_map_data_code107

theorem mixed_signs_code107 : directData.mixedMaps[107]!.signs = mixedSigns107 :=
  map_signs_of_tuple _ 4 mixedNumbers107 mixedSigns107 mixed_map_data_code107

theorem mixed_dimension_code107 :
    ((mixedCoordinates directData).gram 107).dimension = 6 :=
  mixed_dimension_of_queries directData 107 4 6
    mixed_representative_code107 mixed_gram_dimension004

theorem mixed_shape_code107 :
    directData.mixedMaps[107]!.representative < 5 ∧
      directData.mixedMaps[107]!.signs.size = directData.mixedMaps[107]!.pairNumbers.size ∧
      directData.mixedMaps[107]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 107).dimension := by
  apply mixed_shape_of_queries directData 107 4 6
    mixed_representative_code107 (by decide)
  · rw [mixed_signs_code107]
    decide
  · rw [mixed_numbers_code107]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
