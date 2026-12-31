/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code167Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code167 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code167Facts.holo_dimension_code167
   digest: Exact holo_dimension_code167 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers167 : Array Nat := #[486, 1432, 1471]
def holoSigns167 : Array Int := #[1, 1, 1]

theorem holo_map_data_code167 :
    (directData.holoMaps[167]!.representative,
      directData.holoMaps[167]!.pairNumbers,
      directData.holoMaps[167]!.signs) =
        (4,holoNumbers167,holoSigns167) := by
  exact projection_of_list_query directData.holoMaps 167
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers167,holoSigns167) (by decide +kernel)

theorem holo_representative_code167 : directData.holoMaps[167]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers167 holoSigns167 holo_map_data_code167

theorem holo_numbers_code167 : directData.holoMaps[167]!.pairNumbers = holoNumbers167 :=
  map_numbers_of_tuple _ 4 holoNumbers167 holoSigns167 holo_map_data_code167

theorem holo_signs_code167 : directData.holoMaps[167]!.signs = holoSigns167 :=
  map_signs_of_tuple _ 4 holoNumbers167 holoSigns167 holo_map_data_code167

theorem holo_dimension_code167 :
    ((holoCoordinates directData).gram 167).dimension = 3 :=
  holo_dimension_of_queries directData 167 4 3
    holo_representative_code167 holo_gram_dimension004

theorem holo_shape_code167 :
    directData.holoMaps[167]!.representative < 5 ∧
      directData.holoMaps[167]!.signs.size = directData.holoMaps[167]!.pairNumbers.size ∧
      directData.holoMaps[167]!.pairNumbers.size =
        ((holoCoordinates directData).gram 167).dimension := by
  apply holo_shape_of_queries directData 167 4 3
    holo_representative_code167 (by decide)
  · rw [holo_signs_code167]
    decide
  · rw [holo_numbers_code167]
    decide
  · exact holo_gram_dimension004

def mixedNumbers167 : Array Nat := #[514, 1783, 1849, 2707, 2773, 3022]
def mixedSigns167 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code167 :
    (directData.mixedMaps[167]!.representative,
      directData.mixedMaps[167]!.pairNumbers,
      directData.mixedMaps[167]!.signs) =
        (4,mixedNumbers167,mixedSigns167) := by
  exact projection_of_list_query directData.mixedMaps 167
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers167,mixedSigns167) (by decide +kernel)

theorem mixed_representative_code167 : directData.mixedMaps[167]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers167 mixedSigns167 mixed_map_data_code167

theorem mixed_numbers_code167 : directData.mixedMaps[167]!.pairNumbers = mixedNumbers167 :=
  map_numbers_of_tuple _ 4 mixedNumbers167 mixedSigns167 mixed_map_data_code167

theorem mixed_signs_code167 : directData.mixedMaps[167]!.signs = mixedSigns167 :=
  map_signs_of_tuple _ 4 mixedNumbers167 mixedSigns167 mixed_map_data_code167

theorem mixed_dimension_code167 :
    ((mixedCoordinates directData).gram 167).dimension = 6 :=
  mixed_dimension_of_queries directData 167 4 6
    mixed_representative_code167 mixed_gram_dimension004

theorem mixed_shape_code167 :
    directData.mixedMaps[167]!.representative < 5 ∧
      directData.mixedMaps[167]!.signs.size = directData.mixedMaps[167]!.pairNumbers.size ∧
      directData.mixedMaps[167]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 167).dimension := by
  apply mixed_shape_of_queries directData 167 4 6
    mixed_representative_code167 (by decide)
  · rw [mixed_signs_code167]
    decide
  · rw [mixed_numbers_code167]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
