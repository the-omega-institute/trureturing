/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code197Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code197 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code197Facts.holo_dimension_code197
   digest: Exact holo_dimension_code197 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers197 : Array Nat := #[237, 540, 708, 653, 597, 484, 926, 2137, 2166]
def holoSigns197 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code197 :
    (directData.holoMaps[197]!.representative,
      directData.holoMaps[197]!.pairNumbers,
      directData.holoMaps[197]!.signs) =
        (3,holoNumbers197,holoSigns197) := by
  exact projection_of_list_query directData.holoMaps 197
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers197,holoSigns197) (by decide +kernel)

theorem holo_representative_code197 : directData.holoMaps[197]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers197 holoSigns197 holo_map_data_code197

theorem holo_numbers_code197 : directData.holoMaps[197]!.pairNumbers = holoNumbers197 :=
  map_numbers_of_tuple _ 3 holoNumbers197 holoSigns197 holo_map_data_code197

theorem holo_signs_code197 : directData.holoMaps[197]!.signs = holoSigns197 :=
  map_signs_of_tuple _ 3 holoNumbers197 holoSigns197 holo_map_data_code197

theorem holo_dimension_code197 :
    ((holoCoordinates directData).gram 197).dimension = 9 :=
  holo_dimension_of_queries directData 197 3 9
    holo_representative_code197 holo_gram_dimension003

theorem holo_shape_code197 :
    directData.holoMaps[197]!.representative < 5 ∧
      directData.holoMaps[197]!.signs.size = directData.holoMaps[197]!.pairNumbers.size ∧
      directData.holoMaps[197]!.pairNumbers.size =
        ((holoCoordinates directData).gram 197).dimension := by
  apply holo_shape_of_queries directData 197 3 9
    holo_representative_code197 (by decide)
  · rw [holo_signs_code197]
    decide
  · rw [holo_numbers_code197]
    decide
  · exact holo_gram_dimension003

def mixedNumbers197 : Array Nat := #[243, 576, 774, 708, 642, 512, 1046, 2490, 2688, 2622, 2556, 2817, 2762, 2888, 3412, 3544, 4072, 4204]
def mixedSigns197 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code197 :
    (directData.mixedMaps[197]!.representative,
      directData.mixedMaps[197]!.pairNumbers,
      directData.mixedMaps[197]!.signs) =
        (3,mixedNumbers197,mixedSigns197) := by
  exact projection_of_list_query directData.mixedMaps 197
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers197,mixedSigns197) (by decide +kernel)

theorem mixed_representative_code197 : directData.mixedMaps[197]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers197 mixedSigns197 mixed_map_data_code197

theorem mixed_numbers_code197 : directData.mixedMaps[197]!.pairNumbers = mixedNumbers197 :=
  map_numbers_of_tuple _ 3 mixedNumbers197 mixedSigns197 mixed_map_data_code197

theorem mixed_signs_code197 : directData.mixedMaps[197]!.signs = mixedSigns197 :=
  map_signs_of_tuple _ 3 mixedNumbers197 mixedSigns197 mixed_map_data_code197

theorem mixed_dimension_code197 :
    ((mixedCoordinates directData).gram 197).dimension = 18 :=
  mixed_dimension_of_queries directData 197 3 18
    mixed_representative_code197 mixed_gram_dimension003

theorem mixed_shape_code197 :
    directData.mixedMaps[197]!.representative < 5 ∧
      directData.mixedMaps[197]!.signs.size = directData.mixedMaps[197]!.pairNumbers.size ∧
      directData.mixedMaps[197]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 197).dimension := by
  apply mixed_shape_of_queries directData 197 3 18
    mixed_representative_code197 (by decide)
  · rw [mixed_signs_code197]
    decide
  · rw [mixed_numbers_code197]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
