/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code170Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code170 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code170Facts.holo_dimension_code170
   digest: Exact holo_dimension_code170 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers170 : Array Nat := #[25, 154, 408, 643, 862, 1878, 2113, 2248, 92, 219, 968, 1065, 1019, 1114]
def holoSigns170 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code170 :
    (directData.holoMaps[170]!.representative,
      directData.holoMaps[170]!.pairNumbers,
      directData.holoMaps[170]!.signs) =
        (2,holoNumbers170,holoSigns170) := by
  exact projection_of_list_query directData.holoMaps 170
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers170,holoSigns170) (by decide +kernel)

theorem holo_representative_code170 : directData.holoMaps[170]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers170 holoSigns170 holo_map_data_code170

theorem holo_numbers_code170 : directData.holoMaps[170]!.pairNumbers = holoNumbers170 :=
  map_numbers_of_tuple _ 2 holoNumbers170 holoSigns170 holo_map_data_code170

theorem holo_signs_code170 : directData.holoMaps[170]!.signs = holoSigns170 :=
  map_signs_of_tuple _ 2 holoNumbers170 holoSigns170 holo_map_data_code170

theorem holo_dimension_code170 :
    ((holoCoordinates directData).gram 170).dimension = 14 :=
  holo_dimension_of_queries directData 170 2 14
    holo_representative_code170 holo_gram_dimension002

theorem holo_shape_code170 :
    directData.holoMaps[170]!.representative < 5 ∧
      directData.holoMaps[170]!.signs.size = directData.holoMaps[170]!.pairNumbers.size ∧
      directData.holoMaps[170]!.pairNumbers.size =
        ((holoCoordinates directData).gram 170).dimension := by
  apply holo_shape_of_queries directData 170 2 14
    holo_representative_code170 (by decide)
  · rw [holo_signs_code170]
    decide
  · rw [holo_numbers_code170]
    decide
  · exact holo_gram_dimension002

def mixedNumbers170 : Array Nat := #[25, 157, 429, 698, 967, 2658, 3338, 4018, 93, 225, 1543, 1815, 1886, 1957, 3054, 3734, 4414, 1675, 1611, 1743, 1104, 1236, 1172, 1304, 2028, 2160, 2096, 2228]
def mixedSigns170 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code170 :
    (directData.mixedMaps[170]!.representative,
      directData.mixedMaps[170]!.pairNumbers,
      directData.mixedMaps[170]!.signs) =
        (2,mixedNumbers170,mixedSigns170) := by
  exact projection_of_list_query directData.mixedMaps 170
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers170,mixedSigns170) (by decide +kernel)

theorem mixed_representative_code170 : directData.mixedMaps[170]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers170 mixedSigns170 mixed_map_data_code170

theorem mixed_numbers_code170 : directData.mixedMaps[170]!.pairNumbers = mixedNumbers170 :=
  map_numbers_of_tuple _ 2 mixedNumbers170 mixedSigns170 mixed_map_data_code170

theorem mixed_signs_code170 : directData.mixedMaps[170]!.signs = mixedSigns170 :=
  map_signs_of_tuple _ 2 mixedNumbers170 mixedSigns170 mixed_map_data_code170

theorem mixed_dimension_code170 :
    ((mixedCoordinates directData).gram 170).dimension = 28 :=
  mixed_dimension_of_queries directData 170 2 28
    mixed_representative_code170 mixed_gram_dimension002

theorem mixed_shape_code170 :
    directData.mixedMaps[170]!.representative < 5 ∧
      directData.mixedMaps[170]!.signs.size = directData.mixedMaps[170]!.pairNumbers.size ∧
      directData.mixedMaps[170]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 170).dimension := by
  apply mixed_shape_of_queries directData 170 2 28
    mixed_representative_code170 (by decide)
  · rw [mixed_signs_code170]
    decide
  · rw [mixed_numbers_code170]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
