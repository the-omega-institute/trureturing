/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code141Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code141 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code141Facts.holo_dimension_code141
   digest: Exact holo_dimension_code141 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers141 : Array Nat := #[172, 297, 418, 360, 479, 658, 875, 2119, 2150]
def holoSigns141 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code141 :
    (directData.holoMaps[141]!.representative,
      directData.holoMaps[141]!.pairNumbers,
      directData.holoMaps[141]!.signs) =
        (3,holoNumbers141,holoSigns141) := by
  exact projection_of_list_query directData.holoMaps 141
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers141,holoSigns141) (by decide +kernel)

theorem holo_representative_code141 : directData.holoMaps[141]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers141 holoSigns141 holo_map_data_code141

theorem holo_numbers_code141 : directData.holoMaps[141]!.pairNumbers = holoNumbers141 :=
  map_numbers_of_tuple _ 3 holoNumbers141 holoSigns141 holo_map_data_code141

theorem holo_signs_code141 : directData.holoMaps[141]!.signs = holoSigns141 :=
  map_signs_of_tuple _ 3 holoNumbers141 holoSigns141 holo_map_data_code141

theorem holo_dimension_code141 :
    ((holoCoordinates directData).gram 141).dimension = 9 :=
  holo_dimension_of_queries directData 141 3 9
    holo_representative_code141 holo_gram_dimension003

theorem holo_shape_code141 :
    directData.holoMaps[141]!.representative < 5 ∧
      directData.holoMaps[141]!.signs.size = directData.holoMaps[141]!.pairNumbers.size ∧
      directData.holoMaps[141]!.pairNumbers.size =
        ((holoCoordinates directData).gram 141).dimension := by
  apply holo_shape_of_queries directData 141 3 9
    holo_representative_code141 (by decide)
  · rw [holo_signs_code141]
    decide
  · rw [holo_numbers_code141]
    decide
  · exact holo_gram_dimension003

def mixedNumbers141 : Array Nat := #[175, 307, 439, 375, 507, 713, 980, 2485, 2617, 2553, 2685, 2749, 2828, 2891, 3344, 3476, 4004, 4136]
def mixedSigns141 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code141 :
    (directData.mixedMaps[141]!.representative,
      directData.mixedMaps[141]!.pairNumbers,
      directData.mixedMaps[141]!.signs) =
        (3,mixedNumbers141,mixedSigns141) := by
  exact projection_of_list_query directData.mixedMaps 141
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers141,mixedSigns141) (by decide +kernel)

theorem mixed_representative_code141 : directData.mixedMaps[141]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers141 mixedSigns141 mixed_map_data_code141

theorem mixed_numbers_code141 : directData.mixedMaps[141]!.pairNumbers = mixedNumbers141 :=
  map_numbers_of_tuple _ 3 mixedNumbers141 mixedSigns141 mixed_map_data_code141

theorem mixed_signs_code141 : directData.mixedMaps[141]!.signs = mixedSigns141 :=
  map_signs_of_tuple _ 3 mixedNumbers141 mixedSigns141 mixed_map_data_code141

theorem mixed_dimension_code141 :
    ((mixedCoordinates directData).gram 141).dimension = 18 :=
  mixed_dimension_of_queries directData 141 3 18
    mixed_representative_code141 mixed_gram_dimension003

theorem mixed_shape_code141 :
    directData.mixedMaps[141]!.representative < 5 ∧
      directData.mixedMaps[141]!.signs.size = directData.mixedMaps[141]!.pairNumbers.size ∧
      directData.mixedMaps[141]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 141).dimension := by
  apply mixed_shape_of_queries directData 141 3 18
    mixed_representative_code141 (by decide)
  · rw [mixed_signs_code141]
    decide
  · rw [mixed_numbers_code141]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
