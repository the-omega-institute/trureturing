/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code161Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code161 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code161Facts.holo_dimension_code161
   digest: Exact holo_dimension_code161 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers161 : Array Nat := #[241, 1585, 1687, 1654, 1620, 1435, 1128, 2141, 2216]
def holoSigns161 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code161 :
    (directData.holoMaps[161]!.representative,
      directData.holoMaps[161]!.pairNumbers,
      directData.holoMaps[161]!.signs) =
        (3,holoNumbers161,holoSigns161) := by
  exact projection_of_list_query directData.holoMaps 161
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers161,holoSigns161) (by decide +kernel)

theorem holo_representative_code161 : directData.holoMaps[161]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers161 holoSigns161 holo_map_data_code161

theorem holo_numbers_code161 : directData.holoMaps[161]!.pairNumbers = holoNumbers161 :=
  map_numbers_of_tuple _ 3 holoNumbers161 holoSigns161 holo_map_data_code161

theorem holo_signs_code161 : directData.holoMaps[161]!.signs = holoSigns161 :=
  map_signs_of_tuple _ 3 holoNumbers161 holoSigns161 holo_map_data_code161

theorem holo_dimension_code161 :
    ((holoCoordinates directData).gram 161).dimension = 9 :=
  holo_dimension_of_queries directData 161 3 9
    holo_representative_code161 holo_gram_dimension003

theorem holo_shape_code161 :
    directData.holoMaps[161]!.representative < 5 ∧
      directData.holoMaps[161]!.signs.size = directData.holoMaps[161]!.pairNumbers.size ∧
      directData.holoMaps[161]!.pairNumbers.size =
        ((holoCoordinates directData).gram 161).dimension := by
  apply holo_shape_of_queries directData 161 3 9
    holo_representative_code161 (by decide)
  · rw [holo_signs_code161]
    decide
  · rw [holo_numbers_code161]
    decide
  · exact holo_gram_dimension003

def mixedNumbers161 : Array Nat := #[247, 2050, 2248, 2182, 2116, 1786, 1318, 2512, 2710, 2644, 2578, 3085, 3034, 2974, 3416, 3812, 4076, 4472]
def mixedSigns161 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code161 :
    (directData.mixedMaps[161]!.representative,
      directData.mixedMaps[161]!.pairNumbers,
      directData.mixedMaps[161]!.signs) =
        (3,mixedNumbers161,mixedSigns161) := by
  exact projection_of_list_query directData.mixedMaps 161
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers161,mixedSigns161) (by decide +kernel)

theorem mixed_representative_code161 : directData.mixedMaps[161]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers161 mixedSigns161 mixed_map_data_code161

theorem mixed_numbers_code161 : directData.mixedMaps[161]!.pairNumbers = mixedNumbers161 :=
  map_numbers_of_tuple _ 3 mixedNumbers161 mixedSigns161 mixed_map_data_code161

theorem mixed_signs_code161 : directData.mixedMaps[161]!.signs = mixedSigns161 :=
  map_signs_of_tuple _ 3 mixedNumbers161 mixedSigns161 mixed_map_data_code161

theorem mixed_dimension_code161 :
    ((mixedCoordinates directData).gram 161).dimension = 18 :=
  mixed_dimension_of_queries directData 161 3 18
    mixed_representative_code161 mixed_gram_dimension003

theorem mixed_shape_code161 :
    directData.mixedMaps[161]!.representative < 5 ∧
      directData.mixedMaps[161]!.signs.size = directData.mixedMaps[161]!.pairNumbers.size ∧
      directData.mixedMaps[161]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 161).dimension := by
  apply mixed_shape_of_queries directData 161 3 18
    mixed_representative_code161 (by decide)
  · rw [mixed_signs_code161]
    decide
  · rw [mixed_numbers_code161]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
