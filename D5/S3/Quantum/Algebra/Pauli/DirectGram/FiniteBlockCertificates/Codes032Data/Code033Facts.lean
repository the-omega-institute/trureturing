/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code033Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code033 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code033Facts.holo_dimension_code033
   digest: Exact holo_dimension_code033 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers033 : Array Nat := #[46, 1582, 1619, 1655, 1690, 1724, 1757, 1789, 1309, 981, 2087, 2213, 2209, 2198]
def holoSigns033 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code033 :
    (directData.holoMaps[33]!.representative,
      directData.holoMaps[33]!.pairNumbers,
      directData.holoMaps[33]!.signs) =
        (2,holoNumbers033,holoSigns033) := by
  exact projection_of_list_query directData.holoMaps 33
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers033,holoSigns033) (by decide +kernel)

theorem holo_representative_code033 : directData.holoMaps[33]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers033 holoSigns033 holo_map_data_code033

theorem holo_numbers_code033 : directData.holoMaps[33]!.pairNumbers = holoNumbers033 :=
  map_numbers_of_tuple _ 2 holoNumbers033 holoSigns033 holo_map_data_code033

theorem holo_signs_code033 : directData.holoMaps[33]!.signs = holoSigns033 :=
  map_signs_of_tuple _ 2 holoNumbers033 holoSigns033 holo_map_data_code033

theorem holo_dimension_code033 :
    ((holoCoordinates directData).gram 33).dimension = 14 :=
  holo_dimension_of_queries directData 33 2 14
    holo_representative_code033 holo_gram_dimension002

theorem holo_shape_code033 :
    directData.holoMaps[33]!.representative < 5 ∧
      directData.holoMaps[33]!.signs.size = directData.holoMaps[33]!.pairNumbers.size ∧
      directData.holoMaps[33]!.pairNumbers.size =
        ((holoCoordinates directData).gram 33).dimension := by
  apply holo_shape_of_queries directData 33 2 14
    holo_representative_code033 (by decide)
  · rw [holo_signs_code033]
    decide
  · rw [holo_numbers_code033]
    decide
  · exact holo_gram_dimension002

def mixedNumbers033 : Array Nat := #[46, 2047, 2115, 2183, 2251, 2319, 2387, 2455, 1585, 1117, 2509, 2577, 2645, 2713, 2781, 2849, 2917, 3082, 3031, 2971, 3215, 3809, 3749, 3683, 3875, 4469, 4409, 4343]
def mixedSigns033 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code033 :
    (directData.mixedMaps[33]!.representative,
      directData.mixedMaps[33]!.pairNumbers,
      directData.mixedMaps[33]!.signs) =
        (2,mixedNumbers033,mixedSigns033) := by
  exact projection_of_list_query directData.mixedMaps 33
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers033,mixedSigns033) (by decide +kernel)

theorem mixed_representative_code033 : directData.mixedMaps[33]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers033 mixedSigns033 mixed_map_data_code033

theorem mixed_numbers_code033 : directData.mixedMaps[33]!.pairNumbers = mixedNumbers033 :=
  map_numbers_of_tuple _ 2 mixedNumbers033 mixedSigns033 mixed_map_data_code033

theorem mixed_signs_code033 : directData.mixedMaps[33]!.signs = mixedSigns033 :=
  map_signs_of_tuple _ 2 mixedNumbers033 mixedSigns033 mixed_map_data_code033

theorem mixed_dimension_code033 :
    ((mixedCoordinates directData).gram 33).dimension = 28 :=
  mixed_dimension_of_queries directData 33 2 28
    mixed_representative_code033 mixed_gram_dimension002

theorem mixed_shape_code033 :
    directData.mixedMaps[33]!.representative < 5 ∧
      directData.mixedMaps[33]!.signs.size = directData.mixedMaps[33]!.pairNumbers.size ∧
      directData.mixedMaps[33]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 33).dimension := by
  apply mixed_shape_of_queries directData 33 2 28
    mixed_representative_code033 (by decide)
  · rw [mixed_signs_code033]
    decide
  · rw [mixed_numbers_code033]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
