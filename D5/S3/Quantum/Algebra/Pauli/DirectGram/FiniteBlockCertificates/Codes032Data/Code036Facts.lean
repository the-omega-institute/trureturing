/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code036Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code036 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code036Facts.holo_dimension_code036
   digest: Exact holo_dimension_code036 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers036 : Array Nat := #[34, 288, 351, 413, 474, 1932, 2147, 2262, 536, 761, 1153, 963, 1249, 1205]
def holoSigns036 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code036 :
    (directData.holoMaps[36]!.representative,
      directData.holoMaps[36]!.pairNumbers,
      directData.holoMaps[36]!.signs) =
        (2,holoNumbers036,holoSigns036) := by
  exact projection_of_list_query directData.holoMaps 36
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers036,holoSigns036) (by decide +kernel)

theorem holo_representative_code036 : directData.holoMaps[36]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers036 holoSigns036 holo_map_data_code036

theorem holo_numbers_code036 : directData.holoMaps[36]!.pairNumbers = holoNumbers036 :=
  map_numbers_of_tuple _ 2 holoNumbers036 holoSigns036 holo_map_data_code036

theorem holo_signs_code036 : directData.holoMaps[36]!.signs = holoSigns036 :=
  map_signs_of_tuple _ 2 holoNumbers036 holoSigns036 holo_map_data_code036

theorem holo_dimension_code036 :
    ((holoCoordinates directData).gram 36).dimension = 14 :=
  holo_dimension_of_queries directData 36 2 14
    holo_representative_code036 holo_gram_dimension002

theorem holo_shape_code036 :
    directData.holoMaps[36]!.representative < 5 ∧
      directData.holoMaps[36]!.signs.size = directData.holoMaps[36]!.pairNumbers.size ∧
      directData.holoMaps[36]!.pairNumbers.size =
        ((holoCoordinates directData).gram 36).dimension := by
  apply holo_shape_of_queries directData 36 2 14
    holo_representative_code036 (by decide)
  · rw [holo_signs_code036]
    decide
  · rw [holo_numbers_code036]
    decide
  · exact holo_gram_dimension002

def mixedNumbers036 : Array Nat := #[34, 298, 366, 434, 502, 2793, 3473, 4153, 572, 839, 2014, 2082, 2150, 2218, 3123, 3803, 4483, 2278, 2357, 2420, 1561, 1825, 1898, 1964, 1099, 1363, 1436, 1502]
def mixedSigns036 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code036 :
    (directData.mixedMaps[36]!.representative,
      directData.mixedMaps[36]!.pairNumbers,
      directData.mixedMaps[36]!.signs) =
        (2,mixedNumbers036,mixedSigns036) := by
  exact projection_of_list_query directData.mixedMaps 36
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers036,mixedSigns036) (by decide +kernel)

theorem mixed_representative_code036 : directData.mixedMaps[36]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers036 mixedSigns036 mixed_map_data_code036

theorem mixed_numbers_code036 : directData.mixedMaps[36]!.pairNumbers = mixedNumbers036 :=
  map_numbers_of_tuple _ 2 mixedNumbers036 mixedSigns036 mixed_map_data_code036

theorem mixed_signs_code036 : directData.mixedMaps[36]!.signs = mixedSigns036 :=
  map_signs_of_tuple _ 2 mixedNumbers036 mixedSigns036 mixed_map_data_code036

theorem mixed_dimension_code036 :
    ((mixedCoordinates directData).gram 36).dimension = 28 :=
  mixed_dimension_of_queries directData 36 2 28
    mixed_representative_code036 mixed_gram_dimension002

theorem mixed_shape_code036 :
    directData.mixedMaps[36]!.representative < 5 ∧
      directData.mixedMaps[36]!.signs.size = directData.mixedMaps[36]!.pairNumbers.size ∧
      directData.mixedMaps[36]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 36).dimension := by
  apply mixed_shape_of_queries directData 36 2 28
    mixed_representative_code036 (by decide)
  · rw [mixed_signs_code036]
    decide
  · rw [mixed_numbers_code036]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
