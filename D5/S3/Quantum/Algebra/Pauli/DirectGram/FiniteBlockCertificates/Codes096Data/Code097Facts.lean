/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code097Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code097 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code097Facts.holo_dimension_code097
   digest: Exact holo_dimension_code097 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers097 : Array Nat := #[772, 1588, 1783, 1756, 1725, 1552, 1266, 2186, 2219]
def holoSigns097 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code097 :
    (directData.holoMaps[97]!.representative,
      directData.holoMaps[97]!.pairNumbers,
      directData.holoMaps[97]!.signs) =
        (3,holoNumbers097,holoSigns097) := by
  exact projection_of_list_query directData.holoMaps 97
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers097,holoSigns097) (by decide +kernel)

theorem holo_representative_code097 : directData.holoMaps[97]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers097 holoSigns097 holo_map_data_code097

theorem holo_numbers_code097 : directData.holoMaps[97]!.pairNumbers = holoNumbers097 :=
  map_numbers_of_tuple _ 3 holoNumbers097 holoSigns097 holo_map_data_code097

theorem holo_signs_code097 : directData.holoMaps[97]!.signs = holoSigns097 :=
  map_signs_of_tuple _ 3 holoNumbers097 holoSigns097 holo_map_data_code097

theorem holo_dimension_code097 :
    ((holoCoordinates directData).gram 97).dimension = 9 :=
  holo_dimension_of_queries directData 97 3 9
    holo_representative_code097 holo_gram_dimension003

theorem holo_shape_code097 :
    directData.holoMaps[97]!.representative < 5 ∧
      directData.holoMaps[97]!.signs.size = directData.holoMaps[97]!.pairNumbers.size ∧
      directData.holoMaps[97]!.pairNumbers.size =
        ((holoCoordinates directData).gram 97).dimension := by
  apply holo_shape_of_queries directData 97 3 9
    holo_representative_code097 (by decide)
  · rw [holo_signs_code097]
    decide
  · rw [holo_numbers_code097]
    decide
  · exact holo_gram_dimension003

def mixedNumbers097 : Array Nat := #[850, 2053, 2449, 2386, 2320, 1987, 1519, 2515, 2911, 2848, 2782, 3094, 3037, 2977, 3617, 3815, 4277, 4475]
def mixedSigns097 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code097 :
    (directData.mixedMaps[97]!.representative,
      directData.mixedMaps[97]!.pairNumbers,
      directData.mixedMaps[97]!.signs) =
        (3,mixedNumbers097,mixedSigns097) := by
  exact projection_of_list_query directData.mixedMaps 97
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers097,mixedSigns097) (by decide +kernel)

theorem mixed_representative_code097 : directData.mixedMaps[97]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers097 mixedSigns097 mixed_map_data_code097

theorem mixed_numbers_code097 : directData.mixedMaps[97]!.pairNumbers = mixedNumbers097 :=
  map_numbers_of_tuple _ 3 mixedNumbers097 mixedSigns097 mixed_map_data_code097

theorem mixed_signs_code097 : directData.mixedMaps[97]!.signs = mixedSigns097 :=
  map_signs_of_tuple _ 3 mixedNumbers097 mixedSigns097 mixed_map_data_code097

theorem mixed_dimension_code097 :
    ((mixedCoordinates directData).gram 97).dimension = 18 :=
  mixed_dimension_of_queries directData 97 3 18
    mixed_representative_code097 mixed_gram_dimension003

theorem mixed_shape_code097 :
    directData.mixedMaps[97]!.representative < 5 ∧
      directData.mixedMaps[97]!.signs.size = directData.mixedMaps[97]!.pairNumbers.size ∧
      directData.mixedMaps[97]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 97).dimension := by
  apply mixed_shape_of_queries directData 97 3 18
    mixed_representative_code097 (by decide)
  · rw [mixed_signs_code097]
    decide
  · rw [mixed_numbers_code097]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
