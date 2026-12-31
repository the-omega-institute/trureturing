/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code099Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code099 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code099Facts.holo_dimension_code099
   digest: Exact holo_dimension_code099 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers099 : Array Nat := #[771, 1308, 1545, 1511, 1473, 1267, 1790, 2185, 2208]
def holoSigns099 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code099 :
    (directData.holoMaps[99]!.representative,
      directData.holoMaps[99]!.pairNumbers,
      directData.holoMaps[99]!.signs) =
        (3,holoNumbers099,holoSigns099) := by
  exact projection_of_list_query directData.holoMaps 99
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers099,holoSigns099) (by decide +kernel)

theorem holo_representative_code099 : directData.holoMaps[99]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers099 holoSigns099 holo_map_data_code099

theorem holo_numbers_code099 : directData.holoMaps[99]!.pairNumbers = holoNumbers099 :=
  map_numbers_of_tuple _ 3 holoNumbers099 holoSigns099 holo_map_data_code099

theorem holo_signs_code099 : directData.holoMaps[99]!.signs = holoSigns099 :=
  map_signs_of_tuple _ 3 holoNumbers099 holoSigns099 holo_map_data_code099

theorem holo_dimension_code099 :
    ((holoCoordinates directData).gram 99).dimension = 9 :=
  holo_dimension_of_queries directData 99 3 9
    holo_representative_code099 holo_gram_dimension003

theorem holo_shape_code099 :
    directData.holoMaps[99]!.representative < 5 ∧
      directData.holoMaps[99]!.signs.size = directData.holoMaps[99]!.pairNumbers.size ∧
      directData.holoMaps[99]!.pairNumbers.size =
        ((holoCoordinates directData).gram 99).dimension := by
  apply holo_shape_of_queries directData 99 3 9
    holo_representative_code099 (by decide)
  · rw [holo_signs_code099]
    decide
  · rw [holo_numbers_code099]
    decide
  · exact holo_gram_dimension003

def mixedNumbers099 : Array Nat := #[849, 1584, 1980, 1917, 1851, 1520, 2456, 2508, 2904, 2841, 2775, 3027, 2984, 3104, 3616, 3748, 4276, 4408]
def mixedSigns099 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code099 :
    (directData.mixedMaps[99]!.representative,
      directData.mixedMaps[99]!.pairNumbers,
      directData.mixedMaps[99]!.signs) =
        (3,mixedNumbers099,mixedSigns099) := by
  exact projection_of_list_query directData.mixedMaps 99
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers099,mixedSigns099) (by decide +kernel)

theorem mixed_representative_code099 : directData.mixedMaps[99]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers099 mixedSigns099 mixed_map_data_code099

theorem mixed_numbers_code099 : directData.mixedMaps[99]!.pairNumbers = mixedNumbers099 :=
  map_numbers_of_tuple _ 3 mixedNumbers099 mixedSigns099 mixed_map_data_code099

theorem mixed_signs_code099 : directData.mixedMaps[99]!.signs = mixedSigns099 :=
  map_signs_of_tuple _ 3 mixedNumbers099 mixedSigns099 mixed_map_data_code099

theorem mixed_dimension_code099 :
    ((mixedCoordinates directData).gram 99).dimension = 18 :=
  mixed_dimension_of_queries directData 99 3 18
    mixed_representative_code099 mixed_gram_dimension003

theorem mixed_shape_code099 :
    directData.mixedMaps[99]!.representative < 5 ∧
      directData.mixedMaps[99]!.signs.size = directData.mixedMaps[99]!.pairNumbers.size ∧
      directData.mixedMaps[99]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 99).dimension := by
  apply mixed_shape_of_queries directData 99 3 18
    mixed_representative_code099 (by decide)
  · rw [mixed_signs_code099]
    decide
  · rw [mixed_numbers_code099]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
