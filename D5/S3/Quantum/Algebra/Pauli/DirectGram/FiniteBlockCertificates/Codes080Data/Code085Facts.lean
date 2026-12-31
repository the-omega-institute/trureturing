/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code085Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code085 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code085Facts.holo_dimension_code085
   digest: Exact holo_dimension_code085 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers085 : Array Nat := #[52, 547, 606, 664, 721, 1230, 1525, 1771, 311, 777, 1838, 1968, 1949, 1996]
def holoSigns085 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code085 :
    (directData.holoMaps[85]!.representative,
      directData.holoMaps[85]!.pairNumbers,
      directData.holoMaps[85]!.signs) =
        (2,holoNumbers085,holoSigns085) := by
  exact projection_of_list_query directData.holoMaps 85
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers085,holoSigns085) (by decide +kernel)

theorem holo_representative_code085 : directData.holoMaps[85]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers085 holoSigns085 holo_map_data_code085

theorem holo_numbers_code085 : directData.holoMaps[85]!.pairNumbers = holoNumbers085 :=
  map_numbers_of_tuple _ 2 holoNumbers085 holoSigns085 holo_map_data_code085

theorem holo_signs_code085 : directData.holoMaps[85]!.signs = holoSigns085 :=
  map_signs_of_tuple _ 2 holoNumbers085 holoSigns085 holo_map_data_code085

theorem holo_dimension_code085 :
    ((holoCoordinates directData).gram 85).dimension = 14 :=
  holo_dimension_of_queries directData 85 2 14
    holo_representative_code085 holo_gram_dimension002

theorem holo_shape_code085 :
    directData.holoMaps[85]!.representative < 5 ∧
      directData.holoMaps[85]!.signs.size = directData.holoMaps[85]!.pairNumbers.size ∧
      directData.holoMaps[85]!.pairNumbers.size =
        ((holoCoordinates directData).gram 85).dimension := by
  apply holo_shape_of_queries directData 85 2 14
    holo_representative_code085 (by decide)
  · rw [holo_signs_code085]
    decide
  · rw [holo_numbers_code085]
    decide
  · exact holo_gram_dimension002

def mixedNumbers085 : Array Nat := #[52, 583, 651, 719, 787, 1461, 1931, 2401, 321, 855, 3157, 3225, 3293, 3361, 3639, 3713, 3787, 3484, 3429, 3555, 2541, 2871, 2810, 2942, 3861, 4191, 4130, 4262]
def mixedSigns085 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code085 :
    (directData.mixedMaps[85]!.representative,
      directData.mixedMaps[85]!.pairNumbers,
      directData.mixedMaps[85]!.signs) =
        (2,mixedNumbers085,mixedSigns085) := by
  exact projection_of_list_query directData.mixedMaps 85
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers085,mixedSigns085) (by decide +kernel)

theorem mixed_representative_code085 : directData.mixedMaps[85]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers085 mixedSigns085 mixed_map_data_code085

theorem mixed_numbers_code085 : directData.mixedMaps[85]!.pairNumbers = mixedNumbers085 :=
  map_numbers_of_tuple _ 2 mixedNumbers085 mixedSigns085 mixed_map_data_code085

theorem mixed_signs_code085 : directData.mixedMaps[85]!.signs = mixedSigns085 :=
  map_signs_of_tuple _ 2 mixedNumbers085 mixedSigns085 mixed_map_data_code085

theorem mixed_dimension_code085 :
    ((mixedCoordinates directData).gram 85).dimension = 28 :=
  mixed_dimension_of_queries directData 85 2 28
    mixed_representative_code085 mixed_gram_dimension002

theorem mixed_shape_code085 :
    directData.mixedMaps[85]!.representative < 5 ∧
      directData.mixedMaps[85]!.signs.size = directData.mixedMaps[85]!.pairNumbers.size ∧
      directData.mixedMaps[85]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 85).dimension := by
  apply mixed_shape_of_queries directData 85 2 28
    mixed_representative_code085 (by decide)
  · rw [mixed_signs_code085]
    decide
  · rw [mixed_numbers_code085]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
