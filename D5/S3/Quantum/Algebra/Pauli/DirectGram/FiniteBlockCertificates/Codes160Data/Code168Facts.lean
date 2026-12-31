/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code168Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code168 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code168Facts.holo_dimension_code168
   digest: Exact holo_dimension_code168 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers168 : Array Nat := #[32, 161, 415, 650, 869, 1879, 2114, 2249, 99, 226, 1058, 961, 1107, 1012]
def holoSigns168 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code168 :
    (directData.holoMaps[168]!.representative,
      directData.holoMaps[168]!.pairNumbers,
      directData.holoMaps[168]!.signs) =
        (2,holoNumbers168,holoSigns168) := by
  exact projection_of_list_query directData.holoMaps 168
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers168,holoSigns168) (by decide +kernel)

theorem holo_representative_code168 : directData.holoMaps[168]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers168 holoSigns168 holo_map_data_code168

theorem holo_numbers_code168 : directData.holoMaps[168]!.pairNumbers = holoNumbers168 :=
  map_numbers_of_tuple _ 2 holoNumbers168 holoSigns168 holo_map_data_code168

theorem holo_signs_code168 : directData.holoMaps[168]!.signs = holoSigns168 :=
  map_signs_of_tuple _ 2 holoNumbers168 holoSigns168 holo_map_data_code168

theorem holo_dimension_code168 :
    ((holoCoordinates directData).gram 168).dimension = 14 :=
  holo_dimension_of_queries directData 168 2 14
    holo_representative_code168 holo_gram_dimension002

theorem holo_shape_code168 :
    directData.holoMaps[168]!.representative < 5 ∧
      directData.holoMaps[168]!.signs.size = directData.holoMaps[168]!.pairNumbers.size ∧
      directData.holoMaps[168]!.pairNumbers.size =
        ((holoCoordinates directData).gram 168).dimension := by
  apply holo_shape_of_queries directData 168 2 14
    holo_representative_code168 (by decide)
  · rw [holo_signs_code168]
    decide
  · rw [holo_numbers_code168]
    decide
  · exact holo_gram_dimension002

def mixedNumbers168 : Array Nat := #[32, 164, 436, 705, 974, 2659, 3339, 4019, 100, 232, 2012, 2284, 2355, 2426, 3121, 3801, 4481, 2144, 2080, 2212, 1559, 1691, 1627, 1759, 1097, 1229, 1165, 1297]
def mixedSigns168 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code168 :
    (directData.mixedMaps[168]!.representative,
      directData.mixedMaps[168]!.pairNumbers,
      directData.mixedMaps[168]!.signs) =
        (2,mixedNumbers168,mixedSigns168) := by
  exact projection_of_list_query directData.mixedMaps 168
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers168,mixedSigns168) (by decide +kernel)

theorem mixed_representative_code168 : directData.mixedMaps[168]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers168 mixedSigns168 mixed_map_data_code168

theorem mixed_numbers_code168 : directData.mixedMaps[168]!.pairNumbers = mixedNumbers168 :=
  map_numbers_of_tuple _ 2 mixedNumbers168 mixedSigns168 mixed_map_data_code168

theorem mixed_signs_code168 : directData.mixedMaps[168]!.signs = mixedSigns168 :=
  map_signs_of_tuple _ 2 mixedNumbers168 mixedSigns168 mixed_map_data_code168

theorem mixed_dimension_code168 :
    ((mixedCoordinates directData).gram 168).dimension = 28 :=
  mixed_dimension_of_queries directData 168 2 28
    mixed_representative_code168 mixed_gram_dimension002

theorem mixed_shape_code168 :
    directData.mixedMaps[168]!.representative < 5 ∧
      directData.mixedMaps[168]!.signs.size = directData.mixedMaps[168]!.pairNumbers.size ∧
      directData.mixedMaps[168]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 168).dimension := by
  apply mixed_shape_of_queries directData 168 2 28
    mixed_representative_code168 (by decide)
  · rw [mixed_signs_code168]
    decide
  · rw [mixed_numbers_code168]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
