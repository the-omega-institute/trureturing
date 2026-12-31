/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code162Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code162 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code162Facts.holo_dimension_code162
   digest: Exact holo_dimension_code162 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers162 : Array Nat := #[26, 218, 468, 699, 914, 1905, 2130, 2255, 155, 91, 969, 1113, 1066, 1018]
def holoSigns162 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code162 :
    (directData.holoMaps[162]!.representative,
      directData.holoMaps[162]!.pairNumbers,
      directData.holoMaps[162]!.signs) =
        (2,holoNumbers162,holoSigns162) := by
  exact projection_of_list_query directData.holoMaps 162
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers162,holoSigns162) (by decide +kernel)

theorem holo_representative_code162 : directData.holoMaps[162]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers162 holoSigns162 holo_map_data_code162

theorem holo_numbers_code162 : directData.holoMaps[162]!.pairNumbers = holoNumbers162 :=
  map_numbers_of_tuple _ 2 holoNumbers162 holoSigns162 holo_map_data_code162

theorem holo_signs_code162 : directData.holoMaps[162]!.signs = holoSigns162 :=
  map_signs_of_tuple _ 2 holoNumbers162 holoSigns162 holo_map_data_code162

theorem holo_dimension_code162 :
    ((holoCoordinates directData).gram 162).dimension = 14 :=
  holo_dimension_of_queries directData 162 2 14
    holo_representative_code162 holo_gram_dimension002

theorem holo_shape_code162 :
    directData.holoMaps[162]!.representative < 5 ∧
      directData.holoMaps[162]!.signs.size = directData.holoMaps[162]!.pairNumbers.size ∧
      directData.holoMaps[162]!.pairNumbers.size =
        ((holoCoordinates directData).gram 162).dimension := by
  apply holo_shape_of_queries directData 162 2 14
    holo_representative_code162 (by decide)
  · rw [holo_signs_code162]
    decide
  · rw [holo_numbers_code162]
    decide
  · exact holo_gram_dimension002

def mixedNumbers162 : Array Nat := #[26, 224, 496, 765, 1034, 2725, 3405, 4085, 158, 92, 1544, 1816, 1887, 1958, 3055, 3735, 4415, 1742, 1676, 1610, 1105, 1303, 1237, 1171, 2029, 2227, 2161, 2095]
def mixedSigns162 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code162 :
    (directData.mixedMaps[162]!.representative,
      directData.mixedMaps[162]!.pairNumbers,
      directData.mixedMaps[162]!.signs) =
        (2,mixedNumbers162,mixedSigns162) := by
  exact projection_of_list_query directData.mixedMaps 162
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers162,mixedSigns162) (by decide +kernel)

theorem mixed_representative_code162 : directData.mixedMaps[162]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers162 mixedSigns162 mixed_map_data_code162

theorem mixed_numbers_code162 : directData.mixedMaps[162]!.pairNumbers = mixedNumbers162 :=
  map_numbers_of_tuple _ 2 mixedNumbers162 mixedSigns162 mixed_map_data_code162

theorem mixed_signs_code162 : directData.mixedMaps[162]!.signs = mixedSigns162 :=
  map_signs_of_tuple _ 2 mixedNumbers162 mixedSigns162 mixed_map_data_code162

theorem mixed_dimension_code162 :
    ((mixedCoordinates directData).gram 162).dimension = 28 :=
  mixed_dimension_of_queries directData 162 2 28
    mixed_representative_code162 mixed_gram_dimension002

theorem mixed_shape_code162 :
    directData.mixedMaps[162]!.representative < 5 ∧
      directData.mixedMaps[162]!.signs.size = directData.mixedMaps[162]!.pairNumbers.size ∧
      directData.mixedMaps[162]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 162).dimension := by
  apply mixed_shape_of_queries directData 162 2 28
    mixed_representative_code162 (by decide)
  · rw [mixed_signs_code162]
    decide
  · rw [mixed_numbers_code162]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
