/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code083Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code083 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code083Facts.holo_dimension_code083
   digest: Exact holo_dimension_code083 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers083 : Array Nat := #[780, 989, 1268, 1227, 1182, 1564, 1801, 1999, 2021]
def holoSigns083 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code083 :
    (directData.holoMaps[83]!.representative,
      directData.holoMaps[83]!.pairNumbers,
      directData.holoMaps[83]!.signs) =
        (3,holoNumbers083,holoSigns083) := by
  exact projection_of_list_query directData.holoMaps 83
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers083,holoSigns083) (by decide +kernel)

theorem holo_representative_code083 : directData.holoMaps[83]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers083 holoSigns083 holo_map_data_code083

theorem holo_numbers_code083 : directData.holoMaps[83]!.pairNumbers = holoNumbers083 :=
  map_numbers_of_tuple _ 3 holoNumbers083 holoSigns083 holo_map_data_code083

theorem holo_signs_code083 : directData.holoMaps[83]!.signs = holoSigns083 :=
  map_signs_of_tuple _ 3 holoNumbers083 holoSigns083 holo_map_data_code083

theorem holo_dimension_code083 :
    ((holoCoordinates directData).gram 83).dimension = 9 :=
  holo_dimension_of_queries directData 83 3 9
    holo_representative_code083 holo_gram_dimension003

theorem holo_shape_code083 :
    directData.holoMaps[83]!.representative < 5 ∧
      directData.holoMaps[83]!.signs.size = directData.holoMaps[83]!.pairNumbers.size ∧
      directData.holoMaps[83]!.pairNumbers.size =
        ((holoCoordinates directData).gram 83).dimension := by
  apply holo_shape_of_queries directData 83 3 9
    holo_representative_code083 (by decide)
  · rw [holo_signs_code083]
    decide
  · rw [holo_numbers_code083]
    decide
  · exact holo_gram_dimension003

def mixedNumbers083 : Array Nat := #[858, 1125, 1521, 1458, 1392, 1999, 2467, 3171, 3567, 3504, 3438, 3630, 3721, 3781, 2945, 3011, 4265, 4331]
def mixedSigns083 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code083 :
    (directData.mixedMaps[83]!.representative,
      directData.mixedMaps[83]!.pairNumbers,
      directData.mixedMaps[83]!.signs) =
        (3,mixedNumbers083,mixedSigns083) := by
  exact projection_of_list_query directData.mixedMaps 83
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers083,mixedSigns083) (by decide +kernel)

theorem mixed_representative_code083 : directData.mixedMaps[83]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers083 mixedSigns083 mixed_map_data_code083

theorem mixed_numbers_code083 : directData.mixedMaps[83]!.pairNumbers = mixedNumbers083 :=
  map_numbers_of_tuple _ 3 mixedNumbers083 mixedSigns083 mixed_map_data_code083

theorem mixed_signs_code083 : directData.mixedMaps[83]!.signs = mixedSigns083 :=
  map_signs_of_tuple _ 3 mixedNumbers083 mixedSigns083 mixed_map_data_code083

theorem mixed_dimension_code083 :
    ((mixedCoordinates directData).gram 83).dimension = 18 :=
  mixed_dimension_of_queries directData 83 3 18
    mixed_representative_code083 mixed_gram_dimension003

theorem mixed_shape_code083 :
    directData.mixedMaps[83]!.representative < 5 ∧
      directData.mixedMaps[83]!.signs.size = directData.mixedMaps[83]!.pairNumbers.size ∧
      directData.mixedMaps[83]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 83).dimension := by
  apply mixed_shape_of_queries directData 83 3 18
    mixed_representative_code083 (by decide)
  · rw [mixed_signs_code083]
    decide
  · rw [mixed_numbers_code083]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
