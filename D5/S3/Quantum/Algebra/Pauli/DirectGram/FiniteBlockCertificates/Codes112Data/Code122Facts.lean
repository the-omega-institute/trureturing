/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code122Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code122 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code122Facts.holo_dimension_code122
   digest: Exact holo_dimension_code122 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers122 : Array Nat := #[845, 1371, 1566]
def holoSigns122 : Array Int := #[1, 1, 1]

theorem holo_map_data_code122 :
    (directData.holoMaps[122]!.representative,
      directData.holoMaps[122]!.pairNumbers,
      directData.holoMaps[122]!.signs) =
        (4,holoNumbers122,holoSigns122) := by
  exact projection_of_list_query directData.holoMaps 122
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers122,holoSigns122) (by decide +kernel)

theorem holo_representative_code122 : directData.holoMaps[122]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers122 holoSigns122 holo_map_data_code122

theorem holo_numbers_code122 : directData.holoMaps[122]!.pairNumbers = holoNumbers122 :=
  map_numbers_of_tuple _ 4 holoNumbers122 holoSigns122 holo_map_data_code122

theorem holo_signs_code122 : directData.holoMaps[122]!.signs = holoSigns122 :=
  map_signs_of_tuple _ 4 holoNumbers122 holoSigns122 holo_map_data_code122

theorem holo_dimension_code122 :
    ((holoCoordinates directData).gram 122).dimension = 3 :=
  holo_dimension_of_queries directData 122 4 3
    holo_representative_code122 holo_gram_dimension004

theorem holo_shape_code122 :
    directData.holoMaps[122]!.representative < 5 ∧
      directData.holoMaps[122]!.signs.size = directData.holoMaps[122]!.pairNumbers.size ∧
      directData.holoMaps[122]!.pairNumbers.size =
        ((holoCoordinates directData).gram 122).dimension := by
  apply holo_shape_of_queries directData 122 4 3
    holo_representative_code122 (by decide)
  · rw [holo_signs_code122]
    decide
  · rw [holo_numbers_code122]
    decide
  · exact holo_gram_dimension004

def mixedNumbers122 : Array Nat := #[936, 1671, 2001, 3915, 4245, 4368]
def mixedSigns122 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code122 :
    (directData.mixedMaps[122]!.representative,
      directData.mixedMaps[122]!.pairNumbers,
      directData.mixedMaps[122]!.signs) =
        (4,mixedNumbers122,mixedSigns122) := by
  exact projection_of_list_query directData.mixedMaps 122
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers122,mixedSigns122) (by decide +kernel)

theorem mixed_representative_code122 : directData.mixedMaps[122]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers122 mixedSigns122 mixed_map_data_code122

theorem mixed_numbers_code122 : directData.mixedMaps[122]!.pairNumbers = mixedNumbers122 :=
  map_numbers_of_tuple _ 4 mixedNumbers122 mixedSigns122 mixed_map_data_code122

theorem mixed_signs_code122 : directData.mixedMaps[122]!.signs = mixedSigns122 :=
  map_signs_of_tuple _ 4 mixedNumbers122 mixedSigns122 mixed_map_data_code122

theorem mixed_dimension_code122 :
    ((mixedCoordinates directData).gram 122).dimension = 6 :=
  mixed_dimension_of_queries directData 122 4 6
    mixed_representative_code122 mixed_gram_dimension004

theorem mixed_shape_code122 :
    directData.mixedMaps[122]!.representative < 5 ∧
      directData.mixedMaps[122]!.signs.size = directData.mixedMaps[122]!.pairNumbers.size ∧
      directData.mixedMaps[122]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 122).dimension := by
  apply mixed_shape_of_queries directData 122 4 6
    mixed_representative_code122 (by decide)
  · rw [mixed_signs_code122]
    decide
  · rw [mixed_numbers_code122]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
