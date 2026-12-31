/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code050Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code050 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code050Facts.holo_dimension_code050
   digest: Exact holo_dimension_code050 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers050 : Array Nat := #[65, 1322, 1366, 1409, 1451, 1492, 1532, 1571, 1002, 1609, 2027, 1831, 2055, 2014]
def holoSigns050 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code050 :
    (directData.holoMaps[50]!.representative,
      directData.holoMaps[50]!.pairNumbers,
      directData.holoMaps[50]!.signs) =
        (2,holoNumbers050,holoSigns050) := by
  exact projection_of_list_query directData.holoMaps 50
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers050,holoSigns050) (by decide +kernel)

theorem holo_representative_code050 : directData.holoMaps[50]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers050 holoSigns050 holo_map_data_code050

theorem holo_numbers_code050 : directData.holoMaps[50]!.pairNumbers = holoNumbers050 :=
  map_numbers_of_tuple _ 2 holoNumbers050 holoSigns050 holo_map_data_code050

theorem holo_signs_code050 : directData.holoMaps[50]!.signs = holoSigns050 :=
  map_signs_of_tuple _ 2 holoNumbers050 holoSigns050 holo_map_data_code050

theorem holo_dimension_code050 :
    ((holoCoordinates directData).gram 50).dimension = 14 :=
  holo_dimension_of_queries directData 50 2 14
    holo_representative_code050 holo_gram_dimension002

theorem holo_shape_code050 :
    directData.holoMaps[50]!.representative < 5 ∧
      directData.holoMaps[50]!.signs.size = directData.holoMaps[50]!.pairNumbers.size ∧
      directData.holoMaps[50]!.pairNumbers.size =
        ((holoCoordinates directData).gram 50).dimension := by
  apply holo_shape_of_queries directData 50 2 14
    holo_representative_code050 (by decide)
  · rw [holo_signs_code050]
    decide
  · rw [holo_numbers_code050]
    decide
  · exact holo_gram_dimension002

def mixedNumbers050 : Array Nat := #[65, 1598, 1666, 1734, 1802, 1870, 1938, 2006, 1138, 2074, 3842, 3910, 3978, 4046, 4114, 4182, 4250, 4355, 4318, 4438, 3194, 3722, 3664, 3796, 2534, 3062, 3004, 3136]
def mixedSigns050 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code050 :
    (directData.mixedMaps[50]!.representative,
      directData.mixedMaps[50]!.pairNumbers,
      directData.mixedMaps[50]!.signs) =
        (2,mixedNumbers050,mixedSigns050) := by
  exact projection_of_list_query directData.mixedMaps 50
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers050,mixedSigns050) (by decide +kernel)

theorem mixed_representative_code050 : directData.mixedMaps[50]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers050 mixedSigns050 mixed_map_data_code050

theorem mixed_numbers_code050 : directData.mixedMaps[50]!.pairNumbers = mixedNumbers050 :=
  map_numbers_of_tuple _ 2 mixedNumbers050 mixedSigns050 mixed_map_data_code050

theorem mixed_signs_code050 : directData.mixedMaps[50]!.signs = mixedSigns050 :=
  map_signs_of_tuple _ 2 mixedNumbers050 mixedSigns050 mixed_map_data_code050

theorem mixed_dimension_code050 :
    ((mixedCoordinates directData).gram 50).dimension = 28 :=
  mixed_dimension_of_queries directData 50 2 28
    mixed_representative_code050 mixed_gram_dimension002

theorem mixed_shape_code050 :
    directData.mixedMaps[50]!.representative < 5 ∧
      directData.mixedMaps[50]!.signs.size = directData.mixedMaps[50]!.pairNumbers.size ∧
      directData.mixedMaps[50]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 50).dimension := by
  apply mixed_shape_of_queries directData 50 2 28
    mixed_representative_code050 (by decide)
  · rw [mixed_signs_code050]
    decide
  · rw [mixed_numbers_code050]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
