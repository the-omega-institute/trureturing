/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code184Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code184 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code184Facts.holo_dimension_code184
   digest: Exact holo_dimension_code184 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers184 : Array Nat := #[197, 1604, 1673, 1641, 1708, 1414, 1100, 2050, 1889]
def holoSigns184 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code184 :
    (directData.holoMaps[184]!.representative,
      directData.holoMaps[184]!.pairNumbers,
      directData.holoMaps[184]!.signs) =
        (3,holoNumbers184,holoSigns184) := by
  exact projection_of_list_query directData.holoMaps 184
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers184,holoSigns184) (by decide +kernel)

theorem holo_representative_code184 : directData.holoMaps[184]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers184 holoSigns184 holo_map_data_code184

theorem holo_numbers_code184 : directData.holoMaps[184]!.pairNumbers = holoNumbers184 :=
  map_numbers_of_tuple _ 3 holoNumbers184 holoSigns184 holo_map_data_code184

theorem holo_signs_code184 : directData.holoMaps[184]!.signs = holoSigns184 :=
  map_signs_of_tuple _ 3 holoNumbers184 holoSigns184 holo_map_data_code184

theorem holo_dimension_code184 :
    ((holoCoordinates directData).gram 184).dimension = 9 :=
  holo_dimension_of_queries directData 184 3 9
    holo_representative_code184 holo_gram_dimension003

theorem holo_shape_code184 :
    directData.holoMaps[184]!.representative < 5 ∧
      directData.holoMaps[184]!.signs.size = directData.holoMaps[184]!.pairNumbers.size ∧
      directData.holoMaps[184]!.pairNumbers.size =
        ((holoCoordinates directData).gram 184).dimension := by
  apply holo_shape_of_queries directData 184 3 9
    holo_representative_code184 (by decide)
  · rw [holo_signs_code184]
    decide
  · rw [holo_numbers_code184]
    decide
  · exact holo_gram_dimension003

def mixedNumbers184 : Array Nat := #[200, 2069, 2201, 2137, 2269, 1739, 1271, 3851, 3983, 3919, 4051, 4424, 4373, 4313, 3329, 3791, 2669, 3131]
def mixedSigns184 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code184 :
    (directData.mixedMaps[184]!.representative,
      directData.mixedMaps[184]!.pairNumbers,
      directData.mixedMaps[184]!.signs) =
        (3,mixedNumbers184,mixedSigns184) := by
  exact projection_of_list_query directData.mixedMaps 184
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers184,mixedSigns184) (by decide +kernel)

theorem mixed_representative_code184 : directData.mixedMaps[184]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers184 mixedSigns184 mixed_map_data_code184

theorem mixed_numbers_code184 : directData.mixedMaps[184]!.pairNumbers = mixedNumbers184 :=
  map_numbers_of_tuple _ 3 mixedNumbers184 mixedSigns184 mixed_map_data_code184

theorem mixed_signs_code184 : directData.mixedMaps[184]!.signs = mixedSigns184 :=
  map_signs_of_tuple _ 3 mixedNumbers184 mixedSigns184 mixed_map_data_code184

theorem mixed_dimension_code184 :
    ((mixedCoordinates directData).gram 184).dimension = 18 :=
  mixed_dimension_of_queries directData 184 3 18
    mixed_representative_code184 mixed_gram_dimension003

theorem mixed_shape_code184 :
    directData.mixedMaps[184]!.representative < 5 ∧
      directData.mixedMaps[184]!.signs.size = directData.mixedMaps[184]!.pairNumbers.size ∧
      directData.mixedMaps[184]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 184).dimension := by
  apply mixed_shape_of_queries directData 184 3 18
    mixed_representative_code184 (by decide)
  · rw [mixed_signs_code184]
    decide
  · rw [mixed_numbers_code184]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
