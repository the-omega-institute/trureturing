/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code189Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code189 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code189Facts.holo_dimension_code189
   digest: Exact holo_dimension_code189 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers189 : Array Nat := #[437, 1667, 1732]
def holoSigns189 : Array Int := #[1, 1, 1]

theorem holo_map_data_code189 :
    (directData.holoMaps[189]!.representative,
      directData.holoMaps[189]!.pairNumbers,
      directData.holoMaps[189]!.signs) =
        (4,holoNumbers189,holoSigns189) := by
  exact projection_of_list_query directData.holoMaps 189
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers189,holoSigns189) (by decide +kernel)

theorem holo_representative_code189 : directData.holoMaps[189]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers189 holoSigns189 holo_map_data_code189

theorem holo_numbers_code189 : directData.holoMaps[189]!.pairNumbers = holoNumbers189 :=
  map_numbers_of_tuple _ 4 holoNumbers189 holoSigns189 holo_map_data_code189

theorem holo_signs_code189 : directData.holoMaps[189]!.signs = holoSigns189 :=
  map_signs_of_tuple _ 4 holoNumbers189 holoSigns189 holo_map_data_code189

theorem holo_dimension_code189 :
    ((holoCoordinates directData).gram 189).dimension = 3 :=
  holo_dimension_of_queries directData 189 4 3
    holo_representative_code189 holo_gram_dimension004

theorem holo_shape_code189 :
    directData.holoMaps[189]!.representative < 5 ∧
      directData.holoMaps[189]!.signs.size = directData.holoMaps[189]!.pairNumbers.size ∧
      directData.holoMaps[189]!.pairNumbers.size =
        ((holoCoordinates directData).gram 189).dimension := by
  apply holo_shape_of_queries directData 189 4 3
    holo_representative_code189 (by decide)
  · rw [holo_signs_code189]
    decide
  · rw [holo_numbers_code189]
    decide
  · exact holo_gram_dimension004

def mixedNumbers189 : Array Nat := #[458, 2195, 2327, 3317, 3449, 3758]
def mixedSigns189 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code189 :
    (directData.mixedMaps[189]!.representative,
      directData.mixedMaps[189]!.pairNumbers,
      directData.mixedMaps[189]!.signs) =
        (4,mixedNumbers189,mixedSigns189) := by
  exact projection_of_list_query directData.mixedMaps 189
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers189,mixedSigns189) (by decide +kernel)

theorem mixed_representative_code189 : directData.mixedMaps[189]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers189 mixedSigns189 mixed_map_data_code189

theorem mixed_numbers_code189 : directData.mixedMaps[189]!.pairNumbers = mixedNumbers189 :=
  map_numbers_of_tuple _ 4 mixedNumbers189 mixedSigns189 mixed_map_data_code189

theorem mixed_signs_code189 : directData.mixedMaps[189]!.signs = mixedSigns189 :=
  map_signs_of_tuple _ 4 mixedNumbers189 mixedSigns189 mixed_map_data_code189

theorem mixed_dimension_code189 :
    ((mixedCoordinates directData).gram 189).dimension = 6 :=
  mixed_dimension_of_queries directData 189 4 6
    mixed_representative_code189 mixed_gram_dimension004

theorem mixed_shape_code189 :
    directData.mixedMaps[189]!.representative < 5 ∧
      directData.mixedMaps[189]!.signs.size = directData.mixedMaps[189]!.pairNumbers.size ∧
      directData.mixedMaps[189]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 189).dimension := by
  apply mixed_shape_of_queries directData 189 4 6
    mixed_representative_code189 (by decide)
  · rw [mixed_signs_code189]
    decide
  · rw [mixed_numbers_code189]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
