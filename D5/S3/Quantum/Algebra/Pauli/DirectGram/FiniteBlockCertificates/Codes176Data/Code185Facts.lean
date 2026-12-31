/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code185Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code185 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code185Facts.holo_dimension_code185
   digest: Exact holo_dimension_code185 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers185 : Array Nat := #[187, 1594, 1663, 1631, 1698, 1404, 1090, 1899, 2060]
def holoSigns185 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code185 :
    (directData.holoMaps[185]!.representative,
      directData.holoMaps[185]!.pairNumbers,
      directData.holoMaps[185]!.signs) =
        (3,holoNumbers185,holoSigns185) := by
  exact projection_of_list_query directData.holoMaps 185
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers185,holoSigns185) (by decide +kernel)

theorem holo_representative_code185 : directData.holoMaps[185]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers185 holoSigns185 holo_map_data_code185

theorem holo_numbers_code185 : directData.holoMaps[185]!.pairNumbers = holoNumbers185 :=
  map_numbers_of_tuple _ 3 holoNumbers185 holoSigns185 holo_map_data_code185

theorem holo_signs_code185 : directData.holoMaps[185]!.signs = holoSigns185 :=
  map_signs_of_tuple _ 3 holoNumbers185 holoSigns185 holo_map_data_code185

theorem holo_dimension_code185 :
    ((holoCoordinates directData).gram 185).dimension = 9 :=
  holo_dimension_of_queries directData 185 3 9
    holo_representative_code185 holo_gram_dimension003

theorem holo_shape_code185 :
    directData.holoMaps[185]!.representative < 5 ∧
      directData.holoMaps[185]!.signs.size = directData.holoMaps[185]!.pairNumbers.size ∧
      directData.holoMaps[185]!.pairNumbers.size =
        ((holoCoordinates directData).gram 185).dimension := by
  apply holo_shape_of_queries directData 185 3 9
    holo_representative_code185 (by decide)
  · rw [holo_signs_code185]
    decide
  · rw [holo_numbers_code185]
    decide
  · exact holo_gram_dimension003

def mixedNumbers185 : Array Nat := #[190, 2059, 2191, 2127, 2259, 1729, 1261, 3181, 3313, 3249, 3381, 3754, 3703, 3643, 2679, 3141, 3999, 4461]
def mixedSigns185 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code185 :
    (directData.mixedMaps[185]!.representative,
      directData.mixedMaps[185]!.pairNumbers,
      directData.mixedMaps[185]!.signs) =
        (3,mixedNumbers185,mixedSigns185) := by
  exact projection_of_list_query directData.mixedMaps 185
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers185,mixedSigns185) (by decide +kernel)

theorem mixed_representative_code185 : directData.mixedMaps[185]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers185 mixedSigns185 mixed_map_data_code185

theorem mixed_numbers_code185 : directData.mixedMaps[185]!.pairNumbers = mixedNumbers185 :=
  map_numbers_of_tuple _ 3 mixedNumbers185 mixedSigns185 mixed_map_data_code185

theorem mixed_signs_code185 : directData.mixedMaps[185]!.signs = mixedSigns185 :=
  map_signs_of_tuple _ 3 mixedNumbers185 mixedSigns185 mixed_map_data_code185

theorem mixed_dimension_code185 :
    ((mixedCoordinates directData).gram 185).dimension = 18 :=
  mixed_dimension_of_queries directData 185 3 18
    mixed_representative_code185 mixed_gram_dimension003

theorem mixed_shape_code185 :
    directData.mixedMaps[185]!.representative < 5 ∧
      directData.mixedMaps[185]!.signs.size = directData.mixedMaps[185]!.pairNumbers.size ∧
      directData.mixedMaps[185]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 185).dimension := by
  apply mixed_shape_of_queries directData 185 3 18
    mixed_representative_code185 (by decide)
  · rw [mixed_signs_code185]
    decide
  · rw [mixed_numbers_code185]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
