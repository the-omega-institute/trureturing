/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code232Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code232 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code232Facts.holo_dimension_code232
   digest: Exact holo_dimension_code232 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers232 : Array Nat := #[167, 758, 863, 813, 916, 649, 416, 1246, 1064]
def holoSigns232 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code232 :
    (directData.holoMaps[232]!.representative,
      directData.holoMaps[232]!.pairNumbers,
      directData.holoMaps[232]!.signs) =
        (3,holoNumbers232,holoSigns232) := by
  exact projection_of_list_query directData.holoMaps 232
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers232,holoSigns232) (by decide +kernel)

theorem holo_representative_code232 : directData.holoMaps[232]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers232 holoSigns232 holo_map_data_code232

theorem holo_numbers_code232 : directData.holoMaps[232]!.pairNumbers = holoNumbers232 :=
  map_numbers_of_tuple _ 3 holoNumbers232 holoSigns232 holo_map_data_code232

theorem holo_signs_code232 : directData.holoMaps[232]!.signs = holoSigns232 :=
  map_signs_of_tuple _ 3 holoNumbers232 holoSigns232 holo_map_data_code232

theorem holo_dimension_code232 :
    ((holoCoordinates directData).gram 232).dimension = 9 :=
  holo_dimension_of_queries directData 232 3 9
    holo_representative_code232 holo_gram_dimension003

theorem holo_shape_code232 :
    directData.holoMaps[232]!.representative < 5 ∧
      directData.holoMaps[232]!.signs.size = directData.holoMaps[232]!.pairNumbers.size ∧
      directData.holoMaps[232]!.pairNumbers.size =
        ((holoCoordinates directData).gram 232).dimension := by
  apply holo_shape_of_queries directData 232 3 9
    holo_representative_code232 (by decide)
  · rw [holo_signs_code232]
    decide
  · rw [holo_numbers_code232]
    decide
  · exact holo_gram_dimension003

def mixedNumbers232 : Array Nat := #[170, 836, 968, 904, 1036, 704, 437, 2024, 2156, 2092, 2224, 2414, 2351, 2288, 1697, 1961, 1235, 1499]
def mixedSigns232 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code232 :
    (directData.mixedMaps[232]!.representative,
      directData.mixedMaps[232]!.pairNumbers,
      directData.mixedMaps[232]!.signs) =
        (3,mixedNumbers232,mixedSigns232) := by
  exact projection_of_list_query directData.mixedMaps 232
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers232,mixedSigns232) (by decide +kernel)

theorem mixed_representative_code232 : directData.mixedMaps[232]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers232 mixedSigns232 mixed_map_data_code232

theorem mixed_numbers_code232 : directData.mixedMaps[232]!.pairNumbers = mixedNumbers232 :=
  map_numbers_of_tuple _ 3 mixedNumbers232 mixedSigns232 mixed_map_data_code232

theorem mixed_signs_code232 : directData.mixedMaps[232]!.signs = mixedSigns232 :=
  map_signs_of_tuple _ 3 mixedNumbers232 mixedSigns232 mixed_map_data_code232

theorem mixed_dimension_code232 :
    ((mixedCoordinates directData).gram 232).dimension = 18 :=
  mixed_dimension_of_queries directData 232 3 18
    mixed_representative_code232 mixed_gram_dimension003

theorem mixed_shape_code232 :
    directData.mixedMaps[232]!.representative < 5 ∧
      directData.mixedMaps[232]!.signs.size = directData.mixedMaps[232]!.pairNumbers.size ∧
      directData.mixedMaps[232]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 232).dimension := by
  apply mixed_shape_of_queries directData 232 3 18
    mixed_representative_code232 (by decide)
  · rw [mixed_signs_code232]
    decide
  · rw [mixed_numbers_code232]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
