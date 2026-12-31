/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code172Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code172 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code172Facts.holo_dimension_code172
   digest: Exact holo_dimension_code172 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers172 : Array Nat := #[165, 290, 411, 353, 472, 651, 868, 1155, 1062]
def holoSigns172 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code172 :
    (directData.holoMaps[172]!.representative,
      directData.holoMaps[172]!.pairNumbers,
      directData.holoMaps[172]!.signs) =
        (3,holoNumbers172,holoSigns172) := by
  exact projection_of_list_query directData.holoMaps 172
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers172,holoSigns172) (by decide +kernel)

theorem holo_representative_code172 : directData.holoMaps[172]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers172 holoSigns172 holo_map_data_code172

theorem holo_numbers_code172 : directData.holoMaps[172]!.pairNumbers = holoNumbers172 :=
  map_numbers_of_tuple _ 3 holoNumbers172 holoSigns172 holo_map_data_code172

theorem holo_signs_code172 : directData.holoMaps[172]!.signs = holoSigns172 :=
  map_signs_of_tuple _ 3 holoNumbers172 holoSigns172 holo_map_data_code172

theorem holo_dimension_code172 :
    ((holoCoordinates directData).gram 172).dimension = 9 :=
  holo_dimension_of_queries directData 172 3 9
    holo_representative_code172 holo_gram_dimension003

theorem holo_shape_code172 :
    directData.holoMaps[172]!.representative < 5 ∧
      directData.holoMaps[172]!.signs.size = directData.holoMaps[172]!.pairNumbers.size ∧
      directData.holoMaps[172]!.pairNumbers.size =
        ((holoCoordinates directData).gram 172).dimension := by
  apply holo_shape_of_queries directData 172 3 9
    holo_representative_code172 (by decide)
  · rw [holo_signs_code172]
    decide
  · rw [holo_numbers_code172]
    decide
  · exact holo_gram_dimension003

def mixedNumbers172 : Array Nat := #[168, 300, 432, 368, 500, 706, 973, 2016, 2148, 2084, 2216, 2280, 2359, 2422, 1695, 1827, 1233, 1365]
def mixedSigns172 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code172 :
    (directData.mixedMaps[172]!.representative,
      directData.mixedMaps[172]!.pairNumbers,
      directData.mixedMaps[172]!.signs) =
        (3,mixedNumbers172,mixedSigns172) := by
  exact projection_of_list_query directData.mixedMaps 172
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers172,mixedSigns172) (by decide +kernel)

theorem mixed_representative_code172 : directData.mixedMaps[172]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers172 mixedSigns172 mixed_map_data_code172

theorem mixed_numbers_code172 : directData.mixedMaps[172]!.pairNumbers = mixedNumbers172 :=
  map_numbers_of_tuple _ 3 mixedNumbers172 mixedSigns172 mixed_map_data_code172

theorem mixed_signs_code172 : directData.mixedMaps[172]!.signs = mixedSigns172 :=
  map_signs_of_tuple _ 3 mixedNumbers172 mixedSigns172 mixed_map_data_code172

theorem mixed_dimension_code172 :
    ((mixedCoordinates directData).gram 172).dimension = 18 :=
  mixed_dimension_of_queries directData 172 3 18
    mixed_representative_code172 mixed_gram_dimension003

theorem mixed_shape_code172 :
    directData.mixedMaps[172]!.representative < 5 ∧
      directData.mixedMaps[172]!.signs.size = directData.mixedMaps[172]!.pairNumbers.size ∧
      directData.mixedMaps[172]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 172).dimension := by
  apply mixed_shape_of_queries directData 172 3 18
    mixed_representative_code172 (by decide)
  · rw [mixed_signs_code172]
    decide
  · rw [mixed_numbers_code172]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
