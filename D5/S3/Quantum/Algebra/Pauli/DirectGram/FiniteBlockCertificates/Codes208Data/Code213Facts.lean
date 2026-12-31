/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code213Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code213 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code213Facts.holo_dimension_code213
   digest: Exact holo_dimension_code213 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers213 : Array Nat := #[247, 550, 718, 663, 607, 494, 936, 1922, 1971]
def holoSigns213 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code213 :
    (directData.holoMaps[213]!.representative,
      directData.holoMaps[213]!.pairNumbers,
      directData.holoMaps[213]!.signs) =
        (3,holoNumbers213,holoSigns213) := by
  exact projection_of_list_query directData.holoMaps 213
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers213,holoSigns213) (by decide +kernel)

theorem holo_representative_code213 : directData.holoMaps[213]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers213 holoSigns213 holo_map_data_code213

theorem holo_numbers_code213 : directData.holoMaps[213]!.pairNumbers = holoNumbers213 :=
  map_numbers_of_tuple _ 3 holoNumbers213 holoSigns213 holo_map_data_code213

theorem holo_signs_code213 : directData.holoMaps[213]!.signs = holoSigns213 :=
  map_signs_of_tuple _ 3 holoNumbers213 holoSigns213 holo_map_data_code213

theorem holo_dimension_code213 :
    ((holoCoordinates directData).gram 213).dimension = 9 :=
  holo_dimension_of_queries directData 213 3 9
    holo_representative_code213 holo_gram_dimension003

theorem holo_shape_code213 :
    directData.holoMaps[213]!.representative < 5 ∧
      directData.holoMaps[213]!.signs.size = directData.holoMaps[213]!.pairNumbers.size ∧
      directData.holoMaps[213]!.pairNumbers.size =
        ((holoCoordinates directData).gram 213).dimension := by
  apply holo_shape_of_queries directData 213 3 9
    holo_representative_code213 (by decide)
  · rw [holo_signs_code213]
    decide
  · rw [holo_numbers_code213]
    decide
  · exact holo_gram_dimension003

def mixedNumbers213 : Array Nat := #[253, 586, 784, 718, 652, 522, 1056, 3160, 3358, 3292, 3226, 3487, 3432, 3558, 2742, 2874, 4062, 4194]
def mixedSigns213 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code213 :
    (directData.mixedMaps[213]!.representative,
      directData.mixedMaps[213]!.pairNumbers,
      directData.mixedMaps[213]!.signs) =
        (3,mixedNumbers213,mixedSigns213) := by
  exact projection_of_list_query directData.mixedMaps 213
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers213,mixedSigns213) (by decide +kernel)

theorem mixed_representative_code213 : directData.mixedMaps[213]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers213 mixedSigns213 mixed_map_data_code213

theorem mixed_numbers_code213 : directData.mixedMaps[213]!.pairNumbers = mixedNumbers213 :=
  map_numbers_of_tuple _ 3 mixedNumbers213 mixedSigns213 mixed_map_data_code213

theorem mixed_signs_code213 : directData.mixedMaps[213]!.signs = mixedSigns213 :=
  map_signs_of_tuple _ 3 mixedNumbers213 mixedSigns213 mixed_map_data_code213

theorem mixed_dimension_code213 :
    ((mixedCoordinates directData).gram 213).dimension = 18 :=
  mixed_dimension_of_queries directData 213 3 18
    mixed_representative_code213 mixed_gram_dimension003

theorem mixed_shape_code213 :
    directData.mixedMaps[213]!.representative < 5 ∧
      directData.mixedMaps[213]!.signs.size = directData.mixedMaps[213]!.pairNumbers.size ∧
      directData.mixedMaps[213]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 213).dimension := by
  apply mixed_shape_of_queries directData 213 3 18
    mixed_representative_code213 (by decide)
  · rw [mixed_signs_code213]
    decide
  · rw [mixed_numbers_code213]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
