/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code032Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code032 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code032Facts.holo_dimension_code032
   digest: Exact holo_dimension_code032 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers032 : Array Nat := #[30, 97, 163, 228, 292, 535, 762, 1822, 2077, 2232, 959, 1010, 1060, 1109, 1157, 1204, 1250, 2003, 2188, 2273]
def holoSigns032 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code032 :
    (directData.holoMaps[32]!.representative,
      directData.holoMaps[32]!.pairNumbers,
      directData.holoMaps[32]!.signs) =
        (1,holoNumbers032,holoSigns032) := by
  exact projection_of_list_query directData.holoMaps 32
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers032,holoSigns032) (by decide +kernel)

theorem holo_representative_code032 : directData.holoMaps[32]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers032 holoSigns032 holo_map_data_code032

theorem holo_numbers_code032 : directData.holoMaps[32]!.pairNumbers = holoNumbers032 :=
  map_numbers_of_tuple _ 1 holoNumbers032 holoSigns032 holo_map_data_code032

theorem holo_signs_code032 : directData.holoMaps[32]!.signs = holoSigns032 :=
  map_signs_of_tuple _ 1 holoNumbers032 holoSigns032 holo_map_data_code032

theorem holo_dimension_code032 :
    ((holoCoordinates directData).gram 32).dimension = 20 :=
  holo_dimension_of_queries directData 32 1 20
    holo_representative_code032 holo_gram_dimension001

theorem holo_shape_code032 :
    directData.holoMaps[32]!.representative < 5 ∧
      directData.holoMaps[32]!.signs.size = directData.holoMaps[32]!.pairNumbers.size ∧
      directData.holoMaps[32]!.pairNumbers.size =
        ((holoCoordinates directData).gram 32).dimension := by
  apply holo_shape_of_queries directData 32 1 20
    holo_representative_code032 (by decide)
  · rw [holo_signs_code032]
    decide
  · rw [holo_numbers_code032]
    decide
  · exact holo_gram_dimension001

def mixedNumbers032 : Array Nat := #[30, 98, 166, 234, 302, 571, 840, 2525, 3205, 3885, 2010, 2078, 2146, 2214, 2282, 2353, 2424, 3119, 3799, 4479, 1557, 1625, 1693, 1761, 1829, 1897, 1965, 3059, 3739, 4419, 1095, 1163, 1231, 1299, 1367, 1435, 1503, 2993, 3673, 4353]
def mixedSigns032 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code032 :
    (directData.mixedMaps[32]!.representative,
      directData.mixedMaps[32]!.pairNumbers,
      directData.mixedMaps[32]!.signs) =
        (1,mixedNumbers032,mixedSigns032) := by
  exact projection_of_list_query directData.mixedMaps 32
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers032,mixedSigns032) (by decide +kernel)

theorem mixed_representative_code032 : directData.mixedMaps[32]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers032 mixedSigns032 mixed_map_data_code032

theorem mixed_numbers_code032 : directData.mixedMaps[32]!.pairNumbers = mixedNumbers032 :=
  map_numbers_of_tuple _ 1 mixedNumbers032 mixedSigns032 mixed_map_data_code032

theorem mixed_signs_code032 : directData.mixedMaps[32]!.signs = mixedSigns032 :=
  map_signs_of_tuple _ 1 mixedNumbers032 mixedSigns032 mixed_map_data_code032

theorem mixed_dimension_code032 :
    ((mixedCoordinates directData).gram 32).dimension = 40 :=
  mixed_dimension_of_queries directData 32 1 40
    mixed_representative_code032 mixed_gram_dimension001

theorem mixed_shape_code032 :
    directData.mixedMaps[32]!.representative < 5 ∧
      directData.mixedMaps[32]!.signs.size = directData.mixedMaps[32]!.pairNumbers.size ∧
      directData.mixedMaps[32]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 32).dimension := by
  apply mixed_shape_of_queries directData 32 1 40
    mixed_representative_code032 (by decide)
  · rw [mixed_signs_code032]
    decide
  · rw [mixed_numbers_code032]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
