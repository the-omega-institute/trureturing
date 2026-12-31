/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code129Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code129 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code129Facts.holo_dimension_code129
   digest: Exact holo_dimension_code129 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers129 : Array Nat := #[40, 232, 482, 713, 928, 1127, 1436, 1696, 169, 105, 2081, 2132, 2116, 2099]
def holoSigns129 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code129 :
    (directData.holoMaps[129]!.representative,
      directData.holoMaps[129]!.pairNumbers,
      directData.holoMaps[129]!.signs) =
        (2,holoNumbers129,holoSigns129) := by
  exact projection_of_list_query directData.holoMaps 129
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers129,holoSigns129) (by decide +kernel)

theorem holo_representative_code129 : directData.holoMaps[129]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers129 holoSigns129 holo_map_data_code129

theorem holo_numbers_code129 : directData.holoMaps[129]!.pairNumbers = holoNumbers129 :=
  map_numbers_of_tuple _ 2 holoNumbers129 holoSigns129 holo_map_data_code129

theorem holo_signs_code129 : directData.holoMaps[129]!.signs = holoSigns129 :=
  map_signs_of_tuple _ 2 holoNumbers129 holoSigns129 holo_map_data_code129

theorem holo_dimension_code129 :
    ((holoCoordinates directData).gram 129).dimension = 14 :=
  holo_dimension_of_queries directData 129 2 14
    holo_representative_code129 holo_gram_dimension002

theorem holo_shape_code129 :
    directData.holoMaps[129]!.representative < 5 ∧
      directData.holoMaps[129]!.signs.size = directData.holoMaps[129]!.pairNumbers.size ∧
      directData.holoMaps[129]!.pairNumbers.size =
        ((holoCoordinates directData).gram 129).dimension := by
  apply holo_shape_of_queries directData 129 2 14
    holo_representative_code129 (by decide)
  · rw [holo_signs_code129]
    decide
  · rw [holo_numbers_code129]
    decide
  · exact holo_gram_dimension002

def mixedNumbers129 : Array Nat := #[40, 238, 510, 779, 1048, 1317, 1787, 2257, 172, 106, 2482, 2754, 2825, 2896, 2967, 3041, 3115, 2680, 2614, 2548, 3209, 3407, 3341, 3275, 3869, 4067, 4001, 3935]
def mixedSigns129 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code129 :
    (directData.mixedMaps[129]!.representative,
      directData.mixedMaps[129]!.pairNumbers,
      directData.mixedMaps[129]!.signs) =
        (2,mixedNumbers129,mixedSigns129) := by
  exact projection_of_list_query directData.mixedMaps 129
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers129,mixedSigns129) (by decide +kernel)

theorem mixed_representative_code129 : directData.mixedMaps[129]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers129 mixedSigns129 mixed_map_data_code129

theorem mixed_numbers_code129 : directData.mixedMaps[129]!.pairNumbers = mixedNumbers129 :=
  map_numbers_of_tuple _ 2 mixedNumbers129 mixedSigns129 mixed_map_data_code129

theorem mixed_signs_code129 : directData.mixedMaps[129]!.signs = mixedSigns129 :=
  map_signs_of_tuple _ 2 mixedNumbers129 mixedSigns129 mixed_map_data_code129

theorem mixed_dimension_code129 :
    ((mixedCoordinates directData).gram 129).dimension = 28 :=
  mixed_dimension_of_queries directData 129 2 28
    mixed_representative_code129 mixed_gram_dimension002

theorem mixed_shape_code129 :
    directData.mixedMaps[129]!.representative < 5 ∧
      directData.mixedMaps[129]!.signs.size = directData.mixedMaps[129]!.pairNumbers.size ∧
      directData.mixedMaps[129]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 129).dimension := by
  apply mixed_shape_of_queries directData 129 2 28
    mixed_representative_code129 (by decide)
  · rw [mixed_signs_code129]
    decide
  · rw [mixed_numbers_code129]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
