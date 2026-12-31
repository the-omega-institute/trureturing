/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code234Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code234 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code234Facts.holo_dimension_code234
   digest: Exact holo_dimension_code234 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers234 : Array Nat := #[160, 751, 856, 806, 909, 642, 409, 1071, 1253]
def holoSigns234 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code234 :
    (directData.holoMaps[234]!.representative,
      directData.holoMaps[234]!.pairNumbers,
      directData.holoMaps[234]!.signs) =
        (3,holoNumbers234,holoSigns234) := by
  exact projection_of_list_query directData.holoMaps 234
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers234,holoSigns234) (by decide +kernel)

theorem holo_representative_code234 : directData.holoMaps[234]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers234 holoSigns234 holo_map_data_code234

theorem holo_numbers_code234 : directData.holoMaps[234]!.pairNumbers = holoNumbers234 :=
  map_numbers_of_tuple _ 3 holoNumbers234 holoSigns234 holo_map_data_code234

theorem holo_signs_code234 : directData.holoMaps[234]!.signs = holoSigns234 :=
  map_signs_of_tuple _ 3 holoNumbers234 holoSigns234 holo_map_data_code234

theorem holo_dimension_code234 :
    ((holoCoordinates directData).gram 234).dimension = 9 :=
  holo_dimension_of_queries directData 234 3 9
    holo_representative_code234 holo_gram_dimension003

theorem holo_shape_code234 :
    directData.holoMaps[234]!.representative < 5 ∧
      directData.holoMaps[234]!.signs.size = directData.holoMaps[234]!.pairNumbers.size ∧
      directData.holoMaps[234]!.pairNumbers.size =
        ((holoCoordinates directData).gram 234).dimension := by
  apply holo_shape_of_queries directData 234 3 9
    holo_representative_code234 (by decide)
  · rw [holo_signs_code234]
    decide
  · rw [holo_numbers_code234]
    decide
  · exact holo_gram_dimension003

def mixedNumbers234 : Array Nat := #[163, 829, 961, 897, 1029, 697, 430, 1555, 1687, 1623, 1755, 1945, 1882, 1819, 1242, 1506, 2166, 2430]
def mixedSigns234 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code234 :
    (directData.mixedMaps[234]!.representative,
      directData.mixedMaps[234]!.pairNumbers,
      directData.mixedMaps[234]!.signs) =
        (3,mixedNumbers234,mixedSigns234) := by
  exact projection_of_list_query directData.mixedMaps 234
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers234,mixedSigns234) (by decide +kernel)

theorem mixed_representative_code234 : directData.mixedMaps[234]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers234 mixedSigns234 mixed_map_data_code234

theorem mixed_numbers_code234 : directData.mixedMaps[234]!.pairNumbers = mixedNumbers234 :=
  map_numbers_of_tuple _ 3 mixedNumbers234 mixedSigns234 mixed_map_data_code234

theorem mixed_signs_code234 : directData.mixedMaps[234]!.signs = mixedSigns234 :=
  map_signs_of_tuple _ 3 mixedNumbers234 mixedSigns234 mixed_map_data_code234

theorem mixed_dimension_code234 :
    ((mixedCoordinates directData).gram 234).dimension = 18 :=
  mixed_dimension_of_queries directData 234 3 18
    mixed_representative_code234 mixed_gram_dimension003

theorem mixed_shape_code234 :
    directData.mixedMaps[234]!.representative < 5 ∧
      directData.mixedMaps[234]!.signs.size = directData.mixedMaps[234]!.pairNumbers.size ∧
      directData.mixedMaps[234]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 234).dimension := by
  apply mixed_shape_of_queries directData 234 3 18
    mixed_representative_code234 (by decide)
  · rw [mixed_signs_code234]
    decide
  · rw [mixed_numbers_code234]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
