/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code181Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code181 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code181Facts.holo_dimension_code181
   digest: Exact holo_dimension_code181 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers181 : Array Nat := #[497, 1701, 1733]
def holoSigns181 : Array Int := #[1, 1, 1]

theorem holo_map_data_code181 :
    (directData.holoMaps[181]!.representative,
      directData.holoMaps[181]!.pairNumbers,
      directData.holoMaps[181]!.signs) =
        (4,holoNumbers181,holoSigns181) := by
  exact projection_of_list_query directData.holoMaps 181
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers181,holoSigns181) (by decide +kernel)

theorem holo_representative_code181 : directData.holoMaps[181]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers181 holoSigns181 holo_map_data_code181

theorem holo_numbers_code181 : directData.holoMaps[181]!.pairNumbers = holoNumbers181 :=
  map_numbers_of_tuple _ 4 holoNumbers181 holoSigns181 holo_map_data_code181

theorem holo_signs_code181 : directData.holoMaps[181]!.signs = holoSigns181 :=
  map_signs_of_tuple _ 4 holoNumbers181 holoSigns181 holo_map_data_code181

theorem holo_dimension_code181 :
    ((holoCoordinates directData).gram 181).dimension = 3 :=
  holo_dimension_of_queries directData 181 4 3
    holo_representative_code181 holo_gram_dimension004

theorem holo_shape_code181 :
    directData.holoMaps[181]!.representative < 5 ∧
      directData.holoMaps[181]!.signs.size = directData.holoMaps[181]!.pairNumbers.size ∧
      directData.holoMaps[181]!.pairNumbers.size =
        ((holoCoordinates directData).gram 181).dimension := by
  apply holo_shape_of_queries directData 181 4 3
    holo_representative_code181 (by decide)
  · rw [holo_signs_code181]
    decide
  · rw [holo_numbers_code181]
    decide
  · exact holo_gram_dimension004

def mixedNumbers181 : Array Nat := #[525, 2262, 2328, 3384, 3450, 3759]
def mixedSigns181 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code181 :
    (directData.mixedMaps[181]!.representative,
      directData.mixedMaps[181]!.pairNumbers,
      directData.mixedMaps[181]!.signs) =
        (4,mixedNumbers181,mixedSigns181) := by
  exact projection_of_list_query directData.mixedMaps 181
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers181,mixedSigns181) (by decide +kernel)

theorem mixed_representative_code181 : directData.mixedMaps[181]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers181 mixedSigns181 mixed_map_data_code181

theorem mixed_numbers_code181 : directData.mixedMaps[181]!.pairNumbers = mixedNumbers181 :=
  map_numbers_of_tuple _ 4 mixedNumbers181 mixedSigns181 mixed_map_data_code181

theorem mixed_signs_code181 : directData.mixedMaps[181]!.signs = mixedSigns181 :=
  map_signs_of_tuple _ 4 mixedNumbers181 mixedSigns181 mixed_map_data_code181

theorem mixed_dimension_code181 :
    ((mixedCoordinates directData).gram 181).dimension = 6 :=
  mixed_dimension_of_queries directData 181 4 6
    mixed_representative_code181 mixed_gram_dimension004

theorem mixed_shape_code181 :
    directData.mixedMaps[181]!.representative < 5 ∧
      directData.mixedMaps[181]!.signs.size = directData.mixedMaps[181]!.pairNumbers.size ∧
      directData.mixedMaps[181]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 181).dimension := by
  apply mixed_shape_of_queries directData 181 4 6
    mixed_representative_code181 (by decide)
  · rw [mixed_signs_code181]
    decide
  · rw [mixed_numbers_code181]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
