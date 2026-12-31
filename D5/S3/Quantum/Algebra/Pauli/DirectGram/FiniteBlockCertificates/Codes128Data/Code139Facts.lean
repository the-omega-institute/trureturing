/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code139Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code139 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code139Facts.holo_dimension_code139
   digest: Exact holo_dimension_code139 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers139 : Array Nat := #[175, 975, 1072, 1026, 1121, 1396, 1661, 2122, 2192]
def holoSigns139 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code139 :
    (directData.holoMaps[139]!.representative,
      directData.holoMaps[139]!.pairNumbers,
      directData.holoMaps[139]!.signs) =
        (3,holoNumbers139,holoSigns139) := by
  exact projection_of_list_query directData.holoMaps 139
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers139,holoSigns139) (by decide +kernel)

theorem holo_representative_code139 : directData.holoMaps[139]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers139 holoSigns139 holo_map_data_code139

theorem holo_numbers_code139 : directData.holoMaps[139]!.pairNumbers = holoNumbers139 :=
  map_numbers_of_tuple _ 3 holoNumbers139 holoSigns139 holo_map_data_code139

theorem holo_signs_code139 : directData.holoMaps[139]!.signs = holoSigns139 :=
  map_signs_of_tuple _ 3 holoNumbers139 holoSigns139 holo_map_data_code139

theorem holo_dimension_code139 :
    ((holoCoordinates directData).gram 139).dimension = 9 :=
  holo_dimension_of_queries directData 139 3 9
    holo_representative_code139 holo_gram_dimension003

theorem holo_shape_code139 :
    directData.holoMaps[139]!.representative < 5 ∧
      directData.holoMaps[139]!.signs.size = directData.holoMaps[139]!.pairNumbers.size ∧
      directData.holoMaps[139]!.pairNumbers.size =
        ((holoCoordinates directData).gram 139).dimension := by
  apply holo_shape_of_queries directData 139 3 9
    holo_representative_code139 (by decide)
  · rw [holo_signs_code139]
    decide
  · rw [holo_numbers_code139]
    decide
  · exact holo_gram_dimension003

def mixedNumbers139 : Array Nat := #[178, 1111, 1243, 1179, 1311, 1721, 2189, 2497, 2629, 2565, 2697, 2950, 3047, 3107, 3347, 3677, 4007, 4337]
def mixedSigns139 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code139 :
    (directData.mixedMaps[139]!.representative,
      directData.mixedMaps[139]!.pairNumbers,
      directData.mixedMaps[139]!.signs) =
        (3,mixedNumbers139,mixedSigns139) := by
  exact projection_of_list_query directData.mixedMaps 139
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers139,mixedSigns139) (by decide +kernel)

theorem mixed_representative_code139 : directData.mixedMaps[139]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers139 mixedSigns139 mixed_map_data_code139

theorem mixed_numbers_code139 : directData.mixedMaps[139]!.pairNumbers = mixedNumbers139 :=
  map_numbers_of_tuple _ 3 mixedNumbers139 mixedSigns139 mixed_map_data_code139

theorem mixed_signs_code139 : directData.mixedMaps[139]!.signs = mixedSigns139 :=
  map_signs_of_tuple _ 3 mixedNumbers139 mixedSigns139 mixed_map_data_code139

theorem mixed_dimension_code139 :
    ((mixedCoordinates directData).gram 139).dimension = 18 :=
  mixed_dimension_of_queries directData 139 3 18
    mixed_representative_code139 mixed_gram_dimension003

theorem mixed_shape_code139 :
    directData.mixedMaps[139]!.representative < 5 ∧
      directData.mixedMaps[139]!.signs.size = directData.mixedMaps[139]!.pairNumbers.size ∧
      directData.mixedMaps[139]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 139).dimension := by
  apply mixed_shape_of_queries directData 139 3 18
    mixed_representative_code139 (by decide)
  · rw [mixed_signs_code139]
    decide
  · rw [mixed_numbers_code139]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
