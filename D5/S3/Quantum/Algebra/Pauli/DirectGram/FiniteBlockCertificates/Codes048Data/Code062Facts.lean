/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code062Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code062 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code062Facts.holo_dimension_code062
   digest: Exact holo_dimension_code062 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers062 : Array Nat := #[385, 1369, 1489]
def holoSigns062 : Array Int := #[1, 1, 1]

theorem holo_map_data_code062 :
    (directData.holoMaps[62]!.representative,
      directData.holoMaps[62]!.pairNumbers,
      directData.holoMaps[62]!.signs) =
        (4,holoNumbers062,holoSigns062) := by
  exact projection_of_list_query directData.holoMaps 62
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers062,holoSigns062) (by decide +kernel)

theorem holo_representative_code062 : directData.holoMaps[62]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers062 holoSigns062 holo_map_data_code062

theorem holo_numbers_code062 : directData.holoMaps[62]!.pairNumbers = holoNumbers062 :=
  map_numbers_of_tuple _ 4 holoNumbers062 holoSigns062 holo_map_data_code062

theorem holo_signs_code062 : directData.holoMaps[62]!.signs = holoSigns062 :=
  map_signs_of_tuple _ 4 holoNumbers062 holoSigns062 holo_map_data_code062

theorem holo_dimension_code062 :
    ((holoCoordinates directData).gram 62).dimension = 3 :=
  holo_dimension_of_queries directData 62 4 3
    holo_representative_code062 holo_gram_dimension004

theorem holo_shape_code062 :
    directData.holoMaps[62]!.representative < 5 ∧
      directData.holoMaps[62]!.signs.size = directData.holoMaps[62]!.pairNumbers.size ∧
      directData.holoMaps[62]!.pairNumbers.size =
        ((holoCoordinates directData).gram 62).dimension := by
  apply holo_shape_of_queries directData 62 4 3
    holo_representative_code062 (by decide)
  · rw [holo_signs_code062]
    decide
  · rw [holo_numbers_code062]
    decide
  · exact holo_gram_dimension004

def mixedNumbers062 : Array Nat := #[400, 1669, 1867, 3913, 4111, 4360]
def mixedSigns062 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code062 :
    (directData.mixedMaps[62]!.representative,
      directData.mixedMaps[62]!.pairNumbers,
      directData.mixedMaps[62]!.signs) =
        (4,mixedNumbers062,mixedSigns062) := by
  exact projection_of_list_query directData.mixedMaps 62
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers062,mixedSigns062) (by decide +kernel)

theorem mixed_representative_code062 : directData.mixedMaps[62]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers062 mixedSigns062 mixed_map_data_code062

theorem mixed_numbers_code062 : directData.mixedMaps[62]!.pairNumbers = mixedNumbers062 :=
  map_numbers_of_tuple _ 4 mixedNumbers062 mixedSigns062 mixed_map_data_code062

theorem mixed_signs_code062 : directData.mixedMaps[62]!.signs = mixedSigns062 :=
  map_signs_of_tuple _ 4 mixedNumbers062 mixedSigns062 mixed_map_data_code062

theorem mixed_dimension_code062 :
    ((mixedCoordinates directData).gram 62).dimension = 6 :=
  mixed_dimension_of_queries directData 62 4 6
    mixed_representative_code062 mixed_gram_dimension004

theorem mixed_shape_code062 :
    directData.mixedMaps[62]!.representative < 5 ∧
      directData.mixedMaps[62]!.signs.size = directData.mixedMaps[62]!.pairNumbers.size ∧
      directData.mixedMaps[62]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 62).dimension := by
  apply mixed_shape_of_queries directData 62 4 6
    mixed_representative_code062 (by decide)
  · rw [mixed_signs_code062]
    decide
  · rw [mixed_numbers_code062]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
