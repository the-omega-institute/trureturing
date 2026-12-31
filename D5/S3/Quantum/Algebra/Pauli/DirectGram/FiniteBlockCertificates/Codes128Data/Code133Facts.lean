/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code133Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code133 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code133Facts.holo_dimension_code133
   digest: Exact holo_dimension_code133 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers133 : Array Nat := #[236, 298, 478, 419, 359, 714, 927, 2136, 2151]
def holoSigns133 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code133 :
    (directData.holoMaps[133]!.representative,
      directData.holoMaps[133]!.pairNumbers,
      directData.holoMaps[133]!.signs) =
        (3,holoNumbers133,holoSigns133) := by
  exact projection_of_list_query directData.holoMaps 133
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers133,holoSigns133) (by decide +kernel)

theorem holo_representative_code133 : directData.holoMaps[133]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers133 holoSigns133 holo_map_data_code133

theorem holo_numbers_code133 : directData.holoMaps[133]!.pairNumbers = holoNumbers133 :=
  map_numbers_of_tuple _ 3 holoNumbers133 holoSigns133 holo_map_data_code133

theorem holo_signs_code133 : directData.holoMaps[133]!.signs = holoSigns133 :=
  map_signs_of_tuple _ 3 holoNumbers133 holoSigns133 holo_map_data_code133

theorem holo_dimension_code133 :
    ((holoCoordinates directData).gram 133).dimension = 9 :=
  holo_dimension_of_queries directData 133 3 9
    holo_representative_code133 holo_gram_dimension003

theorem holo_shape_code133 :
    directData.holoMaps[133]!.representative < 5 ∧
      directData.holoMaps[133]!.signs.size = directData.holoMaps[133]!.pairNumbers.size ∧
      directData.holoMaps[133]!.pairNumbers.size =
        ((holoCoordinates directData).gram 133).dimension := by
  apply holo_shape_of_queries directData 133 3 9
    holo_representative_code133 (by decide)
  · rw [holo_signs_code133]
    decide
  · rw [holo_numbers_code133]
    decide
  · exact holo_gram_dimension003

def mixedNumbers133 : Array Nat := #[242, 308, 506, 440, 374, 780, 1047, 2486, 2684, 2618, 2552, 2750, 2829, 2892, 3411, 3477, 4071, 4137]
def mixedSigns133 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code133 :
    (directData.mixedMaps[133]!.representative,
      directData.mixedMaps[133]!.pairNumbers,
      directData.mixedMaps[133]!.signs) =
        (3,mixedNumbers133,mixedSigns133) := by
  exact projection_of_list_query directData.mixedMaps 133
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers133,mixedSigns133) (by decide +kernel)

theorem mixed_representative_code133 : directData.mixedMaps[133]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers133 mixedSigns133 mixed_map_data_code133

theorem mixed_numbers_code133 : directData.mixedMaps[133]!.pairNumbers = mixedNumbers133 :=
  map_numbers_of_tuple _ 3 mixedNumbers133 mixedSigns133 mixed_map_data_code133

theorem mixed_signs_code133 : directData.mixedMaps[133]!.signs = mixedSigns133 :=
  map_signs_of_tuple _ 3 mixedNumbers133 mixedSigns133 mixed_map_data_code133

theorem mixed_dimension_code133 :
    ((mixedCoordinates directData).gram 133).dimension = 18 :=
  mixed_dimension_of_queries directData 133 3 18
    mixed_representative_code133 mixed_gram_dimension003

theorem mixed_shape_code133 :
    directData.mixedMaps[133]!.representative < 5 ∧
      directData.mixedMaps[133]!.signs.size = directData.mixedMaps[133]!.pairNumbers.size ∧
      directData.mixedMaps[133]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 133).dimension := by
  apply mixed_shape_of_queries directData 133 3 18
    mixed_representative_code133 (by decide)
  · rw [mixed_signs_code133]
    decide
  · rw [mixed_numbers_code133]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
