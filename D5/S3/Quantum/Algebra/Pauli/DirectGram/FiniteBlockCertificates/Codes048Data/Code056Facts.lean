/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code056Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code056 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code056Facts.holo_dimension_code056
   digest: Exact holo_dimension_code056 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers056 : Array Nat := #[132, 1603, 1638, 1676, 1709, 1372, 1051, 2049, 1861]
def holoSigns056 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code056 :
    (directData.holoMaps[56]!.representative,
      directData.holoMaps[56]!.pairNumbers,
      directData.holoMaps[56]!.signs) =
        (3,holoNumbers056,holoSigns056) := by
  exact projection_of_list_query directData.holoMaps 56
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers056,holoSigns056) (by decide +kernel)

theorem holo_representative_code056 : directData.holoMaps[56]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers056 holoSigns056 holo_map_data_code056

theorem holo_numbers_code056 : directData.holoMaps[56]!.pairNumbers = holoNumbers056 :=
  map_numbers_of_tuple _ 3 holoNumbers056 holoSigns056 holo_map_data_code056

theorem holo_signs_code056 : directData.holoMaps[56]!.signs = holoSigns056 :=
  map_signs_of_tuple _ 3 holoNumbers056 holoSigns056 holo_map_data_code056

theorem holo_dimension_code056 :
    ((holoCoordinates directData).gram 56).dimension = 9 :=
  holo_dimension_of_queries directData 56 3 9
    holo_representative_code056 holo_gram_dimension003

theorem holo_shape_code056 :
    directData.holoMaps[56]!.representative < 5 ∧
      directData.holoMaps[56]!.signs.size = directData.holoMaps[56]!.pairNumbers.size ∧
      directData.holoMaps[56]!.pairNumbers.size =
        ((holoCoordinates directData).gram 56).dimension := by
  apply holo_shape_of_queries directData 56 3 9
    holo_representative_code056 (by decide)
  · rw [holo_signs_code056]
    decide
  · rw [holo_numbers_code056]
    decide
  · exact holo_gram_dimension003

def mixedNumbers056 : Array Nat := #[133, 2068, 2134, 2204, 2270, 1672, 1204, 3850, 3916, 3986, 4052, 4423, 4372, 4312, 3262, 3790, 2602, 3130]
def mixedSigns056 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code056 :
    (directData.mixedMaps[56]!.representative,
      directData.mixedMaps[56]!.pairNumbers,
      directData.mixedMaps[56]!.signs) =
        (3,mixedNumbers056,mixedSigns056) := by
  exact projection_of_list_query directData.mixedMaps 56
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers056,mixedSigns056) (by decide +kernel)

theorem mixed_representative_code056 : directData.mixedMaps[56]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers056 mixedSigns056 mixed_map_data_code056

theorem mixed_numbers_code056 : directData.mixedMaps[56]!.pairNumbers = mixedNumbers056 :=
  map_numbers_of_tuple _ 3 mixedNumbers056 mixedSigns056 mixed_map_data_code056

theorem mixed_signs_code056 : directData.mixedMaps[56]!.signs = mixedSigns056 :=
  map_signs_of_tuple _ 3 mixedNumbers056 mixedSigns056 mixed_map_data_code056

theorem mixed_dimension_code056 :
    ((mixedCoordinates directData).gram 56).dimension = 18 :=
  mixed_dimension_of_queries directData 56 3 18
    mixed_representative_code056 mixed_gram_dimension003

theorem mixed_shape_code056 :
    directData.mixedMaps[56]!.representative < 5 ∧
      directData.mixedMaps[56]!.signs.size = directData.mixedMaps[56]!.pairNumbers.size ∧
      directData.mixedMaps[56]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 56).dimension := by
  apply mixed_shape_of_queries directData 56 3 18
    mixed_representative_code056 (by decide)
  · rw [mixed_signs_code056]
    decide
  · rw [mixed_numbers_code056]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
