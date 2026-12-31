/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code073Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code073 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code073Facts.holo_dimension_code073
   digest: Exact holo_dimension_code073 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers073 : Array Nat := #[109, 764, 817, 873, 924, 599, 362, 2103, 2178]
def holoSigns073 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code073 :
    (directData.holoMaps[73]!.representative,
      directData.holoMaps[73]!.pairNumbers,
      directData.holoMaps[73]!.signs) =
        (3,holoNumbers073,holoSigns073) := by
  exact projection_of_list_query directData.holoMaps 73
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers073,holoSigns073) (by decide +kernel)

theorem holo_representative_code073 : directData.holoMaps[73]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers073 holoSigns073 holo_map_data_code073

theorem holo_numbers_code073 : directData.holoMaps[73]!.pairNumbers = holoNumbers073 :=
  map_numbers_of_tuple _ 3 holoNumbers073 holoSigns073 holo_map_data_code073

theorem holo_signs_code073 : directData.holoMaps[73]!.signs = holoSigns073 :=
  map_signs_of_tuple _ 3 holoNumbers073 holoSigns073 holo_map_data_code073

theorem holo_dimension_code073 :
    ((holoCoordinates directData).gram 73).dimension = 9 :=
  holo_dimension_of_queries directData 73 3 9
    holo_representative_code073 holo_gram_dimension003

theorem holo_shape_code073 :
    directData.holoMaps[73]!.representative < 5 ∧
      directData.holoMaps[73]!.signs.size = directData.holoMaps[73]!.pairNumbers.size ∧
      directData.holoMaps[73]!.pairNumbers.size =
        ((holoCoordinates directData).gram 73).dimension := by
  apply holo_shape_of_queries directData 73 3 9
    holo_representative_code073 (by decide)
  · rw [holo_signs_code073]
    decide
  · rw [holo_numbers_code073]
    decide
  · exact holo_gram_dimension003

def mixedNumbers073 : Array Nat := #[110, 842, 908, 978, 1044, 644, 377, 2492, 2558, 2628, 2694, 2882, 2819, 2756, 3279, 3609, 3939, 4269]
def mixedSigns073 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code073 :
    (directData.mixedMaps[73]!.representative,
      directData.mixedMaps[73]!.pairNumbers,
      directData.mixedMaps[73]!.signs) =
        (3,mixedNumbers073,mixedSigns073) := by
  exact projection_of_list_query directData.mixedMaps 73
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers073,mixedSigns073) (by decide +kernel)

theorem mixed_representative_code073 : directData.mixedMaps[73]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers073 mixedSigns073 mixed_map_data_code073

theorem mixed_numbers_code073 : directData.mixedMaps[73]!.pairNumbers = mixedNumbers073 :=
  map_numbers_of_tuple _ 3 mixedNumbers073 mixedSigns073 mixed_map_data_code073

theorem mixed_signs_code073 : directData.mixedMaps[73]!.signs = mixedSigns073 :=
  map_signs_of_tuple _ 3 mixedNumbers073 mixedSigns073 mixed_map_data_code073

theorem mixed_dimension_code073 :
    ((mixedCoordinates directData).gram 73).dimension = 18 :=
  mixed_dimension_of_queries directData 73 3 18
    mixed_representative_code073 mixed_gram_dimension003

theorem mixed_shape_code073 :
    directData.mixedMaps[73]!.representative < 5 ∧
      directData.mixedMaps[73]!.signs.size = directData.mixedMaps[73]!.pairNumbers.size ∧
      directData.mixedMaps[73]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 73).dimension := by
  apply mixed_shape_of_queries directData 73 3 18
    mixed_representative_code073 (by decide)
  · rw [mixed_signs_code073]
    decide
  · rw [mixed_numbers_code073]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
