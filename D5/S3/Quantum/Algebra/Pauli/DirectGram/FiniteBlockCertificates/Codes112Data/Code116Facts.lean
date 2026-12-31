/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code116Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code116 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code116Facts.holo_dimension_code116
   digest: Exact holo_dimension_code116 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers116 : Array Nat := #[566, 1607, 1772, 1746, 1807, 1534, 1241, 2053, 1967]
def holoSigns116 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code116 :
    (directData.holoMaps[116]!.representative,
      directData.holoMaps[116]!.pairNumbers,
      directData.holoMaps[116]!.signs) =
        (3,holoNumbers116,holoSigns116) := by
  exact projection_of_list_query directData.holoMaps 116
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers116,holoSigns116) (by decide +kernel)

theorem holo_representative_code116 : directData.holoMaps[116]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers116 holoSigns116 holo_map_data_code116

theorem holo_numbers_code116 : directData.holoMaps[116]!.pairNumbers = holoNumbers116 :=
  map_numbers_of_tuple _ 3 holoNumbers116 holoSigns116 holo_map_data_code116

theorem holo_signs_code116 : directData.holoMaps[116]!.signs = holoSigns116 :=
  map_signs_of_tuple _ 3 holoNumbers116 holoSigns116 holo_map_data_code116

theorem holo_dimension_code116 :
    ((holoCoordinates directData).gram 116).dimension = 9 :=
  holo_dimension_of_queries directData 116 3 9
    holo_representative_code116 holo_gram_dimension003

theorem holo_shape_code116 :
    directData.holoMaps[116]!.representative < 5 ∧
      directData.holoMaps[116]!.signs.size = directData.holoMaps[116]!.pairNumbers.size ∧
      directData.holoMaps[116]!.pairNumbers.size =
        ((holoCoordinates directData).gram 116).dimension := by
  apply holo_shape_of_queries directData 116 3 9
    holo_representative_code116 (by decide)
  · rw [holo_signs_code116]
    decide
  · rw [holo_numbers_code116]
    decide
  · exact holo_gram_dimension003

def mixedNumbers116 : Array Nat := #[602, 2072, 2402, 2341, 2473, 1940, 1472, 3854, 4184, 4123, 4255, 4430, 4376, 4316, 3530, 3794, 2870, 3134]
def mixedSigns116 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code116 :
    (directData.mixedMaps[116]!.representative,
      directData.mixedMaps[116]!.pairNumbers,
      directData.mixedMaps[116]!.signs) =
        (3,mixedNumbers116,mixedSigns116) := by
  exact projection_of_list_query directData.mixedMaps 116
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers116,mixedSigns116) (by decide +kernel)

theorem mixed_representative_code116 : directData.mixedMaps[116]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers116 mixedSigns116 mixed_map_data_code116

theorem mixed_numbers_code116 : directData.mixedMaps[116]!.pairNumbers = mixedNumbers116 :=
  map_numbers_of_tuple _ 3 mixedNumbers116 mixedSigns116 mixed_map_data_code116

theorem mixed_signs_code116 : directData.mixedMaps[116]!.signs = mixedSigns116 :=
  map_signs_of_tuple _ 3 mixedNumbers116 mixedSigns116 mixed_map_data_code116

theorem mixed_dimension_code116 :
    ((mixedCoordinates directData).gram 116).dimension = 18 :=
  mixed_dimension_of_queries directData 116 3 18
    mixed_representative_code116 mixed_gram_dimension003

theorem mixed_shape_code116 :
    directData.mixedMaps[116]!.representative < 5 ∧
      directData.mixedMaps[116]!.signs.size = directData.mixedMaps[116]!.pairNumbers.size ∧
      directData.mixedMaps[116]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 116).dimension := by
  apply mixed_shape_of_queries directData 116 3 18
    mixed_representative_code116 (by decide)
  · rw [mixed_signs_code116]
    decide
  · rw [mixed_numbers_code116]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
