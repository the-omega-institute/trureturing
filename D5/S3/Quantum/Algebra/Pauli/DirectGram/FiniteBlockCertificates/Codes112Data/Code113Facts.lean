/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code113Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code113 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code113Facts.holo_dimension_code113
   digest: Exact holo_dimension_code113 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers113 : Array Nat := #[782, 1598, 1793, 1766, 1735, 1562, 1276, 2001, 2064]
def holoSigns113 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code113 :
    (directData.holoMaps[113]!.representative,
      directData.holoMaps[113]!.pairNumbers,
      directData.holoMaps[113]!.signs) =
        (3,holoNumbers113,holoSigns113) := by
  exact projection_of_list_query directData.holoMaps 113
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers113,holoSigns113) (by decide +kernel)

theorem holo_representative_code113 : directData.holoMaps[113]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers113 holoSigns113 holo_map_data_code113

theorem holo_numbers_code113 : directData.holoMaps[113]!.pairNumbers = holoNumbers113 :=
  map_numbers_of_tuple _ 3 holoNumbers113 holoSigns113 holo_map_data_code113

theorem holo_signs_code113 : directData.holoMaps[113]!.signs = holoSigns113 :=
  map_signs_of_tuple _ 3 holoNumbers113 holoSigns113 holo_map_data_code113

theorem holo_dimension_code113 :
    ((holoCoordinates directData).gram 113).dimension = 9 :=
  holo_dimension_of_queries directData 113 3 9
    holo_representative_code113 holo_gram_dimension003

theorem holo_shape_code113 :
    directData.holoMaps[113]!.representative < 5 ∧
      directData.holoMaps[113]!.signs.size = directData.holoMaps[113]!.pairNumbers.size ∧
      directData.holoMaps[113]!.pairNumbers.size =
        ((holoCoordinates directData).gram 113).dimension := by
  apply holo_shape_of_queries directData 113 3 9
    holo_representative_code113 (by decide)
  · rw [holo_signs_code113]
    decide
  · rw [holo_numbers_code113]
    decide
  · exact holo_gram_dimension003

def mixedNumbers113 : Array Nat := #[860, 2063, 2459, 2396, 2330, 1997, 1529, 3185, 3581, 3518, 3452, 3764, 3707, 3647, 2947, 3145, 4267, 4465]
def mixedSigns113 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code113 :
    (directData.mixedMaps[113]!.representative,
      directData.mixedMaps[113]!.pairNumbers,
      directData.mixedMaps[113]!.signs) =
        (3,mixedNumbers113,mixedSigns113) := by
  exact projection_of_list_query directData.mixedMaps 113
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers113,mixedSigns113) (by decide +kernel)

theorem mixed_representative_code113 : directData.mixedMaps[113]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers113 mixedSigns113 mixed_map_data_code113

theorem mixed_numbers_code113 : directData.mixedMaps[113]!.pairNumbers = mixedNumbers113 :=
  map_numbers_of_tuple _ 3 mixedNumbers113 mixedSigns113 mixed_map_data_code113

theorem mixed_signs_code113 : directData.mixedMaps[113]!.signs = mixedSigns113 :=
  map_signs_of_tuple _ 3 mixedNumbers113 mixedSigns113 mixed_map_data_code113

theorem mixed_dimension_code113 :
    ((mixedCoordinates directData).gram 113).dimension = 18 :=
  mixed_dimension_of_queries directData 113 3 18
    mixed_representative_code113 mixed_gram_dimension003

theorem mixed_shape_code113 :
    directData.mixedMaps[113]!.representative < 5 ∧
      directData.mixedMaps[113]!.signs.size = directData.mixedMaps[113]!.pairNumbers.size ∧
      directData.mixedMaps[113]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 113).dimension := by
  apply mixed_shape_of_queries directData 113 3 18
    mixed_representative_code113 (by decide)
  · rw [mixed_signs_code113]
    decide
  · rw [mixed_numbers_code113]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
