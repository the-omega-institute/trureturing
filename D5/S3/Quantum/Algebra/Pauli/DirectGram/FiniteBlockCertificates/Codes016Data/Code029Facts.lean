/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code029Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code029 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code029Facts.holo_dimension_code029
   digest: Exact holo_dimension_code029 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers029 : Array Nat := #[117, 306, 367, 431, 490, 611, 832, 1866, 1944]
def holoSigns029 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code029 :
    (directData.holoMaps[29]!.representative,
      directData.holoMaps[29]!.pairNumbers,
      directData.holoMaps[29]!.signs) =
        (3,holoNumbers029,holoSigns029) := by
  exact projection_of_list_query directData.holoMaps 29
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers029,holoSigns029) (by decide +kernel)

theorem holo_representative_code029 : directData.holoMaps[29]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers029 holoSigns029 holo_map_data_code029

theorem holo_numbers_code029 : directData.holoMaps[29]!.pairNumbers = holoNumbers029 :=
  map_numbers_of_tuple _ 3 holoNumbers029 holoSigns029 holo_map_data_code029

theorem holo_signs_code029 : directData.holoMaps[29]!.signs = holoSigns029 :=
  map_signs_of_tuple _ 3 holoNumbers029 holoSigns029 holo_map_data_code029

theorem holo_dimension_code029 :
    ((holoCoordinates directData).gram 29).dimension = 9 :=
  holo_dimension_of_queries directData 29 3 9
    holo_representative_code029 holo_gram_dimension003

theorem holo_shape_code029 :
    directData.holoMaps[29]!.representative < 5 ∧
      directData.holoMaps[29]!.signs.size = directData.holoMaps[29]!.pairNumbers.size ∧
      directData.holoMaps[29]!.pairNumbers.size =
        ((holoCoordinates directData).gram 29).dimension := by
  apply holo_shape_of_queries directData 29 3 9
    holo_representative_code029 (by decide)
  · rw [holo_signs_code029]
    decide
  · rw [holo_numbers_code029]
    decide
  · exact holo_gram_dimension003

def mixedNumbers029 : Array Nat := #[118, 316, 382, 452, 518, 656, 923, 3154, 3220, 3290, 3356, 3418, 3497, 3560, 2607, 2805, 3927, 4125]
def mixedSigns029 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code029 :
    (directData.mixedMaps[29]!.representative,
      directData.mixedMaps[29]!.pairNumbers,
      directData.mixedMaps[29]!.signs) =
        (3,mixedNumbers029,mixedSigns029) := by
  exact projection_of_list_query directData.mixedMaps 29
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers029,mixedSigns029) (by decide +kernel)

theorem mixed_representative_code029 : directData.mixedMaps[29]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers029 mixedSigns029 mixed_map_data_code029

theorem mixed_numbers_code029 : directData.mixedMaps[29]!.pairNumbers = mixedNumbers029 :=
  map_numbers_of_tuple _ 3 mixedNumbers029 mixedSigns029 mixed_map_data_code029

theorem mixed_signs_code029 : directData.mixedMaps[29]!.signs = mixedSigns029 :=
  map_signs_of_tuple _ 3 mixedNumbers029 mixedSigns029 mixed_map_data_code029

theorem mixed_dimension_code029 :
    ((mixedCoordinates directData).gram 29).dimension = 18 :=
  mixed_dimension_of_queries directData 29 3 18
    mixed_representative_code029 mixed_gram_dimension003

theorem mixed_shape_code029 :
    directData.mixedMaps[29]!.representative < 5 ∧
      directData.mixedMaps[29]!.signs.size = directData.mixedMaps[29]!.pairNumbers.size ∧
      directData.mixedMaps[29]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 29).dimension := by
  apply mixed_shape_of_queries directData 29 3 18
    mixed_representative_code029 (by decide)
  · rw [mixed_signs_code029]
    decide
  · rw [mixed_numbers_code029]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
