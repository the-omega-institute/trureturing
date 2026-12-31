/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code212Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code212 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code212Facts.holo_dimension_code212
   digest: Exact holo_dimension_code212 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers212 : Array Nat := #[257, 560, 728, 673, 617, 504, 946, 1961, 1912]
def holoSigns212 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code212 :
    (directData.holoMaps[212]!.representative,
      directData.holoMaps[212]!.pairNumbers,
      directData.holoMaps[212]!.signs) =
        (3,holoNumbers212,holoSigns212) := by
  exact projection_of_list_query directData.holoMaps 212
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers212,holoSigns212) (by decide +kernel)

theorem holo_representative_code212 : directData.holoMaps[212]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers212 holoSigns212 holo_map_data_code212

theorem holo_numbers_code212 : directData.holoMaps[212]!.pairNumbers = holoNumbers212 :=
  map_numbers_of_tuple _ 3 holoNumbers212 holoSigns212 holo_map_data_code212

theorem holo_signs_code212 : directData.holoMaps[212]!.signs = holoSigns212 :=
  map_signs_of_tuple _ 3 holoNumbers212 holoSigns212 holo_map_data_code212

theorem holo_dimension_code212 :
    ((holoCoordinates directData).gram 212).dimension = 9 :=
  holo_dimension_of_queries directData 212 3 9
    holo_representative_code212 holo_gram_dimension003

theorem holo_shape_code212 :
    directData.holoMaps[212]!.representative < 5 ∧
      directData.holoMaps[212]!.signs.size = directData.holoMaps[212]!.pairNumbers.size ∧
      directData.holoMaps[212]!.pairNumbers.size =
        ((holoCoordinates directData).gram 212).dimension := by
  apply holo_shape_of_queries directData 212 3 9
    holo_representative_code212 (by decide)
  · rw [holo_signs_code212]
    decide
  · rw [holo_numbers_code212]
    decide
  · exact holo_gram_dimension003

def mixedNumbers212 : Array Nat := #[263, 596, 794, 728, 662, 532, 1066, 3830, 4028, 3962, 3896, 4157, 4102, 4228, 3392, 3524, 2732, 2864]
def mixedSigns212 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code212 :
    (directData.mixedMaps[212]!.representative,
      directData.mixedMaps[212]!.pairNumbers,
      directData.mixedMaps[212]!.signs) =
        (3,mixedNumbers212,mixedSigns212) := by
  exact projection_of_list_query directData.mixedMaps 212
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers212,mixedSigns212) (by decide +kernel)

theorem mixed_representative_code212 : directData.mixedMaps[212]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers212 mixedSigns212 mixed_map_data_code212

theorem mixed_numbers_code212 : directData.mixedMaps[212]!.pairNumbers = mixedNumbers212 :=
  map_numbers_of_tuple _ 3 mixedNumbers212 mixedSigns212 mixed_map_data_code212

theorem mixed_signs_code212 : directData.mixedMaps[212]!.signs = mixedSigns212 :=
  map_signs_of_tuple _ 3 mixedNumbers212 mixedSigns212 mixed_map_data_code212

theorem mixed_dimension_code212 :
    ((mixedCoordinates directData).gram 212).dimension = 18 :=
  mixed_dimension_of_queries directData 212 3 18
    mixed_representative_code212 mixed_gram_dimension003

theorem mixed_shape_code212 :
    directData.mixedMaps[212]!.representative < 5 ∧
      directData.mixedMaps[212]!.signs.size = directData.mixedMaps[212]!.pairNumbers.size ∧
      directData.mixedMaps[212]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 212).dimension := by
  apply mixed_shape_of_queries directData 212 3 18
    mixed_representative_code212 (by decide)
  · rw [mixed_signs_code212]
    decide
  · rw [mixed_numbers_code212]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
