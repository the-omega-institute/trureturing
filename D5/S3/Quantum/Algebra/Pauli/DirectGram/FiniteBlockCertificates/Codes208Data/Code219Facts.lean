/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code219Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code219 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code219Facts.holo_dimension_code219
   digest: Exact holo_dimension_code219 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers219 : Array Nat := #[887, 1088, 1270]
def holoSigns219 : Array Int := #[1, 1, 1]

theorem holo_map_data_code219 :
    (directData.holoMaps[219]!.representative,
      directData.holoMaps[219]!.pairNumbers,
      directData.holoMaps[219]!.signs) =
        (4,holoNumbers219,holoSigns219) := by
  exact projection_of_list_query directData.holoMaps 219
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers219,holoSigns219) (by decide +kernel)

theorem holo_representative_code219 : directData.holoMaps[219]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers219 holoSigns219 holo_map_data_code219

theorem holo_numbers_code219 : directData.holoMaps[219]!.pairNumbers = holoNumbers219 :=
  map_numbers_of_tuple _ 4 holoNumbers219 holoSigns219 holo_map_data_code219

theorem holo_signs_code219 : directData.holoMaps[219]!.signs = holoSigns219 :=
  map_signs_of_tuple _ 4 holoNumbers219 holoSigns219 holo_map_data_code219

theorem holo_dimension_code219 :
    ((holoCoordinates directData).gram 219).dimension = 3 :=
  holo_dimension_of_queries directData 219 4 3
    holo_representative_code219 holo_gram_dimension004

theorem holo_shape_code219 :
    directData.holoMaps[219]!.representative < 5 ∧
      directData.holoMaps[219]!.signs.size = directData.holoMaps[219]!.pairNumbers.size ∧
      directData.holoMaps[219]!.pairNumbers.size =
        ((holoCoordinates directData).gram 219).dimension := by
  apply holo_shape_of_queries directData 219 4 3
    holo_representative_code219 (by decide)
  · rw [holo_signs_code219]
    decide
  · rw [holo_numbers_code219]
    decide
  · exact holo_gram_dimension004

def mixedNumbers219 : Array Nat := #[992, 1259, 1523, 3305, 3569, 3632]
def mixedSigns219 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code219 :
    (directData.mixedMaps[219]!.representative,
      directData.mixedMaps[219]!.pairNumbers,
      directData.mixedMaps[219]!.signs) =
        (4,mixedNumbers219,mixedSigns219) := by
  exact projection_of_list_query directData.mixedMaps 219
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers219,mixedSigns219) (by decide +kernel)

theorem mixed_representative_code219 : directData.mixedMaps[219]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers219 mixedSigns219 mixed_map_data_code219

theorem mixed_numbers_code219 : directData.mixedMaps[219]!.pairNumbers = mixedNumbers219 :=
  map_numbers_of_tuple _ 4 mixedNumbers219 mixedSigns219 mixed_map_data_code219

theorem mixed_signs_code219 : directData.mixedMaps[219]!.signs = mixedSigns219 :=
  map_signs_of_tuple _ 4 mixedNumbers219 mixedSigns219 mixed_map_data_code219

theorem mixed_dimension_code219 :
    ((mixedCoordinates directData).gram 219).dimension = 6 :=
  mixed_dimension_of_queries directData 219 4 6
    mixed_representative_code219 mixed_gram_dimension004

theorem mixed_shape_code219 :
    directData.mixedMaps[219]!.representative < 5 ∧
      directData.mixedMaps[219]!.signs.size = directData.mixedMaps[219]!.pairNumbers.size ∧
      directData.mixedMaps[219]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 219).dimension := by
  apply mixed_shape_of_queries directData 219 4 6
    mixed_representative_code219 (by decide)
  · rw [mixed_signs_code219]
    decide
  · rw [mixed_numbers_code219]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
