/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code020Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code020 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code020Facts.holo_dimension_code020
   digest: Exact holo_dimension_code020 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers020 : Array Nat := #[61, 315, 378, 440, 501, 1194, 1496, 1749, 563, 788, 1933, 1827, 1987, 1964]
def holoSigns020 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code020 :
    (directData.holoMaps[20]!.representative,
      directData.holoMaps[20]!.pairNumbers,
      directData.holoMaps[20]!.signs) =
        (2,holoNumbers020,holoSigns020) := by
  exact projection_of_list_query directData.holoMaps 20
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers020,holoSigns020) (by decide +kernel)

theorem holo_representative_code020 : directData.holoMaps[20]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers020 holoSigns020 holo_map_data_code020

theorem holo_numbers_code020 : directData.holoMaps[20]!.pairNumbers = holoNumbers020 :=
  map_numbers_of_tuple _ 2 holoNumbers020 holoSigns020 holo_map_data_code020

theorem holo_signs_code020 : directData.holoMaps[20]!.signs = holoSigns020 :=
  map_signs_of_tuple _ 2 holoNumbers020 holoSigns020 holo_map_data_code020

theorem holo_dimension_code020 :
    ((holoCoordinates directData).gram 20).dimension = 14 :=
  holo_dimension_of_queries directData 20 2 14
    holo_representative_code020 holo_gram_dimension002

theorem holo_shape_code020 :
    directData.holoMaps[20]!.representative < 5 ∧
      directData.holoMaps[20]!.signs.size = directData.holoMaps[20]!.pairNumbers.size ∧
      directData.holoMaps[20]!.pairNumbers.size =
        ((holoCoordinates directData).gram 20).dimension := by
  apply holo_shape_of_queries directData 20 2 14
    holo_representative_code020 (by decide)
  · rw [holo_signs_code020]
    decide
  · rw [holo_numbers_code020]
    decide
  · exact holo_gram_dimension002

def mixedNumbers020 : Array Nat := #[61, 325, 393, 461, 529, 1404, 1874, 2344, 599, 866, 3823, 3891, 3959, 4027, 4308, 4382, 4456, 4087, 4166, 4229, 3190, 3454, 3527, 3593, 2530, 2794, 2867, 2933]
def mixedSigns020 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code020 :
    (directData.mixedMaps[20]!.representative,
      directData.mixedMaps[20]!.pairNumbers,
      directData.mixedMaps[20]!.signs) =
        (2,mixedNumbers020,mixedSigns020) := by
  exact projection_of_list_query directData.mixedMaps 20
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers020,mixedSigns020) (by decide +kernel)

theorem mixed_representative_code020 : directData.mixedMaps[20]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers020 mixedSigns020 mixed_map_data_code020

theorem mixed_numbers_code020 : directData.mixedMaps[20]!.pairNumbers = mixedNumbers020 :=
  map_numbers_of_tuple _ 2 mixedNumbers020 mixedSigns020 mixed_map_data_code020

theorem mixed_signs_code020 : directData.mixedMaps[20]!.signs = mixedSigns020 :=
  map_signs_of_tuple _ 2 mixedNumbers020 mixedSigns020 mixed_map_data_code020

theorem mixed_dimension_code020 :
    ((mixedCoordinates directData).gram 20).dimension = 28 :=
  mixed_dimension_of_queries directData 20 2 28
    mixed_representative_code020 mixed_gram_dimension002

theorem mixed_shape_code020 :
    directData.mixedMaps[20]!.representative < 5 ∧
      directData.mixedMaps[20]!.signs.size = directData.mixedMaps[20]!.pairNumbers.size ∧
      directData.mixedMaps[20]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 20).dimension := by
  apply mixed_shape_of_queries directData 20 2 28
    mixed_representative_code020 (by decide)
  · rw [mixed_signs_code020]
    decide
  · rw [mixed_numbers_code020]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
