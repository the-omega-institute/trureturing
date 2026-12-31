/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code128Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code128 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code128Facts.holo_dimension_code128
   digest: Exact holo_dimension_code128 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers128 : Array Nat := #[3, 265, 511, 741, 955, 1291, 1578, 1816, 2071, 2226, 68, 326, 568, 794, 1004, 1333, 1613, 1844, 2089, 2234]
def holoSigns128 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code128 :
    (directData.holoMaps[128]!.representative,
      directData.holoMaps[128]!.pairNumbers,
      directData.holoMaps[128]!.signs) =
        (1,holoNumbers128,holoSigns128) := by
  exact projection_of_list_query directData.holoMaps 128
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers128,holoSigns128) (by decide +kernel)

theorem holo_representative_code128 : directData.holoMaps[128]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers128 holoSigns128 holo_map_data_code128

theorem holo_numbers_code128 : directData.holoMaps[128]!.pairNumbers = holoNumbers128 :=
  map_numbers_of_tuple _ 1 holoNumbers128 holoSigns128 holo_map_data_code128

theorem holo_signs_code128 : directData.holoMaps[128]!.signs = holoSigns128 :=
  map_signs_of_tuple _ 1 holoNumbers128 holoSigns128 holo_map_data_code128

theorem holo_dimension_code128 :
    ((holoCoordinates directData).gram 128).dimension = 20 :=
  holo_dimension_of_queries directData 128 1 20
    holo_representative_code128 holo_gram_dimension001

theorem holo_shape_code128 :
    directData.holoMaps[128]!.representative < 5 ∧
      directData.holoMaps[128]!.signs.size = directData.holoMaps[128]!.pairNumbers.size ∧
      directData.holoMaps[128]!.pairNumbers.size =
        ((holoCoordinates directData).gram 128).dimension := by
  apply holo_shape_of_queries directData 128 1 20
    holo_representative_code128 (by decide)
  · rw [holo_signs_code128]
    decide
  · rw [holo_numbers_code128]
    decide
  · exact holo_gram_dimension001

def mixedNumbers128 : Array Nat := #[3, 275, 547, 819, 1091, 1567, 2043, 2519, 3199, 3879, 201, 473, 745, 1017, 1289, 1765, 2241, 2717, 3397, 4077, 135, 407, 679, 951, 1223, 1699, 2175, 2651, 3331, 4011, 69, 341, 613, 885, 1157, 1633, 2109, 2585, 3265, 3945]
def mixedSigns128 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code128 :
    (directData.mixedMaps[128]!.representative,
      directData.mixedMaps[128]!.pairNumbers,
      directData.mixedMaps[128]!.signs) =
        (1,mixedNumbers128,mixedSigns128) := by
  exact projection_of_list_query directData.mixedMaps 128
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers128,mixedSigns128) (by decide +kernel)

theorem mixed_representative_code128 : directData.mixedMaps[128]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers128 mixedSigns128 mixed_map_data_code128

theorem mixed_numbers_code128 : directData.mixedMaps[128]!.pairNumbers = mixedNumbers128 :=
  map_numbers_of_tuple _ 1 mixedNumbers128 mixedSigns128 mixed_map_data_code128

theorem mixed_signs_code128 : directData.mixedMaps[128]!.signs = mixedSigns128 :=
  map_signs_of_tuple _ 1 mixedNumbers128 mixedSigns128 mixed_map_data_code128

theorem mixed_dimension_code128 :
    ((mixedCoordinates directData).gram 128).dimension = 40 :=
  mixed_dimension_of_queries directData 128 1 40
    mixed_representative_code128 mixed_gram_dimension001

theorem mixed_shape_code128 :
    directData.mixedMaps[128]!.representative < 5 ∧
      directData.mixedMaps[128]!.signs.size = directData.mixedMaps[128]!.pairNumbers.size ∧
      directData.mixedMaps[128]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 128).dimension := by
  apply mixed_shape_of_queries directData 128 1 40
    mixed_representative_code128 (by decide)
  · rw [mixed_signs_code128]
    decide
  · rw [mixed_numbers_code128]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
