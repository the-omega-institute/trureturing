/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code224Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code224 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code224Facts.holo_dimension_code224
   digest: Exact holo_dimension_code224 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers224 : Array Nat := #[231, 759, 915, 864, 812, 705, 476, 1247, 1112]
def holoSigns224 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code224 :
    (directData.holoMaps[224]!.representative,
      directData.holoMaps[224]!.pairNumbers,
      directData.holoMaps[224]!.signs) =
        (3,holoNumbers224,holoSigns224) := by
  exact projection_of_list_query directData.holoMaps 224
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers224,holoSigns224) (by decide +kernel)

theorem holo_representative_code224 : directData.holoMaps[224]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers224 holoSigns224 holo_map_data_code224

theorem holo_numbers_code224 : directData.holoMaps[224]!.pairNumbers = holoNumbers224 :=
  map_numbers_of_tuple _ 3 holoNumbers224 holoSigns224 holo_map_data_code224

theorem holo_signs_code224 : directData.holoMaps[224]!.signs = holoSigns224 :=
  map_signs_of_tuple _ 3 holoNumbers224 holoSigns224 holo_map_data_code224

theorem holo_dimension_code224 :
    ((holoCoordinates directData).gram 224).dimension = 9 :=
  holo_dimension_of_queries directData 224 3 9
    holo_representative_code224 holo_gram_dimension003

theorem holo_shape_code224 :
    directData.holoMaps[224]!.representative < 5 ∧
      directData.holoMaps[224]!.signs.size = directData.holoMaps[224]!.pairNumbers.size ∧
      directData.holoMaps[224]!.pairNumbers.size =
        ((holoCoordinates directData).gram 224).dimension := by
  apply holo_shape_of_queries directData 224 3 9
    holo_representative_code224 (by decide)
  · rw [holo_signs_code224]
    decide
  · rw [holo_numbers_code224]
    decide
  · exact holo_gram_dimension003

def mixedNumbers224 : Array Nat := #[237, 837, 1035, 969, 903, 771, 504, 2025, 2223, 2157, 2091, 2415, 2352, 2289, 1764, 1962, 1302, 1500]
def mixedSigns224 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code224 :
    (directData.mixedMaps[224]!.representative,
      directData.mixedMaps[224]!.pairNumbers,
      directData.mixedMaps[224]!.signs) =
        (3,mixedNumbers224,mixedSigns224) := by
  exact projection_of_list_query directData.mixedMaps 224
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers224,mixedSigns224) (by decide +kernel)

theorem mixed_representative_code224 : directData.mixedMaps[224]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers224 mixedSigns224 mixed_map_data_code224

theorem mixed_numbers_code224 : directData.mixedMaps[224]!.pairNumbers = mixedNumbers224 :=
  map_numbers_of_tuple _ 3 mixedNumbers224 mixedSigns224 mixed_map_data_code224

theorem mixed_signs_code224 : directData.mixedMaps[224]!.signs = mixedSigns224 :=
  map_signs_of_tuple _ 3 mixedNumbers224 mixedSigns224 mixed_map_data_code224

theorem mixed_dimension_code224 :
    ((mixedCoordinates directData).gram 224).dimension = 18 :=
  mixed_dimension_of_queries directData 224 3 18
    mixed_representative_code224 mixed_gram_dimension003

theorem mixed_shape_code224 :
    directData.mixedMaps[224]!.representative < 5 ∧
      directData.mixedMaps[224]!.signs.size = directData.mixedMaps[224]!.pairNumbers.size ∧
      directData.mixedMaps[224]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 224).dimension := by
  apply mixed_shape_of_queries directData 224 3 18
    mixed_representative_code224 (by decide)
  · rw [mixed_signs_code224]
    decide
  · rw [mixed_numbers_code224]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
