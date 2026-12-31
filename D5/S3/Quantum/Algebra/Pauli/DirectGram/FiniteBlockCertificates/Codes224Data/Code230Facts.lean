/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code230Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code230 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code230Facts.holo_dimension_code230
   digest: Exact holo_dimension_code230 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers230 : Array Nat := #[223, 526, 694, 639, 583, 470, 912, 1118, 1209]
def holoSigns230 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code230 :
    (directData.holoMaps[230]!.representative,
      directData.holoMaps[230]!.pairNumbers,
      directData.holoMaps[230]!.signs) =
        (3,holoNumbers230,holoSigns230) := by
  exact projection_of_list_query directData.holoMaps 230
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers230,holoSigns230) (by decide +kernel)

theorem holo_representative_code230 : directData.holoMaps[230]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers230 holoSigns230 holo_map_data_code230

theorem holo_numbers_code230 : directData.holoMaps[230]!.pairNumbers = holoNumbers230 :=
  map_numbers_of_tuple _ 3 holoNumbers230 holoSigns230 holo_map_data_code230

theorem holo_signs_code230 : directData.holoMaps[230]!.signs = holoSigns230 :=
  map_signs_of_tuple _ 3 holoNumbers230 holoSigns230 holo_map_data_code230

theorem holo_dimension_code230 :
    ((holoCoordinates directData).gram 230).dimension = 9 :=
  holo_dimension_of_queries directData 230 3 9
    holo_representative_code230 holo_gram_dimension003

theorem holo_shape_code230 :
    directData.holoMaps[230]!.representative < 5 ∧
      directData.holoMaps[230]!.signs.size = directData.holoMaps[230]!.pairNumbers.size ∧
      directData.holoMaps[230]!.pairNumbers.size =
        ((holoCoordinates directData).gram 230).dimension := by
  apply holo_shape_of_queries directData 230 3 9
    holo_representative_code230 (by decide)
  · rw [holo_signs_code230]
    decide
  · rw [holo_numbers_code230]
    decide
  · exact holo_gram_dimension003

def mixedNumbers230 : Array Nat := #[229, 562, 760, 694, 628, 498, 1032, 1552, 1750, 1684, 1618, 1879, 1824, 1950, 1308, 1440, 2232, 2364]
def mixedSigns230 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code230 :
    (directData.mixedMaps[230]!.representative,
      directData.mixedMaps[230]!.pairNumbers,
      directData.mixedMaps[230]!.signs) =
        (3,mixedNumbers230,mixedSigns230) := by
  exact projection_of_list_query directData.mixedMaps 230
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers230,mixedSigns230) (by decide +kernel)

theorem mixed_representative_code230 : directData.mixedMaps[230]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers230 mixedSigns230 mixed_map_data_code230

theorem mixed_numbers_code230 : directData.mixedMaps[230]!.pairNumbers = mixedNumbers230 :=
  map_numbers_of_tuple _ 3 mixedNumbers230 mixedSigns230 mixed_map_data_code230

theorem mixed_signs_code230 : directData.mixedMaps[230]!.signs = mixedSigns230 :=
  map_signs_of_tuple _ 3 mixedNumbers230 mixedSigns230 mixed_map_data_code230

theorem mixed_dimension_code230 :
    ((mixedCoordinates directData).gram 230).dimension = 18 :=
  mixed_dimension_of_queries directData 230 3 18
    mixed_representative_code230 mixed_gram_dimension003

theorem mixed_shape_code230 :
    directData.mixedMaps[230]!.representative < 5 ∧
      directData.mixedMaps[230]!.signs.size = directData.mixedMaps[230]!.pairNumbers.size ∧
      directData.mixedMaps[230]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 230).dimension := by
  apply mixed_shape_of_queries directData 230 3 18
    mixed_representative_code230 (by decide)
  · rw [mixed_signs_code230]
    decide
  · rw [mixed_numbers_code230]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
