/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code112Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code112 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code112Facts.holo_dimension_code112
   digest: Exact holo_dimension_code112 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers112 : Array Nat := #[792, 1608, 1803, 1776, 1745, 1572, 1286, 2054, 1991]
def holoSigns112 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code112 :
    (directData.holoMaps[112]!.representative,
      directData.holoMaps[112]!.pairNumbers,
      directData.holoMaps[112]!.signs) =
        (3,holoNumbers112,holoSigns112) := by
  exact projection_of_list_query directData.holoMaps 112
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers112,holoSigns112) (by decide +kernel)

theorem holo_representative_code112 : directData.holoMaps[112]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers112 holoSigns112 holo_map_data_code112

theorem holo_numbers_code112 : directData.holoMaps[112]!.pairNumbers = holoNumbers112 :=
  map_numbers_of_tuple _ 3 holoNumbers112 holoSigns112 holo_map_data_code112

theorem holo_signs_code112 : directData.holoMaps[112]!.signs = holoSigns112 :=
  map_signs_of_tuple _ 3 holoNumbers112 holoSigns112 holo_map_data_code112

theorem holo_dimension_code112 :
    ((holoCoordinates directData).gram 112).dimension = 9 :=
  holo_dimension_of_queries directData 112 3 9
    holo_representative_code112 holo_gram_dimension003

theorem holo_shape_code112 :
    directData.holoMaps[112]!.representative < 5 ∧
      directData.holoMaps[112]!.signs.size = directData.holoMaps[112]!.pairNumbers.size ∧
      directData.holoMaps[112]!.pairNumbers.size =
        ((holoCoordinates directData).gram 112).dimension := by
  apply holo_shape_of_queries directData 112 3 9
    holo_representative_code112 (by decide)
  · rw [holo_signs_code112]
    decide
  · rw [holo_numbers_code112]
    decide
  · exact holo_gram_dimension003

def mixedNumbers112 : Array Nat := #[870, 2073, 2469, 2406, 2340, 2007, 1539, 3855, 4251, 4188, 4122, 4434, 4377, 4317, 3597, 3795, 2937, 3135]
def mixedSigns112 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code112 :
    (directData.mixedMaps[112]!.representative,
      directData.mixedMaps[112]!.pairNumbers,
      directData.mixedMaps[112]!.signs) =
        (3,mixedNumbers112,mixedSigns112) := by
  exact projection_of_list_query directData.mixedMaps 112
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers112,mixedSigns112) (by decide +kernel)

theorem mixed_representative_code112 : directData.mixedMaps[112]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers112 mixedSigns112 mixed_map_data_code112

theorem mixed_numbers_code112 : directData.mixedMaps[112]!.pairNumbers = mixedNumbers112 :=
  map_numbers_of_tuple _ 3 mixedNumbers112 mixedSigns112 mixed_map_data_code112

theorem mixed_signs_code112 : directData.mixedMaps[112]!.signs = mixedSigns112 :=
  map_signs_of_tuple _ 3 mixedNumbers112 mixedSigns112 mixed_map_data_code112

theorem mixed_dimension_code112 :
    ((mixedCoordinates directData).gram 112).dimension = 18 :=
  mixed_dimension_of_queries directData 112 3 18
    mixed_representative_code112 mixed_gram_dimension003

theorem mixed_shape_code112 :
    directData.mixedMaps[112]!.representative < 5 ∧
      directData.mixedMaps[112]!.signs.size = directData.mixedMaps[112]!.pairNumbers.size ∧
      directData.mixedMaps[112]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 112).dimension := by
  apply mixed_shape_of_queries directData 112 3 18
    mixed_representative_code112 (by decide)
  · rw [mixed_signs_code112]
    decide
  · rw [mixed_numbers_code112]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
