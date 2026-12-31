/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code228Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code228 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code228Facts.holo_dimension_code228
   digest: Exact holo_dimension_code228 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers228 : Array Nat := #[230, 533, 701, 646, 590, 477, 919, 1202, 1111]
def holoSigns228 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code228 :
    (directData.holoMaps[228]!.representative,
      directData.holoMaps[228]!.pairNumbers,
      directData.holoMaps[228]!.signs) =
        (3,holoNumbers228,holoSigns228) := by
  exact projection_of_list_query directData.holoMaps 228
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers228,holoSigns228) (by decide +kernel)

theorem holo_representative_code228 : directData.holoMaps[228]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers228 holoSigns228 holo_map_data_code228

theorem holo_numbers_code228 : directData.holoMaps[228]!.pairNumbers = holoNumbers228 :=
  map_numbers_of_tuple _ 3 holoNumbers228 holoSigns228 holo_map_data_code228

theorem holo_signs_code228 : directData.holoMaps[228]!.signs = holoSigns228 :=
  map_signs_of_tuple _ 3 holoNumbers228 holoSigns228 holo_map_data_code228

theorem holo_dimension_code228 :
    ((holoCoordinates directData).gram 228).dimension = 9 :=
  holo_dimension_of_queries directData 228 3 9
    holo_representative_code228 holo_gram_dimension003

theorem holo_shape_code228 :
    directData.holoMaps[228]!.representative < 5 ∧
      directData.holoMaps[228]!.signs.size = directData.holoMaps[228]!.pairNumbers.size ∧
      directData.holoMaps[228]!.pairNumbers.size =
        ((holoCoordinates directData).gram 228).dimension := by
  apply holo_shape_of_queries directData 228 3 9
    holo_representative_code228 (by decide)
  · rw [holo_signs_code228]
    decide
  · rw [holo_numbers_code228]
    decide
  · exact holo_gram_dimension003

def mixedNumbers228 : Array Nat := #[236, 569, 767, 701, 635, 505, 1039, 2021, 2219, 2153, 2087, 2348, 2293, 2419, 1763, 1895, 1301, 1433]
def mixedSigns228 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code228 :
    (directData.mixedMaps[228]!.representative,
      directData.mixedMaps[228]!.pairNumbers,
      directData.mixedMaps[228]!.signs) =
        (3,mixedNumbers228,mixedSigns228) := by
  exact projection_of_list_query directData.mixedMaps 228
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers228,mixedSigns228) (by decide +kernel)

theorem mixed_representative_code228 : directData.mixedMaps[228]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers228 mixedSigns228 mixed_map_data_code228

theorem mixed_numbers_code228 : directData.mixedMaps[228]!.pairNumbers = mixedNumbers228 :=
  map_numbers_of_tuple _ 3 mixedNumbers228 mixedSigns228 mixed_map_data_code228

theorem mixed_signs_code228 : directData.mixedMaps[228]!.signs = mixedSigns228 :=
  map_signs_of_tuple _ 3 mixedNumbers228 mixedSigns228 mixed_map_data_code228

theorem mixed_dimension_code228 :
    ((mixedCoordinates directData).gram 228).dimension = 18 :=
  mixed_dimension_of_queries directData 228 3 18
    mixed_representative_code228 mixed_gram_dimension003

theorem mixed_shape_code228 :
    directData.mixedMaps[228]!.representative < 5 ∧
      directData.mixedMaps[228]!.signs.size = directData.mixedMaps[228]!.pairNumbers.size ∧
      directData.mixedMaps[228]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 228).dimension := by
  apply mixed_shape_of_queries directData 228 3 18
    mixed_representative_code228 (by decide)
  · rw [mixed_signs_code228]
    decide
  · rw [mixed_numbers_code228]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
