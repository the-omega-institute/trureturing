/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code110Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code110 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code110Facts.holo_dimension_code110
   digest: Exact holo_dimension_code110 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers110 : Array Nat := #[94, 524, 581, 641, 696, 349, 807, 1021, 1207]
def holoSigns110 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code110 :
    (directData.holoMaps[110]!.representative,
      directData.holoMaps[110]!.pairNumbers,
      directData.holoMaps[110]!.signs) =
        (3,holoNumbers110,holoSigns110) := by
  exact projection_of_list_query directData.holoMaps 110
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers110,holoSigns110) (by decide +kernel)

theorem holo_representative_code110 : directData.holoMaps[110]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers110 holoSigns110 holo_map_data_code110

theorem holo_numbers_code110 : directData.holoMaps[110]!.pairNumbers = holoNumbers110 :=
  map_numbers_of_tuple _ 3 holoNumbers110 holoSigns110 holo_map_data_code110

theorem holo_signs_code110 : directData.holoMaps[110]!.signs = holoSigns110 :=
  map_signs_of_tuple _ 3 holoNumbers110 holoSigns110 holo_map_data_code110

theorem holo_dimension_code110 :
    ((holoCoordinates directData).gram 110).dimension = 9 :=
  holo_dimension_of_queries directData 110 3 9
    holo_representative_code110 holo_gram_dimension003

theorem holo_shape_code110 :
    directData.holoMaps[110]!.representative < 5 ∧
      directData.holoMaps[110]!.signs.size = directData.holoMaps[110]!.pairNumbers.size ∧
      directData.holoMaps[110]!.pairNumbers.size =
        ((holoCoordinates directData).gram 110).dimension := by
  apply holo_shape_of_queries directData 110 3 9
    holo_representative_code110 (by decide)
  · rw [holo_signs_code110]
    decide
  · rw [holo_numbers_code110]
    decide
  · exact holo_gram_dimension003

def mixedNumbers110 : Array Nat := #[95, 560, 626, 696, 762, 364, 898, 1550, 1616, 1686, 1752, 1877, 1822, 1948, 1174, 1438, 2098, 2362]
def mixedSigns110 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code110 :
    (directData.mixedMaps[110]!.representative,
      directData.mixedMaps[110]!.pairNumbers,
      directData.mixedMaps[110]!.signs) =
        (3,mixedNumbers110,mixedSigns110) := by
  exact projection_of_list_query directData.mixedMaps 110
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers110,mixedSigns110) (by decide +kernel)

theorem mixed_representative_code110 : directData.mixedMaps[110]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers110 mixedSigns110 mixed_map_data_code110

theorem mixed_numbers_code110 : directData.mixedMaps[110]!.pairNumbers = mixedNumbers110 :=
  map_numbers_of_tuple _ 3 mixedNumbers110 mixedSigns110 mixed_map_data_code110

theorem mixed_signs_code110 : directData.mixedMaps[110]!.signs = mixedSigns110 :=
  map_signs_of_tuple _ 3 mixedNumbers110 mixedSigns110 mixed_map_data_code110

theorem mixed_dimension_code110 :
    ((mixedCoordinates directData).gram 110).dimension = 18 :=
  mixed_dimension_of_queries directData 110 3 18
    mixed_representative_code110 mixed_gram_dimension003

theorem mixed_shape_code110 :
    directData.mixedMaps[110]!.representative < 5 ∧
      directData.mixedMaps[110]!.signs.size = directData.mixedMaps[110]!.pairNumbers.size ∧
      directData.mixedMaps[110]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 110).dimension := by
  apply mixed_shape_of_queries directData 110 3 18
    mixed_representative_code110 (by decide)
  · rw [mixed_signs_code110]
    decide
  · rw [mixed_numbers_code110]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
