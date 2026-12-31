/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code196Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code196 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code196Facts.holo_dimension_code196
   digest: Exact holo_dimension_code196 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers196 : Array Nat := #[11, 203, 1104, 1419, 1685, 1902, 2127, 2252, 140, 76, 273, 453, 394, 334]
def holoSigns196 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code196 :
    (directData.holoMaps[196]!.representative,
      directData.holoMaps[196]!.pairNumbers,
      directData.holoMaps[196]!.signs) =
        (2,holoNumbers196,holoSigns196) := by
  exact projection_of_list_query directData.holoMaps 196
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers196,holoSigns196) (by decide +kernel)

theorem holo_representative_code196 : directData.holoMaps[196]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers196 holoSigns196 holo_map_data_code196

theorem holo_numbers_code196 : directData.holoMaps[196]!.pairNumbers = holoNumbers196 :=
  map_numbers_of_tuple _ 2 holoNumbers196 holoSigns196 holo_map_data_code196

theorem holo_signs_code196 : directData.holoMaps[196]!.signs = holoSigns196 :=
  map_signs_of_tuple _ 2 holoNumbers196 holoSigns196 holo_map_data_code196

theorem holo_dimension_code196 :
    ((holoCoordinates directData).gram 196).dimension = 14 :=
  holo_dimension_of_queries directData 196 2 14
    holo_representative_code196 holo_gram_dimension002

theorem holo_shape_code196 :
    directData.holoMaps[196]!.representative < 5 ∧
      directData.holoMaps[196]!.signs.size = directData.holoMaps[196]!.pairNumbers.size ∧
      directData.holoMaps[196]!.pairNumbers.size =
        ((holoCoordinates directData).gram 196).dimension := by
  apply holo_shape_of_queries directData 196 2 14
    holo_representative_code196 (by decide)
  · rw [holo_signs_code196]
    decide
  · rw [holo_numbers_code196]
    decide
  · exact holo_gram_dimension002

def mixedNumbers196 : Array Nat := #[11, 209, 1294, 1770, 2246, 2722, 3402, 4082, 143, 77, 539, 1426, 1902, 2378, 2854, 3534, 4214, 737, 671, 605, 283, 481, 415, 349, 811, 1009, 943, 877]
def mixedSigns196 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code196 :
    (directData.mixedMaps[196]!.representative,
      directData.mixedMaps[196]!.pairNumbers,
      directData.mixedMaps[196]!.signs) =
        (2,mixedNumbers196,mixedSigns196) := by
  exact projection_of_list_query directData.mixedMaps 196
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers196,mixedSigns196) (by decide +kernel)

theorem mixed_representative_code196 : directData.mixedMaps[196]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers196 mixedSigns196 mixed_map_data_code196

theorem mixed_numbers_code196 : directData.mixedMaps[196]!.pairNumbers = mixedNumbers196 :=
  map_numbers_of_tuple _ 2 mixedNumbers196 mixedSigns196 mixed_map_data_code196

theorem mixed_signs_code196 : directData.mixedMaps[196]!.signs = mixedSigns196 :=
  map_signs_of_tuple _ 2 mixedNumbers196 mixedSigns196 mixed_map_data_code196

theorem mixed_dimension_code196 :
    ((mixedCoordinates directData).gram 196).dimension = 28 :=
  mixed_dimension_of_queries directData 196 2 28
    mixed_representative_code196 mixed_gram_dimension002

theorem mixed_shape_code196 :
    directData.mixedMaps[196]!.representative < 5 ∧
      directData.mixedMaps[196]!.signs.size = directData.mixedMaps[196]!.pairNumbers.size ∧
      directData.mixedMaps[196]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 196).dimension := by
  apply mixed_shape_of_queries directData 196 2 28
    mixed_representative_code196 (by decide)
  · rw [mixed_signs_code196]
    decide
  · rw [mixed_numbers_code196]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
