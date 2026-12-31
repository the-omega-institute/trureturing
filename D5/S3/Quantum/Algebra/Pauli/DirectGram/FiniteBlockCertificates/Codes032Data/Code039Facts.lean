/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code039Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code039 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code039Facts.holo_dimension_code039
   digest: Exact holo_dimension_code039 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers039 : Array Nat := #[303, 1306, 1468, 1513, 1550, 1176, 1727, 2156, 2206]
def holoSigns039 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code039 :
    (directData.holoMaps[39]!.representative,
      directData.holoMaps[39]!.pairNumbers,
      directData.holoMaps[39]!.signs) =
        (3,holoNumbers039,holoSigns039) := by
  exact projection_of_list_query directData.holoMaps 39
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers039,holoSigns039) (by decide +kernel)

theorem holo_representative_code039 : directData.holoMaps[39]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers039 holoSigns039 holo_map_data_code039

theorem holo_numbers_code039 : directData.holoMaps[39]!.pairNumbers = holoNumbers039 :=
  map_numbers_of_tuple _ 3 holoNumbers039 holoSigns039 holo_map_data_code039

theorem holo_signs_code039 : directData.holoMaps[39]!.signs = holoSigns039 :=
  map_signs_of_tuple _ 3 holoNumbers039 holoSigns039 holo_map_data_code039

theorem holo_dimension_code039 :
    ((holoCoordinates directData).gram 39).dimension = 9 :=
  holo_dimension_of_queries directData 39 3 9
    holo_representative_code039 holo_gram_dimension003

theorem holo_shape_code039 :
    directData.holoMaps[39]!.representative < 5 ∧
      directData.holoMaps[39]!.signs.size = directData.holoMaps[39]!.pairNumbers.size ∧
      directData.holoMaps[39]!.pairNumbers.size =
        ((holoCoordinates directData).gram 39).dimension := by
  apply holo_shape_of_queries directData 39 3 9
    holo_representative_code039 (by decide)
  · rw [holo_signs_code039]
    decide
  · rw [holo_numbers_code039]
    decide
  · exact holo_gram_dimension003

def mixedNumbers039 : Array Nat := #[313, 1582, 1846, 1919, 1985, 1386, 2322, 2506, 2770, 2843, 2909, 3019, 2982, 3102, 3482, 3746, 4142, 4406]
def mixedSigns039 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code039 :
    (directData.mixedMaps[39]!.representative,
      directData.mixedMaps[39]!.pairNumbers,
      directData.mixedMaps[39]!.signs) =
        (3,mixedNumbers039,mixedSigns039) := by
  exact projection_of_list_query directData.mixedMaps 39
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers039,mixedSigns039) (by decide +kernel)

theorem mixed_representative_code039 : directData.mixedMaps[39]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers039 mixedSigns039 mixed_map_data_code039

theorem mixed_numbers_code039 : directData.mixedMaps[39]!.pairNumbers = mixedNumbers039 :=
  map_numbers_of_tuple _ 3 mixedNumbers039 mixedSigns039 mixed_map_data_code039

theorem mixed_signs_code039 : directData.mixedMaps[39]!.signs = mixedSigns039 :=
  map_signs_of_tuple _ 3 mixedNumbers039 mixedSigns039 mixed_map_data_code039

theorem mixed_dimension_code039 :
    ((mixedCoordinates directData).gram 39).dimension = 18 :=
  mixed_dimension_of_queries directData 39 3 18
    mixed_representative_code039 mixed_gram_dimension003

theorem mixed_shape_code039 :
    directData.mixedMaps[39]!.representative < 5 ∧
      directData.mixedMaps[39]!.signs.size = directData.mixedMaps[39]!.pairNumbers.size ∧
      directData.mixedMaps[39]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 39).dimension := by
  apply mixed_shape_of_queries directData 39 3 18
    mixed_representative_code039 (by decide)
  · rw [mixed_signs_code039]
    decide
  · rw [mixed_numbers_code039]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
