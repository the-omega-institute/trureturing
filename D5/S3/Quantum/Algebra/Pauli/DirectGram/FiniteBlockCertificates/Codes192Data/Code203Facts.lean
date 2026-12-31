/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code203Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code203 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code203Facts.holo_dimension_code203
   digest: Exact holo_dimension_code203 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers203 : Array Nat := #[877, 1078, 1260]
def holoSigns203 : Array Int := #[1, 1, 1]

theorem holo_map_data_code203 :
    (directData.holoMaps[203]!.representative,
      directData.holoMaps[203]!.pairNumbers,
      directData.holoMaps[203]!.signs) =
        (4,holoNumbers203,holoSigns203) := by
  exact projection_of_list_query directData.holoMaps 203
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers203,holoSigns203) (by decide +kernel)

theorem holo_representative_code203 : directData.holoMaps[203]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers203 holoSigns203 holo_map_data_code203

theorem holo_numbers_code203 : directData.holoMaps[203]!.pairNumbers = holoNumbers203 :=
  map_numbers_of_tuple _ 4 holoNumbers203 holoSigns203 holo_map_data_code203

theorem holo_signs_code203 : directData.holoMaps[203]!.signs = holoSigns203 :=
  map_signs_of_tuple _ 4 holoNumbers203 holoSigns203 holo_map_data_code203

theorem holo_dimension_code203 :
    ((holoCoordinates directData).gram 203).dimension = 3 :=
  holo_dimension_of_queries directData 203 4 3
    holo_representative_code203 holo_gram_dimension004

theorem holo_shape_code203 :
    directData.holoMaps[203]!.representative < 5 ∧
      directData.holoMaps[203]!.signs.size = directData.holoMaps[203]!.pairNumbers.size ∧
      directData.holoMaps[203]!.pairNumbers.size =
        ((holoCoordinates directData).gram 203).dimension := by
  apply holo_shape_of_queries directData 203 4 3
    holo_representative_code203 (by decide)
  · rw [holo_signs_code203]
    decide
  · rw [holo_numbers_code203]
    decide
  · exact holo_gram_dimension004

def mixedNumbers203 : Array Nat := #[982, 1249, 1513, 2635, 2899, 2962]
def mixedSigns203 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code203 :
    (directData.mixedMaps[203]!.representative,
      directData.mixedMaps[203]!.pairNumbers,
      directData.mixedMaps[203]!.signs) =
        (4,mixedNumbers203,mixedSigns203) := by
  exact projection_of_list_query directData.mixedMaps 203
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers203,mixedSigns203) (by decide +kernel)

theorem mixed_representative_code203 : directData.mixedMaps[203]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers203 mixedSigns203 mixed_map_data_code203

theorem mixed_numbers_code203 : directData.mixedMaps[203]!.pairNumbers = mixedNumbers203 :=
  map_numbers_of_tuple _ 4 mixedNumbers203 mixedSigns203 mixed_map_data_code203

theorem mixed_signs_code203 : directData.mixedMaps[203]!.signs = mixedSigns203 :=
  map_signs_of_tuple _ 4 mixedNumbers203 mixedSigns203 mixed_map_data_code203

theorem mixed_dimension_code203 :
    ((mixedCoordinates directData).gram 203).dimension = 6 :=
  mixed_dimension_of_queries directData 203 4 6
    mixed_representative_code203 mixed_gram_dimension004

theorem mixed_shape_code203 :
    directData.mixedMaps[203]!.representative < 5 ∧
      directData.mixedMaps[203]!.signs.size = directData.mixedMaps[203]!.pairNumbers.size ∧
      directData.mixedMaps[203]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 203).dimension := by
  apply mixed_shape_of_queries directData 203 4 6
    mixed_representative_code203 (by decide)
  · rw [mixed_signs_code203]
    decide
  · rw [mixed_numbers_code203]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
