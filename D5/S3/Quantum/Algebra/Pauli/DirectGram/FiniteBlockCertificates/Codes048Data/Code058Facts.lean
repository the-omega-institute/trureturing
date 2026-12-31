/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code058Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code058 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code058Facts.holo_dimension_code058
   digest: Exact holo_dimension_code058 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers058 : Array Nat := #[131, 1323, 1365, 1410, 1450, 1052, 1645, 2028, 1860]
def holoSigns058 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code058 :
    (directData.holoMaps[58]!.representative,
      directData.holoMaps[58]!.pairNumbers,
      directData.holoMaps[58]!.signs) =
        (3,holoNumbers058,holoSigns058) := by
  exact projection_of_list_query directData.holoMaps 58
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers058,holoSigns058) (by decide +kernel)

theorem holo_representative_code058 : directData.holoMaps[58]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers058 holoSigns058 holo_map_data_code058

theorem holo_numbers_code058 : directData.holoMaps[58]!.pairNumbers = holoNumbers058 :=
  map_numbers_of_tuple _ 3 holoNumbers058 holoSigns058 holo_map_data_code058

theorem holo_signs_code058 : directData.holoMaps[58]!.signs = holoSigns058 :=
  map_signs_of_tuple _ 3 holoNumbers058 holoSigns058 holo_map_data_code058

theorem holo_dimension_code058 :
    ((holoCoordinates directData).gram 58).dimension = 9 :=
  holo_dimension_of_queries directData 58 3 9
    holo_representative_code058 holo_gram_dimension003

theorem holo_shape_code058 :
    directData.holoMaps[58]!.representative < 5 ∧
      directData.holoMaps[58]!.signs.size = directData.holoMaps[58]!.pairNumbers.size ∧
      directData.holoMaps[58]!.pairNumbers.size =
        ((holoCoordinates directData).gram 58).dimension := by
  apply holo_shape_of_queries directData 58 3 9
    holo_representative_code058 (by decide)
  · rw [holo_signs_code058]
    decide
  · rw [holo_numbers_code058]
    decide
  · exact holo_gram_dimension003

def mixedNumbers058 : Array Nat := #[132, 1599, 1665, 1735, 1801, 1205, 2141, 3843, 3909, 3979, 4045, 4356, 4319, 4439, 3261, 3723, 2601, 3063]
def mixedSigns058 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code058 :
    (directData.mixedMaps[58]!.representative,
      directData.mixedMaps[58]!.pairNumbers,
      directData.mixedMaps[58]!.signs) =
        (3,mixedNumbers058,mixedSigns058) := by
  exact projection_of_list_query directData.mixedMaps 58
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers058,mixedSigns058) (by decide +kernel)

theorem mixed_representative_code058 : directData.mixedMaps[58]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers058 mixedSigns058 mixed_map_data_code058

theorem mixed_numbers_code058 : directData.mixedMaps[58]!.pairNumbers = mixedNumbers058 :=
  map_numbers_of_tuple _ 3 mixedNumbers058 mixedSigns058 mixed_map_data_code058

theorem mixed_signs_code058 : directData.mixedMaps[58]!.signs = mixedSigns058 :=
  map_signs_of_tuple _ 3 mixedNumbers058 mixedSigns058 mixed_map_data_code058

theorem mixed_dimension_code058 :
    ((mixedCoordinates directData).gram 58).dimension = 18 :=
  mixed_dimension_of_queries directData 58 3 18
    mixed_representative_code058 mixed_gram_dimension003

theorem mixed_shape_code058 :
    directData.mixedMaps[58]!.representative < 5 ∧
      directData.mixedMaps[58]!.signs.size = directData.mixedMaps[58]!.pairNumbers.size ∧
      directData.mixedMaps[58]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 58).dimension := by
  apply mixed_shape_of_queries directData 58 3 18
    mixed_representative_code058 (by decide)
  · rw [mixed_signs_code058]
    decide
  · rw [mixed_numbers_code058]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
