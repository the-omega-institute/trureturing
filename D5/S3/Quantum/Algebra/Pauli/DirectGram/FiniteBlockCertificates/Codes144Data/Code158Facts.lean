/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code158Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code158 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code158Facts.holo_dimension_code158
   digest: Exact holo_dimension_code158 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers158 : Array Nat := #[445, 1096, 1189]
def holoSigns158 : Array Int := #[1, 1, 1]

theorem holo_map_data_code158 :
    (directData.holoMaps[158]!.representative,
      directData.holoMaps[158]!.pairNumbers,
      directData.holoMaps[158]!.signs) =
        (4,holoNumbers158,holoSigns158) := by
  exact projection_of_list_query directData.holoMaps 158
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers158,holoSigns158) (by decide +kernel)

theorem holo_representative_code158 : directData.holoMaps[158]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers158 holoSigns158 holo_map_data_code158

theorem holo_numbers_code158 : directData.holoMaps[158]!.pairNumbers = holoNumbers158 :=
  map_numbers_of_tuple _ 4 holoNumbers158 holoSigns158 holo_map_data_code158

theorem holo_signs_code158 : directData.holoMaps[158]!.signs = holoSigns158 :=
  map_signs_of_tuple _ 4 holoNumbers158 holoSigns158 holo_map_data_code158

theorem holo_dimension_code158 :
    ((holoCoordinates directData).gram 158).dimension = 3 :=
  holo_dimension_of_queries directData 158 4 3
    holo_representative_code158 holo_gram_dimension004

theorem holo_shape_code158 :
    directData.holoMaps[158]!.representative < 5 ∧
      directData.holoMaps[158]!.signs.size = directData.holoMaps[158]!.pairNumbers.size ∧
      directData.holoMaps[158]!.pairNumbers.size =
        ((holoCoordinates directData).gram 158).dimension := by
  apply holo_shape_of_queries directData 158 4 3
    holo_representative_code158 (by decide)
  · rw [holo_signs_code158]
    decide
  · rw [holo_numbers_code158]
    decide
  · exact holo_gram_dimension004

def mixedNumbers158 : Array Nat := #[466, 1267, 1399, 3973, 4105, 4294]
def mixedSigns158 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code158 :
    (directData.mixedMaps[158]!.representative,
      directData.mixedMaps[158]!.pairNumbers,
      directData.mixedMaps[158]!.signs) =
        (4,mixedNumbers158,mixedSigns158) := by
  exact projection_of_list_query directData.mixedMaps 158
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers158,mixedSigns158) (by decide +kernel)

theorem mixed_representative_code158 : directData.mixedMaps[158]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers158 mixedSigns158 mixed_map_data_code158

theorem mixed_numbers_code158 : directData.mixedMaps[158]!.pairNumbers = mixedNumbers158 :=
  map_numbers_of_tuple _ 4 mixedNumbers158 mixedSigns158 mixed_map_data_code158

theorem mixed_signs_code158 : directData.mixedMaps[158]!.signs = mixedSigns158 :=
  map_signs_of_tuple _ 4 mixedNumbers158 mixedSigns158 mixed_map_data_code158

theorem mixed_dimension_code158 :
    ((mixedCoordinates directData).gram 158).dimension = 6 :=
  mixed_dimension_of_queries directData 158 4 6
    mixed_representative_code158 mixed_gram_dimension004

theorem mixed_shape_code158 :
    directData.mixedMaps[158]!.representative < 5 ∧
      directData.mixedMaps[158]!.signs.size = directData.mixedMaps[158]!.pairNumbers.size ∧
      directData.mixedMaps[158]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 158).dimension := by
  apply mixed_shape_of_queries directData 158 4 6
    mixed_representative_code158 (by decide)
  · rw [mixed_signs_code158]
    decide
  · rw [mixed_numbers_code158]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
