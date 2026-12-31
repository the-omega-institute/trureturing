/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code159Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code159 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code159Facts.holo_dimension_code159
   digest: Exact holo_dimension_code159 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers159 : Array Nat := #[435, 1086, 1179]
def holoSigns159 : Array Int := #[1, 1, 1]

theorem holo_map_data_code159 :
    (directData.holoMaps[159]!.representative,
      directData.holoMaps[159]!.pairNumbers,
      directData.holoMaps[159]!.signs) =
        (4,holoNumbers159,holoSigns159) := by
  exact projection_of_list_query directData.holoMaps 159
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers159,holoSigns159) (by decide +kernel)

theorem holo_representative_code159 : directData.holoMaps[159]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers159 holoSigns159 holo_map_data_code159

theorem holo_numbers_code159 : directData.holoMaps[159]!.pairNumbers = holoNumbers159 :=
  map_numbers_of_tuple _ 4 holoNumbers159 holoSigns159 holo_map_data_code159

theorem holo_signs_code159 : directData.holoMaps[159]!.signs = holoSigns159 :=
  map_signs_of_tuple _ 4 holoNumbers159 holoSigns159 holo_map_data_code159

theorem holo_dimension_code159 :
    ((holoCoordinates directData).gram 159).dimension = 3 :=
  holo_dimension_of_queries directData 159 4 3
    holo_representative_code159 holo_gram_dimension004

theorem holo_shape_code159 :
    directData.holoMaps[159]!.representative < 5 ∧
      directData.holoMaps[159]!.signs.size = directData.holoMaps[159]!.pairNumbers.size ∧
      directData.holoMaps[159]!.pairNumbers.size =
        ((holoCoordinates directData).gram 159).dimension := by
  apply holo_shape_of_queries directData 159 4 3
    holo_representative_code159 (by decide)
  · rw [holo_signs_code159]
    decide
  · rw [holo_numbers_code159]
    decide
  · exact holo_gram_dimension004

def mixedNumbers159 : Array Nat := #[456, 1257, 1389, 3303, 3435, 3624]
def mixedSigns159 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code159 :
    (directData.mixedMaps[159]!.representative,
      directData.mixedMaps[159]!.pairNumbers,
      directData.mixedMaps[159]!.signs) =
        (4,mixedNumbers159,mixedSigns159) := by
  exact projection_of_list_query directData.mixedMaps 159
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers159,mixedSigns159) (by decide +kernel)

theorem mixed_representative_code159 : directData.mixedMaps[159]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers159 mixedSigns159 mixed_map_data_code159

theorem mixed_numbers_code159 : directData.mixedMaps[159]!.pairNumbers = mixedNumbers159 :=
  map_numbers_of_tuple _ 4 mixedNumbers159 mixedSigns159 mixed_map_data_code159

theorem mixed_signs_code159 : directData.mixedMaps[159]!.signs = mixedSigns159 :=
  map_signs_of_tuple _ 4 mixedNumbers159 mixedSigns159 mixed_map_data_code159

theorem mixed_dimension_code159 :
    ((mixedCoordinates directData).gram 159).dimension = 6 :=
  mixed_dimension_of_queries directData 159 4 6
    mixed_representative_code159 mixed_gram_dimension004

theorem mixed_shape_code159 :
    directData.mixedMaps[159]!.representative < 5 ∧
      directData.mixedMaps[159]!.signs.size = directData.mixedMaps[159]!.pairNumbers.size ∧
      directData.mixedMaps[159]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 159).dimension := by
  apply mixed_shape_of_queries directData 159 4 6
    mixed_representative_code159 (by decide)
  · rw [mixed_signs_code159]
    decide
  · rw [mixed_numbers_code159]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
