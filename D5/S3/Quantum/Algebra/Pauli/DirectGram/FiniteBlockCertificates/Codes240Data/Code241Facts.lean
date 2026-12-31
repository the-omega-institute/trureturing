/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code241Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code241 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code241Facts.holo_dimension_code241
   digest: Exact holo_dimension_code241 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers241 : Array Nat := #[941, 1703, 1796]
def holoSigns241 : Array Int := #[1, 1, 1]

theorem holo_map_data_code241 :
    (directData.holoMaps[241]!.representative,
      directData.holoMaps[241]!.pairNumbers,
      directData.holoMaps[241]!.signs) =
        (4,holoNumbers241,holoSigns241) := by
  exact projection_of_list_query directData.holoMaps 241
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers241,holoSigns241) (by decide +kernel)

theorem holo_representative_code241 : directData.holoMaps[241]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers241 holoSigns241 holo_map_data_code241

theorem holo_numbers_code241 : directData.holoMaps[241]!.pairNumbers = holoNumbers241 :=
  map_numbers_of_tuple _ 4 holoNumbers241 holoSigns241 holo_map_data_code241

theorem holo_signs_code241 : directData.holoMaps[241]!.signs = holoSigns241 :=
  map_signs_of_tuple _ 4 holoNumbers241 holoSigns241 holo_map_data_code241

theorem holo_dimension_code241 :
    ((holoCoordinates directData).gram 241).dimension = 3 :=
  holo_dimension_of_queries directData 241 4 3
    holo_representative_code241 holo_gram_dimension004

theorem holo_shape_code241 :
    directData.holoMaps[241]!.representative < 5 ∧
      directData.holoMaps[241]!.signs.size = directData.holoMaps[241]!.pairNumbers.size ∧
      directData.holoMaps[241]!.pairNumbers.size =
        ((holoCoordinates directData).gram 241).dimension := by
  apply holo_shape_of_queries directData 241 4 3
    holo_representative_code241 (by decide)
  · rw [holo_signs_code241]
    decide
  · rw [holo_numbers_code241]
    decide
  · exact holo_gram_dimension004

def mixedNumbers241 : Array Nat := #[1061, 2264, 2462, 3386, 3584, 3767]
def mixedSigns241 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code241 :
    (directData.mixedMaps[241]!.representative,
      directData.mixedMaps[241]!.pairNumbers,
      directData.mixedMaps[241]!.signs) =
        (4,mixedNumbers241,mixedSigns241) := by
  exact projection_of_list_query directData.mixedMaps 241
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers241,mixedSigns241) (by decide +kernel)

theorem mixed_representative_code241 : directData.mixedMaps[241]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers241 mixedSigns241 mixed_map_data_code241

theorem mixed_numbers_code241 : directData.mixedMaps[241]!.pairNumbers = mixedNumbers241 :=
  map_numbers_of_tuple _ 4 mixedNumbers241 mixedSigns241 mixed_map_data_code241

theorem mixed_signs_code241 : directData.mixedMaps[241]!.signs = mixedSigns241 :=
  map_signs_of_tuple _ 4 mixedNumbers241 mixedSigns241 mixed_map_data_code241

theorem mixed_dimension_code241 :
    ((mixedCoordinates directData).gram 241).dimension = 6 :=
  mixed_dimension_of_queries directData 241 4 6
    mixed_representative_code241 mixed_gram_dimension004

theorem mixed_shape_code241 :
    directData.mixedMaps[241]!.representative < 5 ∧
      directData.mixedMaps[241]!.signs.size = directData.mixedMaps[241]!.pairNumbers.size ∧
      directData.mixedMaps[241]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 241).dimension := by
  apply mixed_shape_of_queries directData 241 4 6
    mixed_representative_code241 (by decide)
  · rw [mixed_signs_code241]
    decide
  · rw [mixed_numbers_code241]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
