/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code253Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code253 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code253Facts.holo_dimension_code253
   digest: Exact holo_dimension_code253 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers253 : Array Nat := #[671, 1668, 1764]
def holoSigns253 : Array Int := #[1, 1, 1]

theorem holo_map_data_code253 :
    (directData.holoMaps[253]!.representative,
      directData.holoMaps[253]!.pairNumbers,
      directData.holoMaps[253]!.signs) =
        (4,holoNumbers253,holoSigns253) := by
  exact projection_of_list_query directData.holoMaps 253
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers253,holoSigns253) (by decide +kernel)

theorem holo_representative_code253 : directData.holoMaps[253]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers253 holoSigns253 holo_map_data_code253

theorem holo_numbers_code253 : directData.holoMaps[253]!.pairNumbers = holoNumbers253 :=
  map_numbers_of_tuple _ 4 holoNumbers253 holoSigns253 holo_map_data_code253

theorem holo_signs_code253 : directData.holoMaps[253]!.signs = holoSigns253 :=
  map_signs_of_tuple _ 4 holoNumbers253 holoSigns253 holo_map_data_code253

theorem holo_dimension_code253 :
    ((holoCoordinates directData).gram 253).dimension = 3 :=
  holo_dimension_of_queries directData 253 4 3
    holo_representative_code253 holo_gram_dimension004

theorem holo_shape_code253 :
    directData.holoMaps[253]!.representative < 5 ∧
      directData.holoMaps[253]!.signs.size = directData.holoMaps[253]!.pairNumbers.size ∧
      directData.holoMaps[253]!.pairNumbers.size =
        ((holoCoordinates directData).gram 253).dimension := by
  apply holo_shape_of_queries directData 253 4 3
    holo_representative_code253 (by decide)
  · rw [holo_signs_code253]
    decide
  · rw [holo_numbers_code253]
    decide
  · exact holo_gram_dimension004

def mixedNumbers253 : Array Nat := #[726, 2196, 2394, 3318, 3516, 3762]
def mixedSigns253 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code253 :
    (directData.mixedMaps[253]!.representative,
      directData.mixedMaps[253]!.pairNumbers,
      directData.mixedMaps[253]!.signs) =
        (4,mixedNumbers253,mixedSigns253) := by
  exact projection_of_list_query directData.mixedMaps 253
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers253,mixedSigns253) (by decide +kernel)

theorem mixed_representative_code253 : directData.mixedMaps[253]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers253 mixedSigns253 mixed_map_data_code253

theorem mixed_numbers_code253 : directData.mixedMaps[253]!.pairNumbers = mixedNumbers253 :=
  map_numbers_of_tuple _ 4 mixedNumbers253 mixedSigns253 mixed_map_data_code253

theorem mixed_signs_code253 : directData.mixedMaps[253]!.signs = mixedSigns253 :=
  map_signs_of_tuple _ 4 mixedNumbers253 mixedSigns253 mixed_map_data_code253

theorem mixed_dimension_code253 :
    ((mixedCoordinates directData).gram 253).dimension = 6 :=
  mixed_dimension_of_queries directData 253 4 6
    mixed_representative_code253 mixed_gram_dimension004

theorem mixed_shape_code253 :
    directData.mixedMaps[253]!.representative < 5 ∧
      directData.mixedMaps[253]!.signs.size = directData.mixedMaps[253]!.pairNumbers.size ∧
      directData.mixedMaps[253]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 253).dimension := by
  apply mixed_shape_of_queries directData 253 4 6
    mixed_representative_code253 (by decide)
  · rw [mixed_signs_code253]
    decide
  · rw [mixed_numbers_code253]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
