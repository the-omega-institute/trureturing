/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code111Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code111 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code111Facts.holo_dimension_code111
   digest: Exact holo_dimension_code111 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers111 : Array Nat := #[603, 1350, 1508]
def holoSigns111 : Array Int := #[1, 1, 1]

theorem holo_map_data_code111 :
    (directData.holoMaps[111]!.representative,
      directData.holoMaps[111]!.pairNumbers,
      directData.holoMaps[111]!.signs) =
        (4,holoNumbers111,holoSigns111) := by
  exact projection_of_list_query directData.holoMaps 111
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers111,holoSigns111) (by decide +kernel)

theorem holo_representative_code111 : directData.holoMaps[111]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers111 holoSigns111 holo_map_data_code111

theorem holo_numbers_code111 : directData.holoMaps[111]!.pairNumbers = holoNumbers111 :=
  map_numbers_of_tuple _ 4 holoNumbers111 holoSigns111 holo_map_data_code111

theorem holo_signs_code111 : directData.holoMaps[111]!.signs = holoSigns111 :=
  map_signs_of_tuple _ 4 holoNumbers111 holoSigns111 holo_map_data_code111

theorem holo_dimension_code111 :
    ((holoCoordinates directData).gram 111).dimension = 3 :=
  holo_dimension_of_queries directData 111 4 3
    holo_representative_code111 holo_gram_dimension004

theorem holo_shape_code111 :
    directData.holoMaps[111]!.representative < 5 ∧
      directData.holoMaps[111]!.signs.size = directData.holoMaps[111]!.pairNumbers.size ∧
      directData.holoMaps[111]!.pairNumbers.size =
        ((holoCoordinates directData).gram 111).dimension := by
  apply holo_shape_of_queries directData 111 4 3
    holo_representative_code111 (by decide)
  · rw [holo_signs_code111]
    decide
  · rw [holo_numbers_code111]
    decide
  · exact holo_gram_dimension004

def mixedNumbers111 : Array Nat := #[648, 1650, 1914, 2574, 2838, 3024]
def mixedSigns111 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code111 :
    (directData.mixedMaps[111]!.representative,
      directData.mixedMaps[111]!.pairNumbers,
      directData.mixedMaps[111]!.signs) =
        (4,mixedNumbers111,mixedSigns111) := by
  exact projection_of_list_query directData.mixedMaps 111
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers111,mixedSigns111) (by decide +kernel)

theorem mixed_representative_code111 : directData.mixedMaps[111]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers111 mixedSigns111 mixed_map_data_code111

theorem mixed_numbers_code111 : directData.mixedMaps[111]!.pairNumbers = mixedNumbers111 :=
  map_numbers_of_tuple _ 4 mixedNumbers111 mixedSigns111 mixed_map_data_code111

theorem mixed_signs_code111 : directData.mixedMaps[111]!.signs = mixedSigns111 :=
  map_signs_of_tuple _ 4 mixedNumbers111 mixedSigns111 mixed_map_data_code111

theorem mixed_dimension_code111 :
    ((mixedCoordinates directData).gram 111).dimension = 6 :=
  mixed_dimension_of_queries directData 111 4 6
    mixed_representative_code111 mixed_gram_dimension004

theorem mixed_shape_code111 :
    directData.mixedMaps[111]!.representative < 5 ∧
      directData.mixedMaps[111]!.signs.size = directData.mixedMaps[111]!.pairNumbers.size ∧
      directData.mixedMaps[111]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 111).dimension := by
  apply mixed_shape_of_queries directData 111 4 6
    mixed_representative_code111 (by decide)
  · rw [mixed_signs_code111]
    decide
  · rw [mixed_numbers_code111]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
