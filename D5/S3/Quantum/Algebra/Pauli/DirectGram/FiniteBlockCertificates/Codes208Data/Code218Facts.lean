/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code218Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code218 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code218Facts.holo_dimension_code218
   digest: Exact holo_dimension_code218 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers218 : Array Nat := #[897, 1098, 1280]
def holoSigns218 : Array Int := #[1, 1, 1]

theorem holo_map_data_code218 :
    (directData.holoMaps[218]!.representative,
      directData.holoMaps[218]!.pairNumbers,
      directData.holoMaps[218]!.signs) =
        (4,holoNumbers218,holoSigns218) := by
  exact projection_of_list_query directData.holoMaps 218
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers218,holoSigns218) (by decide +kernel)

theorem holo_representative_code218 : directData.holoMaps[218]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers218 holoSigns218 holo_map_data_code218

theorem holo_numbers_code218 : directData.holoMaps[218]!.pairNumbers = holoNumbers218 :=
  map_numbers_of_tuple _ 4 holoNumbers218 holoSigns218 holo_map_data_code218

theorem holo_signs_code218 : directData.holoMaps[218]!.signs = holoSigns218 :=
  map_signs_of_tuple _ 4 holoNumbers218 holoSigns218 holo_map_data_code218

theorem holo_dimension_code218 :
    ((holoCoordinates directData).gram 218).dimension = 3 :=
  holo_dimension_of_queries directData 218 4 3
    holo_representative_code218 holo_gram_dimension004

theorem holo_shape_code218 :
    directData.holoMaps[218]!.representative < 5 ∧
      directData.holoMaps[218]!.signs.size = directData.holoMaps[218]!.pairNumbers.size ∧
      directData.holoMaps[218]!.pairNumbers.size =
        ((holoCoordinates directData).gram 218).dimension := by
  apply holo_shape_of_queries directData 218 4 3
    holo_representative_code218 (by decide)
  · rw [holo_signs_code218]
    decide
  · rw [holo_numbers_code218]
    decide
  · exact holo_gram_dimension004

def mixedNumbers218 : Array Nat := #[1002, 1269, 1533, 3975, 4239, 4302]
def mixedSigns218 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code218 :
    (directData.mixedMaps[218]!.representative,
      directData.mixedMaps[218]!.pairNumbers,
      directData.mixedMaps[218]!.signs) =
        (4,mixedNumbers218,mixedSigns218) := by
  exact projection_of_list_query directData.mixedMaps 218
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers218,mixedSigns218) (by decide +kernel)

theorem mixed_representative_code218 : directData.mixedMaps[218]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers218 mixedSigns218 mixed_map_data_code218

theorem mixed_numbers_code218 : directData.mixedMaps[218]!.pairNumbers = mixedNumbers218 :=
  map_numbers_of_tuple _ 4 mixedNumbers218 mixedSigns218 mixed_map_data_code218

theorem mixed_signs_code218 : directData.mixedMaps[218]!.signs = mixedSigns218 :=
  map_signs_of_tuple _ 4 mixedNumbers218 mixedSigns218 mixed_map_data_code218

theorem mixed_dimension_code218 :
    ((mixedCoordinates directData).gram 218).dimension = 6 :=
  mixed_dimension_of_queries directData 218 4 6
    mixed_representative_code218 mixed_gram_dimension004

theorem mixed_shape_code218 :
    directData.mixedMaps[218]!.representative < 5 ∧
      directData.mixedMaps[218]!.signs.size = directData.mixedMaps[218]!.pairNumbers.size ∧
      directData.mixedMaps[218]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 218).dimension := by
  apply mixed_shape_of_queries directData 218 4 6
    mixed_representative_code218 (by decide)
  · rw [mixed_signs_code218]
    decide
  · rw [mixed_numbers_code218]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
