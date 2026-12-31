/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code208Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code208 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code208Facts.holo_dimension_code208
   digest: Exact holo_dimension_code208 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers208 : Array Nat := #[258, 786, 942, 891, 839, 732, 503, 1985, 1913]
def holoSigns208 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code208 :
    (directData.holoMaps[208]!.representative,
      directData.holoMaps[208]!.pairNumbers,
      directData.holoMaps[208]!.signs) =
        (3,holoNumbers208,holoSigns208) := by
  exact projection_of_list_query directData.holoMaps 208
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers208,holoSigns208) (by decide +kernel)

theorem holo_representative_code208 : directData.holoMaps[208]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers208 holoSigns208 holo_map_data_code208

theorem holo_numbers_code208 : directData.holoMaps[208]!.pairNumbers = holoNumbers208 :=
  map_numbers_of_tuple _ 3 holoNumbers208 holoSigns208 holo_map_data_code208

theorem holo_signs_code208 : directData.holoMaps[208]!.signs = holoSigns208 :=
  map_signs_of_tuple _ 3 holoNumbers208 holoSigns208 holo_map_data_code208

theorem holo_dimension_code208 :
    ((holoCoordinates directData).gram 208).dimension = 9 :=
  holo_dimension_of_queries directData 208 3 9
    holo_representative_code208 holo_gram_dimension003

theorem holo_shape_code208 :
    directData.holoMaps[208]!.representative < 5 ∧
      directData.holoMaps[208]!.signs.size = directData.holoMaps[208]!.pairNumbers.size ∧
      directData.holoMaps[208]!.pairNumbers.size =
        ((holoCoordinates directData).gram 208).dimension := by
  apply holo_shape_of_queries directData 208 3 9
    holo_representative_code208 (by decide)
  · rw [holo_signs_code208]
    decide
  · rw [holo_numbers_code208]
    decide
  · exact holo_gram_dimension003

def mixedNumbers208 : Array Nat := #[264, 864, 1062, 996, 930, 798, 531, 3834, 4032, 3966, 3900, 4224, 4161, 4098, 3393, 3591, 2733, 2931]
def mixedSigns208 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code208 :
    (directData.mixedMaps[208]!.representative,
      directData.mixedMaps[208]!.pairNumbers,
      directData.mixedMaps[208]!.signs) =
        (3,mixedNumbers208,mixedSigns208) := by
  exact projection_of_list_query directData.mixedMaps 208
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers208,mixedSigns208) (by decide +kernel)

theorem mixed_representative_code208 : directData.mixedMaps[208]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers208 mixedSigns208 mixed_map_data_code208

theorem mixed_numbers_code208 : directData.mixedMaps[208]!.pairNumbers = mixedNumbers208 :=
  map_numbers_of_tuple _ 3 mixedNumbers208 mixedSigns208 mixed_map_data_code208

theorem mixed_signs_code208 : directData.mixedMaps[208]!.signs = mixedSigns208 :=
  map_signs_of_tuple _ 3 mixedNumbers208 mixedSigns208 mixed_map_data_code208

theorem mixed_dimension_code208 :
    ((mixedCoordinates directData).gram 208).dimension = 18 :=
  mixed_dimension_of_queries directData 208 3 18
    mixed_representative_code208 mixed_gram_dimension003

theorem mixed_shape_code208 :
    directData.mixedMaps[208]!.representative < 5 ∧
      directData.mixedMaps[208]!.signs.size = directData.mixedMaps[208]!.pairNumbers.size ∧
      directData.mixedMaps[208]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 208).dimension := by
  apply mixed_shape_of_queries directData 208 3 18
    mixed_representative_code208 (by decide)
  · rw [mixed_signs_code208]
    decide
  · rw [mixed_numbers_code208]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
