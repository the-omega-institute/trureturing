/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code079Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code079 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code079Facts.holo_dimension_code079
   digest: Exact holo_dimension_code079 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers079 : Array Nat := #[602, 1028, 1214]
def holoSigns079 : Array Int := #[1, 1, 1]

theorem holo_map_data_code079 :
    (directData.holoMaps[79]!.representative,
      directData.holoMaps[79]!.pairNumbers,
      directData.holoMaps[79]!.signs) =
        (4,holoNumbers079,holoSigns079) := by
  exact projection_of_list_query directData.holoMaps 79
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers079,holoSigns079) (by decide +kernel)

theorem holo_representative_code079 : directData.holoMaps[79]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers079 holoSigns079 holo_map_data_code079

theorem holo_numbers_code079 : directData.holoMaps[79]!.pairNumbers = holoNumbers079 :=
  map_numbers_of_tuple _ 4 holoNumbers079 holoSigns079 holo_map_data_code079

theorem holo_signs_code079 : directData.holoMaps[79]!.signs = holoSigns079 :=
  map_signs_of_tuple _ 4 holoNumbers079 holoSigns079 holo_map_data_code079

theorem holo_dimension_code079 :
    ((holoCoordinates directData).gram 79).dimension = 3 :=
  holo_dimension_of_queries directData 79 4 3
    holo_representative_code079 holo_gram_dimension004

theorem holo_shape_code079 :
    directData.holoMaps[79]!.representative < 5 ∧
      directData.holoMaps[79]!.signs.size = directData.holoMaps[79]!.pairNumbers.size ∧
      directData.holoMaps[79]!.pairNumbers.size =
        ((holoCoordinates directData).gram 79).dimension := by
  apply holo_shape_of_queries directData 79 4 3
    holo_representative_code079 (by decide)
  · rw [holo_signs_code079]
    decide
  · rw [holo_numbers_code079]
    decide
  · exact holo_gram_dimension004

def mixedNumbers079 : Array Nat := #[647, 1181, 1445, 2567, 2831, 2957]
def mixedSigns079 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code079 :
    (directData.mixedMaps[79]!.representative,
      directData.mixedMaps[79]!.pairNumbers,
      directData.mixedMaps[79]!.signs) =
        (4,mixedNumbers079,mixedSigns079) := by
  exact projection_of_list_query directData.mixedMaps 79
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers079,mixedSigns079) (by decide +kernel)

theorem mixed_representative_code079 : directData.mixedMaps[79]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers079 mixedSigns079 mixed_map_data_code079

theorem mixed_numbers_code079 : directData.mixedMaps[79]!.pairNumbers = mixedNumbers079 :=
  map_numbers_of_tuple _ 4 mixedNumbers079 mixedSigns079 mixed_map_data_code079

theorem mixed_signs_code079 : directData.mixedMaps[79]!.signs = mixedSigns079 :=
  map_signs_of_tuple _ 4 mixedNumbers079 mixedSigns079 mixed_map_data_code079

theorem mixed_dimension_code079 :
    ((mixedCoordinates directData).gram 79).dimension = 6 :=
  mixed_dimension_of_queries directData 79 4 6
    mixed_representative_code079 mixed_gram_dimension004

theorem mixed_shape_code079 :
    directData.mixedMaps[79]!.representative < 5 ∧
      directData.mixedMaps[79]!.signs.size = directData.mixedMaps[79]!.pairNumbers.size ∧
      directData.mixedMaps[79]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 79).dimension := by
  apply mixed_shape_of_queries directData 79 4 6
    mixed_representative_code079 (by decide)
  · rw [mixed_signs_code079]
    decide
  · rw [mixed_numbers_code079]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
