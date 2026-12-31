/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code078Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code078 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code078Facts.holo_dimension_code078
   digest: Exact holo_dimension_code078 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers078 : Array Nat := #[87, 517, 574, 634, 689, 342, 800, 1343, 1501]
def holoSigns078 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code078 :
    (directData.holoMaps[78]!.representative,
      directData.holoMaps[78]!.pairNumbers,
      directData.holoMaps[78]!.signs) =
        (3,holoNumbers078,holoSigns078) := by
  exact projection_of_list_query directData.holoMaps 78
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers078,holoSigns078) (by decide +kernel)

theorem holo_representative_code078 : directData.holoMaps[78]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers078 holoSigns078 holo_map_data_code078

theorem holo_numbers_code078 : directData.holoMaps[78]!.pairNumbers = holoNumbers078 :=
  map_numbers_of_tuple _ 3 holoNumbers078 holoSigns078 holo_map_data_code078

theorem holo_signs_code078 : directData.holoMaps[78]!.signs = holoSigns078 :=
  map_signs_of_tuple _ 3 holoNumbers078 holoSigns078 holo_map_data_code078

theorem holo_dimension_code078 :
    ((holoCoordinates directData).gram 78).dimension = 9 :=
  holo_dimension_of_queries directData 78 3 9
    holo_representative_code078 holo_gram_dimension003

theorem holo_shape_code078 :
    directData.holoMaps[78]!.representative < 5 ∧
      directData.holoMaps[78]!.signs.size = directData.holoMaps[78]!.pairNumbers.size ∧
      directData.holoMaps[78]!.pairNumbers.size =
        ((holoCoordinates directData).gram 78).dimension := by
  apply holo_shape_of_queries directData 78 3 9
    holo_representative_code078 (by decide)
  · rw [holo_signs_code078]
    decide
  · rw [holo_numbers_code078]
    decide
  · exact holo_gram_dimension003

def mixedNumbers078 : Array Nat := #[88, 553, 619, 689, 755, 357, 891, 1081, 1147, 1217, 1283, 1408, 1353, 1479, 1643, 1907, 2105, 2369]
def mixedSigns078 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code078 :
    (directData.mixedMaps[78]!.representative,
      directData.mixedMaps[78]!.pairNumbers,
      directData.mixedMaps[78]!.signs) =
        (3,mixedNumbers078,mixedSigns078) := by
  exact projection_of_list_query directData.mixedMaps 78
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers078,mixedSigns078) (by decide +kernel)

theorem mixed_representative_code078 : directData.mixedMaps[78]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers078 mixedSigns078 mixed_map_data_code078

theorem mixed_numbers_code078 : directData.mixedMaps[78]!.pairNumbers = mixedNumbers078 :=
  map_numbers_of_tuple _ 3 mixedNumbers078 mixedSigns078 mixed_map_data_code078

theorem mixed_signs_code078 : directData.mixedMaps[78]!.signs = mixedSigns078 :=
  map_signs_of_tuple _ 3 mixedNumbers078 mixedSigns078 mixed_map_data_code078

theorem mixed_dimension_code078 :
    ((mixedCoordinates directData).gram 78).dimension = 18 :=
  mixed_dimension_of_queries directData 78 3 18
    mixed_representative_code078 mixed_gram_dimension003

theorem mixed_shape_code078 :
    directData.mixedMaps[78]!.representative < 5 ∧
      directData.mixedMaps[78]!.signs.size = directData.mixedMaps[78]!.pairNumbers.size ∧
      directData.mixedMaps[78]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 78).dimension := by
  apply mixed_shape_of_queries directData 78 3 18
    mixed_representative_code078 (by decide)
  · rw [mixed_signs_code078]
    decide
  · rw [mixed_numbers_code078]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
