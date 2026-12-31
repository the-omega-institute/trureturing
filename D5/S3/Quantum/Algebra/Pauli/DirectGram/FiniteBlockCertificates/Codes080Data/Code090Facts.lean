/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code090Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code090 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code090Facts.holo_dimension_code090
   digest: Exact holo_dimension_code090 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers090 : Array Nat := #[844, 1049, 1279]
def holoSigns090 : Array Int := #[1, 1, 1]

theorem holo_map_data_code090 :
    (directData.holoMaps[90]!.representative,
      directData.holoMaps[90]!.pairNumbers,
      directData.holoMaps[90]!.signs) =
        (4,holoNumbers090,holoSigns090) := by
  exact projection_of_list_query directData.holoMaps 90
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers090,holoSigns090) (by decide +kernel)

theorem holo_representative_code090 : directData.holoMaps[90]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers090 holoSigns090 holo_map_data_code090

theorem holo_numbers_code090 : directData.holoMaps[90]!.pairNumbers = holoNumbers090 :=
  map_numbers_of_tuple _ 4 holoNumbers090 holoSigns090 holo_map_data_code090

theorem holo_signs_code090 : directData.holoMaps[90]!.signs = holoSigns090 :=
  map_signs_of_tuple _ 4 holoNumbers090 holoSigns090 holo_map_data_code090

theorem holo_dimension_code090 :
    ((holoCoordinates directData).gram 90).dimension = 3 :=
  holo_dimension_of_queries directData 90 4 3
    holo_representative_code090 holo_gram_dimension004

theorem holo_shape_code090 :
    directData.holoMaps[90]!.representative < 5 ∧
      directData.holoMaps[90]!.signs.size = directData.holoMaps[90]!.pairNumbers.size ∧
      directData.holoMaps[90]!.pairNumbers.size =
        ((holoCoordinates directData).gram 90).dimension := by
  apply holo_shape_of_queries directData 90 4 3
    holo_representative_code090 (by decide)
  · rw [holo_signs_code090]
    decide
  · rw [holo_numbers_code090]
    decide
  · exact holo_gram_dimension004

def mixedNumbers090 : Array Nat := #[935, 1202, 1532, 3908, 4238, 4301]
def mixedSigns090 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code090 :
    (directData.mixedMaps[90]!.representative,
      directData.mixedMaps[90]!.pairNumbers,
      directData.mixedMaps[90]!.signs) =
        (4,mixedNumbers090,mixedSigns090) := by
  exact projection_of_list_query directData.mixedMaps 90
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers090,mixedSigns090) (by decide +kernel)

theorem mixed_representative_code090 : directData.mixedMaps[90]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers090 mixedSigns090 mixed_map_data_code090

theorem mixed_numbers_code090 : directData.mixedMaps[90]!.pairNumbers = mixedNumbers090 :=
  map_numbers_of_tuple _ 4 mixedNumbers090 mixedSigns090 mixed_map_data_code090

theorem mixed_signs_code090 : directData.mixedMaps[90]!.signs = mixedSigns090 :=
  map_signs_of_tuple _ 4 mixedNumbers090 mixedSigns090 mixed_map_data_code090

theorem mixed_dimension_code090 :
    ((mixedCoordinates directData).gram 90).dimension = 6 :=
  mixed_dimension_of_queries directData 90 4 6
    mixed_representative_code090 mixed_gram_dimension004

theorem mixed_shape_code090 :
    directData.mixedMaps[90]!.representative < 5 ∧
      directData.mixedMaps[90]!.signs.size = directData.mixedMaps[90]!.pairNumbers.size ∧
      directData.mixedMaps[90]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 90).dimension := by
  apply mixed_shape_of_queries directData 90 4 6
    mixed_representative_code090 (by decide)
  · rw [mixed_signs_code090]
    decide
  · rw [mixed_numbers_code090]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
