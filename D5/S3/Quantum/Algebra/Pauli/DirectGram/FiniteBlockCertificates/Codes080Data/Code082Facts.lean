/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code082Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code082 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code082Facts.holo_dimension_code082
   digest: Exact holo_dimension_code082 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers082 : Array Nat := #[790, 999, 1278, 1237, 1192, 1574, 1811, 2011, 1989]
def holoSigns082 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code082 :
    (directData.holoMaps[82]!.representative,
      directData.holoMaps[82]!.pairNumbers,
      directData.holoMaps[82]!.signs) =
        (3,holoNumbers082,holoSigns082) := by
  exact projection_of_list_query directData.holoMaps 82
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers082,holoSigns082) (by decide +kernel)

theorem holo_representative_code082 : directData.holoMaps[82]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers082 holoSigns082 holo_map_data_code082

theorem holo_numbers_code082 : directData.holoMaps[82]!.pairNumbers = holoNumbers082 :=
  map_numbers_of_tuple _ 3 holoNumbers082 holoSigns082 holo_map_data_code082

theorem holo_signs_code082 : directData.holoMaps[82]!.signs = holoSigns082 :=
  map_signs_of_tuple _ 3 holoNumbers082 holoSigns082 holo_map_data_code082

theorem holo_dimension_code082 :
    ((holoCoordinates directData).gram 82).dimension = 9 :=
  holo_dimension_of_queries directData 82 3 9
    holo_representative_code082 holo_gram_dimension003

theorem holo_shape_code082 :
    directData.holoMaps[82]!.representative < 5 ∧
      directData.holoMaps[82]!.signs.size = directData.holoMaps[82]!.pairNumbers.size ∧
      directData.holoMaps[82]!.pairNumbers.size =
        ((holoCoordinates directData).gram 82).dimension := by
  apply holo_shape_of_queries directData 82 3 9
    holo_representative_code082 (by decide)
  · rw [holo_signs_code082]
    decide
  · rw [holo_numbers_code082]
    decide
  · exact holo_gram_dimension003

def mixedNumbers082 : Array Nat := #[868, 1135, 1531, 1468, 1402, 2009, 2477, 3841, 4237, 4174, 4108, 4300, 4391, 4451, 3595, 3661, 2935, 3001]
def mixedSigns082 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code082 :
    (directData.mixedMaps[82]!.representative,
      directData.mixedMaps[82]!.pairNumbers,
      directData.mixedMaps[82]!.signs) =
        (3,mixedNumbers082,mixedSigns082) := by
  exact projection_of_list_query directData.mixedMaps 82
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers082,mixedSigns082) (by decide +kernel)

theorem mixed_representative_code082 : directData.mixedMaps[82]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers082 mixedSigns082 mixed_map_data_code082

theorem mixed_numbers_code082 : directData.mixedMaps[82]!.pairNumbers = mixedNumbers082 :=
  map_numbers_of_tuple _ 3 mixedNumbers082 mixedSigns082 mixed_map_data_code082

theorem mixed_signs_code082 : directData.mixedMaps[82]!.signs = mixedSigns082 :=
  map_signs_of_tuple _ 3 mixedNumbers082 mixedSigns082 mixed_map_data_code082

theorem mixed_dimension_code082 :
    ((mixedCoordinates directData).gram 82).dimension = 18 :=
  mixed_dimension_of_queries directData 82 3 18
    mixed_representative_code082 mixed_gram_dimension003

theorem mixed_shape_code082 :
    directData.mixedMaps[82]!.representative < 5 ∧
      directData.mixedMaps[82]!.signs.size = directData.mixedMaps[82]!.pairNumbers.size ∧
      directData.mixedMaps[82]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 82).dimension := by
  apply mixed_shape_of_queries directData 82 3 18
    mixed_representative_code082 (by decide)
  · rw [mixed_signs_code082]
    decide
  · rw [mixed_numbers_code082]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
