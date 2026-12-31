/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/FactsPart01.holo_map_data_code235
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers235 : Array Nat := #[878, 1393, 1547]
def holoSigns235 : Array Int := #[1, 1, 1]

theorem holo_map_data_code235 :
    (directData.holoMaps[235]!.representative,
      directData.holoMaps[235]!.pairNumbers,
      directData.holoMaps[235]!.signs) =
        (4,holoNumbers235,holoSigns235) := by
  exact projection_of_list_query directData.holoMaps 235
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers235,holoSigns235) (by decide +kernel)

theorem holo_representative_code235 : directData.holoMaps[235]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers235 holoSigns235 holo_map_data_code235

theorem holo_numbers_code235 : directData.holoMaps[235]!.pairNumbers = holoNumbers235 :=
  map_numbers_of_tuple _ 4 holoNumbers235 holoSigns235 holo_map_data_code235

theorem holo_signs_code235 : directData.holoMaps[235]!.signs = holoSigns235 :=
  map_signs_of_tuple _ 4 holoNumbers235 holoSigns235 holo_map_data_code235

theorem holo_dimension_code235 :
    ((holoCoordinates directData).gram 235).dimension = 3 :=
  holo_dimension_of_queries directData 235 4 3
    holo_representative_code235 holo_gram_dimension004

theorem holo_shape_code235 :
    directData.holoMaps[235]!.representative < 5 ∧
      directData.holoMaps[235]!.signs.size = directData.holoMaps[235]!.pairNumbers.size ∧
      directData.holoMaps[235]!.pairNumbers.size =
        ((holoCoordinates directData).gram 235).dimension := by
  apply holo_shape_of_queries directData 235 4 3
    holo_representative_code235 (by decide)
  · rw [holo_signs_code235]
    decide
  · rw [holo_numbers_code235]
    decide
  · exact holo_gram_dimension004

def mixedNumbers235 : Array Nat := #[983, 1718, 1982, 2642, 2906, 3029]
def mixedSigns235 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code235 :
    (directData.mixedMaps[235]!.representative,
      directData.mixedMaps[235]!.pairNumbers,
      directData.mixedMaps[235]!.signs) =
        (4,mixedNumbers235,mixedSigns235) := by
  exact projection_of_list_query directData.mixedMaps 235
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers235,mixedSigns235) (by decide +kernel)

theorem mixed_representative_code235 : directData.mixedMaps[235]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers235 mixedSigns235 mixed_map_data_code235

theorem mixed_numbers_code235 : directData.mixedMaps[235]!.pairNumbers = mixedNumbers235 :=
  map_numbers_of_tuple _ 4 mixedNumbers235 mixedSigns235 mixed_map_data_code235

theorem mixed_signs_code235 : directData.mixedMaps[235]!.signs = mixedSigns235 :=
  map_signs_of_tuple _ 4 mixedNumbers235 mixedSigns235 mixed_map_data_code235

theorem mixed_dimension_code235 :
    ((mixedCoordinates directData).gram 235).dimension = 6 :=
  mixed_dimension_of_queries directData 235 4 6
    mixed_representative_code235 mixed_gram_dimension004

theorem mixed_shape_code235 :
    directData.mixedMaps[235]!.representative < 5 ∧
      directData.mixedMaps[235]!.signs.size = directData.mixedMaps[235]!.pairNumbers.size ∧
      directData.mixedMaps[235]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 235).dimension := by
  apply mixed_shape_of_queries directData 235 4 6
    mixed_representative_code235 (by decide)
  · rw [mixed_signs_code235]
    decide
  · rw [mixed_numbers_code235]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers236 : Array Nat := #[166, 532, 645, 591, 702, 417, 867, 1201, 1063]
def holoSigns236 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code236 :
    (directData.holoMaps[236]!.representative,
      directData.holoMaps[236]!.pairNumbers,
      directData.holoMaps[236]!.signs) =
        (3,holoNumbers236,holoSigns236) := by
  exact projection_of_list_query directData.holoMaps 236
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers236,holoSigns236) (by decide +kernel)

theorem holo_representative_code236 : directData.holoMaps[236]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers236 holoSigns236 holo_map_data_code236

theorem holo_numbers_code236 : directData.holoMaps[236]!.pairNumbers = holoNumbers236 :=
  map_numbers_of_tuple _ 3 holoNumbers236 holoSigns236 holo_map_data_code236

theorem holo_signs_code236 : directData.holoMaps[236]!.signs = holoSigns236 :=
  map_signs_of_tuple _ 3 holoNumbers236 holoSigns236 holo_map_data_code236

theorem holo_dimension_code236 :
    ((holoCoordinates directData).gram 236).dimension = 9 :=
  holo_dimension_of_queries directData 236 3 9
    holo_representative_code236 holo_gram_dimension003

theorem holo_shape_code236 :
    directData.holoMaps[236]!.representative < 5 ∧
      directData.holoMaps[236]!.signs.size = directData.holoMaps[236]!.pairNumbers.size ∧
      directData.holoMaps[236]!.pairNumbers.size =
        ((holoCoordinates directData).gram 236).dimension := by
  apply holo_shape_of_queries directData 236 3 9
    holo_representative_code236 (by decide)
  · rw [holo_signs_code236]
    decide
  · rw [holo_numbers_code236]
    decide
  · exact holo_gram_dimension003

def mixedNumbers236 : Array Nat := #[169, 568, 700, 636, 768, 438, 972, 2020, 2152, 2088, 2220, 2347, 2292, 2418, 1696, 1894, 1234, 1432]
def mixedSigns236 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code236 :
    (directData.mixedMaps[236]!.representative,
      directData.mixedMaps[236]!.pairNumbers,
      directData.mixedMaps[236]!.signs) =
        (3,mixedNumbers236,mixedSigns236) := by
  exact projection_of_list_query directData.mixedMaps 236
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers236,mixedSigns236) (by decide +kernel)

theorem mixed_representative_code236 : directData.mixedMaps[236]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers236 mixedSigns236 mixed_map_data_code236

theorem mixed_numbers_code236 : directData.mixedMaps[236]!.pairNumbers = mixedNumbers236 :=
  map_numbers_of_tuple _ 3 mixedNumbers236 mixedSigns236 mixed_map_data_code236

theorem mixed_signs_code236 : directData.mixedMaps[236]!.signs = mixedSigns236 :=
  map_signs_of_tuple _ 3 mixedNumbers236 mixedSigns236 mixed_map_data_code236

theorem mixed_dimension_code236 :
    ((mixedCoordinates directData).gram 236).dimension = 18 :=
  mixed_dimension_of_queries directData 236 3 18
    mixed_representative_code236 mixed_gram_dimension003

theorem mixed_shape_code236 :
    directData.mixedMaps[236]!.representative < 5 ∧
      directData.mixedMaps[236]!.signs.size = directData.mixedMaps[236]!.pairNumbers.size ∧
      directData.mixedMaps[236]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 236).dimension := by
  apply mixed_shape_of_queries directData 236 3 18
    mixed_representative_code236 (by decide)
  · rw [mixed_signs_code236]
    decide
  · rw [mixed_numbers_code236]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers237 : Array Nat := #[661, 1658, 1754]
def holoSigns237 : Array Int := #[1, 1, 1]

theorem holo_map_data_code237 :
    (directData.holoMaps[237]!.representative,
      directData.holoMaps[237]!.pairNumbers,
      directData.holoMaps[237]!.signs) =
        (4,holoNumbers237,holoSigns237) := by
  exact projection_of_list_query directData.holoMaps 237
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers237,holoSigns237) (by decide +kernel)

theorem holo_representative_code237 : directData.holoMaps[237]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers237 holoSigns237 holo_map_data_code237

theorem holo_numbers_code237 : directData.holoMaps[237]!.pairNumbers = holoNumbers237 :=
  map_numbers_of_tuple _ 4 holoNumbers237 holoSigns237 holo_map_data_code237

theorem holo_signs_code237 : directData.holoMaps[237]!.signs = holoSigns237 :=
  map_signs_of_tuple _ 4 holoNumbers237 holoSigns237 holo_map_data_code237

theorem holo_dimension_code237 :
    ((holoCoordinates directData).gram 237).dimension = 3 :=
  holo_dimension_of_queries directData 237 4 3
    holo_representative_code237 holo_gram_dimension004

theorem holo_shape_code237 :
    directData.holoMaps[237]!.representative < 5 ∧
      directData.holoMaps[237]!.signs.size = directData.holoMaps[237]!.pairNumbers.size ∧
      directData.holoMaps[237]!.pairNumbers.size =
        ((holoCoordinates directData).gram 237).dimension := by
  apply holo_shape_of_queries directData 237 4 3
    holo_representative_code237 (by decide)
  · rw [holo_signs_code237]
    decide
  · rw [holo_numbers_code237]
    decide
  · exact holo_gram_dimension004

def mixedNumbers237 : Array Nat := #[716, 2186, 2384, 2648, 2846, 3092]
def mixedSigns237 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code237 :
    (directData.mixedMaps[237]!.representative,
      directData.mixedMaps[237]!.pairNumbers,
      directData.mixedMaps[237]!.signs) =
        (4,mixedNumbers237,mixedSigns237) := by
  exact projection_of_list_query directData.mixedMaps 237
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers237,mixedSigns237) (by decide +kernel)

theorem mixed_representative_code237 : directData.mixedMaps[237]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers237 mixedSigns237 mixed_map_data_code237

theorem mixed_numbers_code237 : directData.mixedMaps[237]!.pairNumbers = mixedNumbers237 :=
  map_numbers_of_tuple _ 4 mixedNumbers237 mixedSigns237 mixed_map_data_code237

theorem mixed_signs_code237 : directData.mixedMaps[237]!.signs = mixedSigns237 :=
  map_signs_of_tuple _ 4 mixedNumbers237 mixedSigns237 mixed_map_data_code237

theorem mixed_dimension_code237 :
    ((mixedCoordinates directData).gram 237).dimension = 6 :=
  mixed_dimension_of_queries directData 237 4 6
    mixed_representative_code237 mixed_gram_dimension004

theorem mixed_shape_code237 :
    directData.mixedMaps[237]!.representative < 5 ∧
      directData.mixedMaps[237]!.signs.size = directData.mixedMaps[237]!.pairNumbers.size ∧
      directData.mixedMaps[237]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 237).dimension := by
  apply mixed_shape_of_queries directData 237 4 6
    mixed_representative_code237 (by decide)
  · rw [mixed_signs_code237]
    decide
  · rw [mixed_numbers_code237]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers238 : Array Nat := #[159, 525, 638, 584, 695, 410, 860, 1070, 1208]
def holoSigns238 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code238 :
    (directData.holoMaps[238]!.representative,
      directData.holoMaps[238]!.pairNumbers,
      directData.holoMaps[238]!.signs) =
        (3,holoNumbers238,holoSigns238) := by
  exact projection_of_list_query directData.holoMaps 238
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers238,holoSigns238) (by decide +kernel)

theorem holo_representative_code238 : directData.holoMaps[238]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers238 holoSigns238 holo_map_data_code238

theorem holo_numbers_code238 : directData.holoMaps[238]!.pairNumbers = holoNumbers238 :=
  map_numbers_of_tuple _ 3 holoNumbers238 holoSigns238 holo_map_data_code238

theorem holo_signs_code238 : directData.holoMaps[238]!.signs = holoSigns238 :=
  map_signs_of_tuple _ 3 holoNumbers238 holoSigns238 holo_map_data_code238

theorem holo_dimension_code238 :
    ((holoCoordinates directData).gram 238).dimension = 9 :=
  holo_dimension_of_queries directData 238 3 9
    holo_representative_code238 holo_gram_dimension003

theorem holo_shape_code238 :
    directData.holoMaps[238]!.representative < 5 ∧
      directData.holoMaps[238]!.signs.size = directData.holoMaps[238]!.pairNumbers.size ∧
      directData.holoMaps[238]!.pairNumbers.size =
        ((holoCoordinates directData).gram 238).dimension := by
  apply holo_shape_of_queries directData 238 3 9
    holo_representative_code238 (by decide)
  · rw [holo_signs_code238]
    decide
  · rw [holo_numbers_code238]
    decide
  · exact holo_gram_dimension003

def mixedNumbers238 : Array Nat := #[162, 561, 693, 629, 761, 431, 965, 1551, 1683, 1619, 1751, 1878, 1823, 1949, 1241, 1439, 2165, 2363]
def mixedSigns238 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code238 :
    (directData.mixedMaps[238]!.representative,
      directData.mixedMaps[238]!.pairNumbers,
      directData.mixedMaps[238]!.signs) =
        (3,mixedNumbers238,mixedSigns238) := by
  exact projection_of_list_query directData.mixedMaps 238
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers238,mixedSigns238) (by decide +kernel)

theorem mixed_representative_code238 : directData.mixedMaps[238]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers238 mixedSigns238 mixed_map_data_code238

theorem mixed_numbers_code238 : directData.mixedMaps[238]!.pairNumbers = mixedNumbers238 :=
  map_numbers_of_tuple _ 3 mixedNumbers238 mixedSigns238 mixed_map_data_code238

theorem mixed_signs_code238 : directData.mixedMaps[238]!.signs = mixedSigns238 :=
  map_signs_of_tuple _ 3 mixedNumbers238 mixedSigns238 mixed_map_data_code238

theorem mixed_dimension_code238 :
    ((mixedCoordinates directData).gram 238).dimension = 18 :=
  mixed_dimension_of_queries directData 238 3 18
    mixed_representative_code238 mixed_gram_dimension003

theorem mixed_shape_code238 :
    directData.mixedMaps[238]!.representative < 5 ∧
      directData.mixedMaps[238]!.signs.size = directData.mixedMaps[238]!.pairNumbers.size ∧
      directData.mixedMaps[238]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 238).dimension := by
  apply mixed_shape_of_queries directData 238 3 18
    mixed_representative_code238 (by decide)
  · rw [mixed_signs_code238]
    decide
  · rw [mixed_numbers_code238]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers239 : Array Nat := #[660, 1392, 1509]
def holoSigns239 : Array Int := #[1, 1, 1]

theorem holo_map_data_code239 :
    (directData.holoMaps[239]!.representative,
      directData.holoMaps[239]!.pairNumbers,
      directData.holoMaps[239]!.signs) =
        (4,holoNumbers239,holoSigns239) := by
  exact projection_of_list_query directData.holoMaps 239
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers239,holoSigns239) (by decide +kernel)

theorem holo_representative_code239 : directData.holoMaps[239]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers239 holoSigns239 holo_map_data_code239

theorem holo_numbers_code239 : directData.holoMaps[239]!.pairNumbers = holoNumbers239 :=
  map_numbers_of_tuple _ 4 holoNumbers239 holoSigns239 holo_map_data_code239

theorem holo_signs_code239 : directData.holoMaps[239]!.signs = holoSigns239 :=
  map_signs_of_tuple _ 4 holoNumbers239 holoSigns239 holo_map_data_code239

theorem holo_dimension_code239 :
    ((holoCoordinates directData).gram 239).dimension = 3 :=
  holo_dimension_of_queries directData 239 4 3
    holo_representative_code239 holo_gram_dimension004

theorem holo_shape_code239 :
    directData.holoMaps[239]!.representative < 5 ∧
      directData.holoMaps[239]!.signs.size = directData.holoMaps[239]!.pairNumbers.size ∧
      directData.holoMaps[239]!.pairNumbers.size =
        ((holoCoordinates directData).gram 239).dimension := by
  apply holo_shape_of_queries directData 239 4 3
    holo_representative_code239 (by decide)
  · rw [holo_signs_code239]
    decide
  · rw [holo_numbers_code239]
    decide
  · exact holo_gram_dimension004

def mixedNumbers239 : Array Nat := #[715, 1717, 1915, 2641, 2839, 3025]
def mixedSigns239 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code239 :
    (directData.mixedMaps[239]!.representative,
      directData.mixedMaps[239]!.pairNumbers,
      directData.mixedMaps[239]!.signs) =
        (4,mixedNumbers239,mixedSigns239) := by
  exact projection_of_list_query directData.mixedMaps 239
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers239,mixedSigns239) (by decide +kernel)

theorem mixed_representative_code239 : directData.mixedMaps[239]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers239 mixedSigns239 mixed_map_data_code239

theorem mixed_numbers_code239 : directData.mixedMaps[239]!.pairNumbers = mixedNumbers239 :=
  map_numbers_of_tuple _ 4 mixedNumbers239 mixedSigns239 mixed_map_data_code239

theorem mixed_signs_code239 : directData.mixedMaps[239]!.signs = mixedSigns239 :=
  map_signs_of_tuple _ 4 mixedNumbers239 mixedSigns239 mixed_map_data_code239

theorem mixed_dimension_code239 :
    ((mixedCoordinates directData).gram 239).dimension = 6 :=
  mixed_dimension_of_queries directData 239 4 6
    mixed_representative_code239 mixed_gram_dimension004

theorem mixed_shape_code239 :
    directData.mixedMaps[239]!.representative < 5 ∧
      directData.mixedMaps[239]!.signs.size = directData.mixedMaps[239]!.pairNumbers.size ∧
      directData.mixedMaps[239]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 239).dimension := by
  apply mixed_shape_of_queries directData 239 4 6
    mixed_representative_code239 (by decide)
  · rw [mixed_signs_code239]
    decide
  · rw [mixed_numbers_code239]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
