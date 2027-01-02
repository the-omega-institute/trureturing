/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/FactsPart01.holo_map_data_code139
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers139 : Array Nat := #[175, 975, 1072, 1026, 1121, 1396, 1661, 2122, 2192]
def holoSigns139 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code139 :
    (directData.holoMaps[139]!.representative,
      directData.holoMaps[139]!.pairNumbers,
      directData.holoMaps[139]!.signs) =
        (3,holoNumbers139,holoSigns139) := by
  exact projection_of_list_query directData.holoMaps 139
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers139,holoSigns139) (by decide +kernel)

theorem holo_representative_code139 : directData.holoMaps[139]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers139 holoSigns139 holo_map_data_code139

theorem holo_numbers_code139 : directData.holoMaps[139]!.pairNumbers = holoNumbers139 :=
  map_numbers_of_tuple _ 3 holoNumbers139 holoSigns139 holo_map_data_code139

theorem holo_signs_code139 : directData.holoMaps[139]!.signs = holoSigns139 :=
  map_signs_of_tuple _ 3 holoNumbers139 holoSigns139 holo_map_data_code139

theorem holo_dimension_code139 :
    ((holoCoordinates directData).gram 139).dimension = 9 :=
  holo_dimension_of_queries directData 139 3 9
    holo_representative_code139 holo_gram_dimension003

theorem holo_shape_code139 :
    directData.holoMaps[139]!.representative < 5 ∧
      directData.holoMaps[139]!.signs.size = directData.holoMaps[139]!.pairNumbers.size ∧
      directData.holoMaps[139]!.pairNumbers.size =
        ((holoCoordinates directData).gram 139).dimension := by
  apply holo_shape_of_queries directData 139 3 9
    holo_representative_code139 (by decide)
  · rw [holo_signs_code139]
    decide
  · rw [holo_numbers_code139]
    decide
  · exact holo_gram_dimension003

def mixedNumbers139 : Array Nat := #[178, 1111, 1243, 1179, 1311, 1721, 2189, 2497, 2629, 2565, 2697, 2950, 3047, 3107, 3347, 3677, 4007, 4337]
def mixedSigns139 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code139 :
    (directData.mixedMaps[139]!.representative,
      directData.mixedMaps[139]!.pairNumbers,
      directData.mixedMaps[139]!.signs) =
        (3,mixedNumbers139,mixedSigns139) := by
  exact projection_of_list_query directData.mixedMaps 139
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers139,mixedSigns139) (by decide +kernel)

theorem mixed_representative_code139 : directData.mixedMaps[139]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers139 mixedSigns139 mixed_map_data_code139

theorem mixed_numbers_code139 : directData.mixedMaps[139]!.pairNumbers = mixedNumbers139 :=
  map_numbers_of_tuple _ 3 mixedNumbers139 mixedSigns139 mixed_map_data_code139

theorem mixed_signs_code139 : directData.mixedMaps[139]!.signs = mixedSigns139 :=
  map_signs_of_tuple _ 3 mixedNumbers139 mixedSigns139 mixed_map_data_code139

theorem mixed_dimension_code139 :
    ((mixedCoordinates directData).gram 139).dimension = 18 :=
  mixed_dimension_of_queries directData 139 3 18
    mixed_representative_code139 mixed_gram_dimension003

theorem mixed_shape_code139 :
    directData.mixedMaps[139]!.representative < 5 ∧
      directData.mixedMaps[139]!.signs.size = directData.mixedMaps[139]!.pairNumbers.size ∧
      directData.mixedMaps[139]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 139).dimension := by
  apply mixed_shape_of_queries directData 139 3 18
    mixed_representative_code139 (by decide)
  · rw [mixed_signs_code139]
    decide
  · rw [mixed_numbers_code139]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers140 : Array Nat := #[6, 135, 1055, 1377, 1650, 1874, 2109, 2244, 73, 200, 514, 627, 573, 684]
def holoSigns140 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code140 :
    (directData.holoMaps[140]!.representative,
      directData.holoMaps[140]!.pairNumbers,
      directData.holoMaps[140]!.signs) =
        (2,holoNumbers140,holoSigns140) := by
  exact projection_of_list_query directData.holoMaps 140
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers140,holoSigns140) (by decide +kernel)

theorem holo_representative_code140 : directData.holoMaps[140]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers140 holoSigns140 holo_map_data_code140

theorem holo_numbers_code140 : directData.holoMaps[140]!.pairNumbers = holoNumbers140 :=
  map_numbers_of_tuple _ 2 holoNumbers140 holoSigns140 holo_map_data_code140

theorem holo_signs_code140 : directData.holoMaps[140]!.signs = holoSigns140 :=
  map_signs_of_tuple _ 2 holoNumbers140 holoSigns140 holo_map_data_code140

theorem holo_dimension_code140 :
    ((holoCoordinates directData).gram 140).dimension = 14 :=
  holo_dimension_of_queries directData 140 2 14
    holo_representative_code140 holo_gram_dimension002

theorem holo_shape_code140 :
    directData.holoMaps[140]!.representative < 5 ∧
      directData.holoMaps[140]!.signs.size = directData.holoMaps[140]!.pairNumbers.size ∧
      directData.holoMaps[140]!.pairNumbers.size =
        ((holoCoordinates directData).gram 140).dimension := by
  apply holo_shape_of_queries directData 140 2 14
    holo_representative_code140 (by decide)
  · rw [holo_signs_code140]
    decide
  · rw [holo_numbers_code140]
    decide
  · exact holo_gram_dimension002

def mixedNumbers140 : Array Nat := #[6, 138, 1226, 1702, 2178, 2654, 3334, 4014, 74, 206, 270, 1358, 1834, 2310, 2786, 3466, 4146, 402, 338, 470, 550, 682, 618, 750, 814, 946, 882, 1014]
def mixedSigns140 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code140 :
    (directData.mixedMaps[140]!.representative,
      directData.mixedMaps[140]!.pairNumbers,
      directData.mixedMaps[140]!.signs) =
        (2,mixedNumbers140,mixedSigns140) := by
  exact projection_of_list_query directData.mixedMaps 140
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers140,mixedSigns140) (by decide +kernel)

theorem mixed_representative_code140 : directData.mixedMaps[140]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers140 mixedSigns140 mixed_map_data_code140

theorem mixed_numbers_code140 : directData.mixedMaps[140]!.pairNumbers = mixedNumbers140 :=
  map_numbers_of_tuple _ 2 mixedNumbers140 mixedSigns140 mixed_map_data_code140

theorem mixed_signs_code140 : directData.mixedMaps[140]!.signs = mixedSigns140 :=
  map_signs_of_tuple _ 2 mixedNumbers140 mixedSigns140 mixed_map_data_code140

theorem mixed_dimension_code140 :
    ((mixedCoordinates directData).gram 140).dimension = 28 :=
  mixed_dimension_of_queries directData 140 2 28
    mixed_representative_code140 mixed_gram_dimension002

theorem mixed_shape_code140 :
    directData.mixedMaps[140]!.representative < 5 ∧
      directData.mixedMaps[140]!.signs.size = directData.mixedMaps[140]!.pairNumbers.size ∧
      directData.mixedMaps[140]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 140).dimension := by
  apply mixed_shape_of_queries directData 140 2 28
    mixed_representative_code140 (by decide)
  · rw [mixed_signs_code140]
    decide
  · rw [mixed_numbers_code140]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers141 : Array Nat := #[172, 297, 418, 360, 479, 658, 875, 2119, 2150]
def holoSigns141 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code141 :
    (directData.holoMaps[141]!.representative,
      directData.holoMaps[141]!.pairNumbers,
      directData.holoMaps[141]!.signs) =
        (3,holoNumbers141,holoSigns141) := by
  exact projection_of_list_query directData.holoMaps 141
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers141,holoSigns141) (by decide +kernel)

theorem holo_representative_code141 : directData.holoMaps[141]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers141 holoSigns141 holo_map_data_code141

theorem holo_numbers_code141 : directData.holoMaps[141]!.pairNumbers = holoNumbers141 :=
  map_numbers_of_tuple _ 3 holoNumbers141 holoSigns141 holo_map_data_code141

theorem holo_signs_code141 : directData.holoMaps[141]!.signs = holoSigns141 :=
  map_signs_of_tuple _ 3 holoNumbers141 holoSigns141 holo_map_data_code141

theorem holo_dimension_code141 :
    ((holoCoordinates directData).gram 141).dimension = 9 :=
  holo_dimension_of_queries directData 141 3 9
    holo_representative_code141 holo_gram_dimension003

theorem holo_shape_code141 :
    directData.holoMaps[141]!.representative < 5 ∧
      directData.holoMaps[141]!.signs.size = directData.holoMaps[141]!.pairNumbers.size ∧
      directData.holoMaps[141]!.pairNumbers.size =
        ((holoCoordinates directData).gram 141).dimension := by
  apply holo_shape_of_queries directData 141 3 9
    holo_representative_code141 (by decide)
  · rw [holo_signs_code141]
    decide
  · rw [holo_numbers_code141]
    decide
  · exact holo_gram_dimension003

def mixedNumbers141 : Array Nat := #[175, 307, 439, 375, 507, 713, 980, 2485, 2617, 2553, 2685, 2749, 2828, 2891, 3344, 3476, 4004, 4136]
def mixedSigns141 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code141 :
    (directData.mixedMaps[141]!.representative,
      directData.mixedMaps[141]!.pairNumbers,
      directData.mixedMaps[141]!.signs) =
        (3,mixedNumbers141,mixedSigns141) := by
  exact projection_of_list_query directData.mixedMaps 141
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers141,mixedSigns141) (by decide +kernel)

theorem mixed_representative_code141 : directData.mixedMaps[141]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers141 mixedSigns141 mixed_map_data_code141

theorem mixed_numbers_code141 : directData.mixedMaps[141]!.pairNumbers = mixedNumbers141 :=
  map_numbers_of_tuple _ 3 mixedNumbers141 mixedSigns141 mixed_map_data_code141

theorem mixed_signs_code141 : directData.mixedMaps[141]!.signs = mixedSigns141 :=
  map_signs_of_tuple _ 3 mixedNumbers141 mixedSigns141 mixed_map_data_code141

theorem mixed_dimension_code141 :
    ((mixedCoordinates directData).gram 141).dimension = 18 :=
  mixed_dimension_of_queries directData 141 3 18
    mixed_representative_code141 mixed_gram_dimension003

theorem mixed_shape_code141 :
    directData.mixedMaps[141]!.representative < 5 ∧
      directData.mixedMaps[141]!.signs.size = directData.mixedMaps[141]!.pairNumbers.size ∧
      directData.mixedMaps[141]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 141).dimension := by
  apply mixed_shape_of_queries directData 141 3 18
    mixed_representative_code141 (by decide)
  · rw [mixed_signs_code141]
    decide
  · rw [mixed_numbers_code141]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers142 : Array Nat := #[151, 276, 397, 339, 458, 637, 854, 1384, 1463]
def holoSigns142 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code142 :
    (directData.holoMaps[142]!.representative,
      directData.holoMaps[142]!.pairNumbers,
      directData.holoMaps[142]!.signs) =
        (3,holoNumbers142,holoSigns142) := by
  exact projection_of_list_query directData.holoMaps 142
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers142,holoSigns142) (by decide +kernel)

theorem holo_representative_code142 : directData.holoMaps[142]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers142 holoSigns142 holo_map_data_code142

theorem holo_numbers_code142 : directData.holoMaps[142]!.pairNumbers = holoNumbers142 :=
  map_numbers_of_tuple _ 3 holoNumbers142 holoSigns142 holo_map_data_code142

theorem holo_signs_code142 : directData.holoMaps[142]!.signs = holoSigns142 :=
  map_signs_of_tuple _ 3 holoNumbers142 holoSigns142 holo_map_data_code142

theorem holo_dimension_code142 :
    ((holoCoordinates directData).gram 142).dimension = 9 :=
  holo_dimension_of_queries directData 142 3 9
    holo_representative_code142 holo_gram_dimension003

theorem holo_shape_code142 :
    directData.holoMaps[142]!.representative < 5 ∧
      directData.holoMaps[142]!.signs.size = directData.holoMaps[142]!.pairNumbers.size ∧
      directData.holoMaps[142]!.pairNumbers.size =
        ((holoCoordinates directData).gram 142).dimension := by
  apply holo_shape_of_queries directData 142 3 9
    holo_representative_code142 (by decide)
  · rw [holo_signs_code142]
    decide
  · rw [holo_numbers_code142]
    decide
  · exact holo_gram_dimension003

def mixedNumbers142 : Array Nat := #[154, 286, 418, 354, 486, 692, 959, 1078, 1210, 1146, 1278, 1342, 1421, 1484, 1709, 1841, 2171, 2303]
def mixedSigns142 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code142 :
    (directData.mixedMaps[142]!.representative,
      directData.mixedMaps[142]!.pairNumbers,
      directData.mixedMaps[142]!.signs) =
        (3,mixedNumbers142,mixedSigns142) := by
  exact projection_of_list_query directData.mixedMaps 142
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers142,mixedSigns142) (by decide +kernel)

theorem mixed_representative_code142 : directData.mixedMaps[142]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers142 mixedSigns142 mixed_map_data_code142

theorem mixed_numbers_code142 : directData.mixedMaps[142]!.pairNumbers = mixedNumbers142 :=
  map_numbers_of_tuple _ 3 mixedNumbers142 mixedSigns142 mixed_map_data_code142

theorem mixed_signs_code142 : directData.mixedMaps[142]!.signs = mixedSigns142 :=
  map_signs_of_tuple _ 3 mixedNumbers142 mixedSigns142 mixed_map_data_code142

theorem mixed_dimension_code142 :
    ((mixedCoordinates directData).gram 142).dimension = 18 :=
  mixed_dimension_of_queries directData 142 3 18
    mixed_representative_code142 mixed_gram_dimension003

theorem mixed_shape_code142 :
    directData.mixedMaps[142]!.representative < 5 ∧
      directData.mixedMaps[142]!.signs.size = directData.mixedMaps[142]!.pairNumbers.size ∧
      directData.mixedMaps[142]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 142).dimension := by
  apply mixed_shape_of_queries directData 142 3 18
    mixed_representative_code142 (by decide)
  · rw [mixed_signs_code142]
    decide
  · rw [mixed_numbers_code142]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers143 : Array Nat := #[425, 1076, 1169]
def holoSigns143 : Array Int := #[1, 1, 1]

theorem holo_map_data_code143 :
    (directData.holoMaps[143]!.representative,
      directData.holoMaps[143]!.pairNumbers,
      directData.holoMaps[143]!.signs) =
        (4,holoNumbers143,holoSigns143) := by
  exact projection_of_list_query directData.holoMaps 143
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers143,holoSigns143) (by decide +kernel)

theorem holo_representative_code143 : directData.holoMaps[143]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers143 holoSigns143 holo_map_data_code143

theorem holo_numbers_code143 : directData.holoMaps[143]!.pairNumbers = holoNumbers143 :=
  map_numbers_of_tuple _ 4 holoNumbers143 holoSigns143 holo_map_data_code143

theorem holo_signs_code143 : directData.holoMaps[143]!.signs = holoSigns143 :=
  map_signs_of_tuple _ 4 holoNumbers143 holoSigns143 holo_map_data_code143

theorem holo_dimension_code143 :
    ((holoCoordinates directData).gram 143).dimension = 3 :=
  holo_dimension_of_queries directData 143 4 3
    holo_representative_code143 holo_gram_dimension004

theorem holo_shape_code143 :
    directData.holoMaps[143]!.representative < 5 ∧
      directData.holoMaps[143]!.signs.size = directData.holoMaps[143]!.pairNumbers.size ∧
      directData.holoMaps[143]!.pairNumbers.size =
        ((holoCoordinates directData).gram 143).dimension := by
  apply holo_shape_of_queries directData 143 4 3
    holo_representative_code143 (by decide)
  · rw [holo_signs_code143]
    decide
  · rw [holo_numbers_code143]
    decide
  · exact holo_gram_dimension004

def mixedNumbers143 : Array Nat := #[446, 1247, 1379, 2633, 2765, 2954]
def mixedSigns143 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code143 :
    (directData.mixedMaps[143]!.representative,
      directData.mixedMaps[143]!.pairNumbers,
      directData.mixedMaps[143]!.signs) =
        (4,mixedNumbers143,mixedSigns143) := by
  exact projection_of_list_query directData.mixedMaps 143
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers143,mixedSigns143) (by decide +kernel)

theorem mixed_representative_code143 : directData.mixedMaps[143]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers143 mixedSigns143 mixed_map_data_code143

theorem mixed_numbers_code143 : directData.mixedMaps[143]!.pairNumbers = mixedNumbers143 :=
  map_numbers_of_tuple _ 4 mixedNumbers143 mixedSigns143 mixed_map_data_code143

theorem mixed_signs_code143 : directData.mixedMaps[143]!.signs = mixedSigns143 :=
  map_signs_of_tuple _ 4 mixedNumbers143 mixedSigns143 mixed_map_data_code143

theorem mixed_dimension_code143 :
    ((mixedCoordinates directData).gram 143).dimension = 6 :=
  mixed_dimension_of_queries directData 143 4 6
    mixed_representative_code143 mixed_gram_dimension004

theorem mixed_shape_code143 :
    directData.mixedMaps[143]!.representative < 5 ∧
      directData.mixedMaps[143]!.signs.size = directData.mixedMaps[143]!.pairNumbers.size ∧
      directData.mixedMaps[143]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 143).dimension := by
  apply mixed_shape_of_queries directData 143 4 6
    mixed_representative_code143 (by decide)
  · rw [mixed_signs_code143]
    decide
  · rw [mixed_numbers_code143]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
