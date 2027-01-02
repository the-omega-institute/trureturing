/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/FactsPart00.holo_map_data_code128
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers128 : Array Nat := #[3, 265, 511, 741, 955, 1291, 1578, 1816, 2071, 2226, 68, 326, 568, 794, 1004, 1333, 1613, 1844, 2089, 2234]
def holoSigns128 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code128 :
    (directData.holoMaps[128]!.representative,
      directData.holoMaps[128]!.pairNumbers,
      directData.holoMaps[128]!.signs) =
        (1,holoNumbers128,holoSigns128) := by
  exact projection_of_list_query directData.holoMaps 128
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers128,holoSigns128) (by decide +kernel)

theorem holo_representative_code128 : directData.holoMaps[128]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers128 holoSigns128 holo_map_data_code128

theorem holo_numbers_code128 : directData.holoMaps[128]!.pairNumbers = holoNumbers128 :=
  map_numbers_of_tuple _ 1 holoNumbers128 holoSigns128 holo_map_data_code128

theorem holo_signs_code128 : directData.holoMaps[128]!.signs = holoSigns128 :=
  map_signs_of_tuple _ 1 holoNumbers128 holoSigns128 holo_map_data_code128

theorem holo_dimension_code128 :
    ((holoCoordinates directData).gram 128).dimension = 20 :=
  holo_dimension_of_queries directData 128 1 20
    holo_representative_code128 holo_gram_dimension001

theorem holo_shape_code128 :
    directData.holoMaps[128]!.representative < 5 ∧
      directData.holoMaps[128]!.signs.size = directData.holoMaps[128]!.pairNumbers.size ∧
      directData.holoMaps[128]!.pairNumbers.size =
        ((holoCoordinates directData).gram 128).dimension := by
  apply holo_shape_of_queries directData 128 1 20
    holo_representative_code128 (by decide)
  · rw [holo_signs_code128]
    decide
  · rw [holo_numbers_code128]
    decide
  · exact holo_gram_dimension001

def mixedNumbers128 : Array Nat := #[3, 275, 547, 819, 1091, 1567, 2043, 2519, 3199, 3879, 201, 473, 745, 1017, 1289, 1765, 2241, 2717, 3397, 4077, 135, 407, 679, 951, 1223, 1699, 2175, 2651, 3331, 4011, 69, 341, 613, 885, 1157, 1633, 2109, 2585, 3265, 3945]
def mixedSigns128 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code128 :
    (directData.mixedMaps[128]!.representative,
      directData.mixedMaps[128]!.pairNumbers,
      directData.mixedMaps[128]!.signs) =
        (1,mixedNumbers128,mixedSigns128) := by
  exact projection_of_list_query directData.mixedMaps 128
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers128,mixedSigns128) (by decide +kernel)

theorem mixed_representative_code128 : directData.mixedMaps[128]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers128 mixedSigns128 mixed_map_data_code128

theorem mixed_numbers_code128 : directData.mixedMaps[128]!.pairNumbers = mixedNumbers128 :=
  map_numbers_of_tuple _ 1 mixedNumbers128 mixedSigns128 mixed_map_data_code128

theorem mixed_signs_code128 : directData.mixedMaps[128]!.signs = mixedSigns128 :=
  map_signs_of_tuple _ 1 mixedNumbers128 mixedSigns128 mixed_map_data_code128

theorem mixed_dimension_code128 :
    ((mixedCoordinates directData).gram 128).dimension = 40 :=
  mixed_dimension_of_queries directData 128 1 40
    mixed_representative_code128 mixed_gram_dimension001

theorem mixed_shape_code128 :
    directData.mixedMaps[128]!.representative < 5 ∧
      directData.mixedMaps[128]!.signs.size = directData.mixedMaps[128]!.pairNumbers.size ∧
      directData.mixedMaps[128]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 128).dimension := by
  apply mixed_shape_of_queries directData 128 1 40
    mixed_representative_code128 (by decide)
  · rw [mixed_signs_code128]
    decide
  · rw [mixed_numbers_code128]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers129 : Array Nat := #[40, 232, 482, 713, 928, 1127, 1436, 1696, 169, 105, 2081, 2132, 2116, 2099]
def holoSigns129 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code129 :
    (directData.holoMaps[129]!.representative,
      directData.holoMaps[129]!.pairNumbers,
      directData.holoMaps[129]!.signs) =
        (2,holoNumbers129,holoSigns129) := by
  exact projection_of_list_query directData.holoMaps 129
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers129,holoSigns129) (by decide +kernel)

theorem holo_representative_code129 : directData.holoMaps[129]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers129 holoSigns129 holo_map_data_code129

theorem holo_numbers_code129 : directData.holoMaps[129]!.pairNumbers = holoNumbers129 :=
  map_numbers_of_tuple _ 2 holoNumbers129 holoSigns129 holo_map_data_code129

theorem holo_signs_code129 : directData.holoMaps[129]!.signs = holoSigns129 :=
  map_signs_of_tuple _ 2 holoNumbers129 holoSigns129 holo_map_data_code129

theorem holo_dimension_code129 :
    ((holoCoordinates directData).gram 129).dimension = 14 :=
  holo_dimension_of_queries directData 129 2 14
    holo_representative_code129 holo_gram_dimension002

theorem holo_shape_code129 :
    directData.holoMaps[129]!.representative < 5 ∧
      directData.holoMaps[129]!.signs.size = directData.holoMaps[129]!.pairNumbers.size ∧
      directData.holoMaps[129]!.pairNumbers.size =
        ((holoCoordinates directData).gram 129).dimension := by
  apply holo_shape_of_queries directData 129 2 14
    holo_representative_code129 (by decide)
  · rw [holo_signs_code129]
    decide
  · rw [holo_numbers_code129]
    decide
  · exact holo_gram_dimension002

def mixedNumbers129 : Array Nat := #[40, 238, 510, 779, 1048, 1317, 1787, 2257, 172, 106, 2482, 2754, 2825, 2896, 2967, 3041, 3115, 2680, 2614, 2548, 3209, 3407, 3341, 3275, 3869, 4067, 4001, 3935]
def mixedSigns129 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code129 :
    (directData.mixedMaps[129]!.representative,
      directData.mixedMaps[129]!.pairNumbers,
      directData.mixedMaps[129]!.signs) =
        (2,mixedNumbers129,mixedSigns129) := by
  exact projection_of_list_query directData.mixedMaps 129
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers129,mixedSigns129) (by decide +kernel)

theorem mixed_representative_code129 : directData.mixedMaps[129]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers129 mixedSigns129 mixed_map_data_code129

theorem mixed_numbers_code129 : directData.mixedMaps[129]!.pairNumbers = mixedNumbers129 :=
  map_numbers_of_tuple _ 2 mixedNumbers129 mixedSigns129 mixed_map_data_code129

theorem mixed_signs_code129 : directData.mixedMaps[129]!.signs = mixedSigns129 :=
  map_signs_of_tuple _ 2 mixedNumbers129 mixedSigns129 mixed_map_data_code129

theorem mixed_dimension_code129 :
    ((mixedCoordinates directData).gram 129).dimension = 28 :=
  mixed_dimension_of_queries directData 129 2 28
    mixed_representative_code129 mixed_gram_dimension002

theorem mixed_shape_code129 :
    directData.mixedMaps[129]!.representative < 5 ∧
      directData.mixedMaps[129]!.signs.size = directData.mixedMaps[129]!.pairNumbers.size ∧
      directData.mixedMaps[129]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 129).dimension := by
  apply mixed_shape_of_queries directData 129 2 28
    mixed_representative_code129 (by decide)
  · rw [mixed_signs_code129]
    decide
  · rw [mixed_numbers_code129]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers130 : Array Nat := #[19, 211, 461, 692, 907, 1904, 2129, 2254, 148, 84, 1298, 1421, 1381, 1340]
def holoSigns130 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code130 :
    (directData.holoMaps[130]!.representative,
      directData.holoMaps[130]!.pairNumbers,
      directData.holoMaps[130]!.signs) =
        (2,holoNumbers130,holoSigns130) := by
  exact projection_of_list_query directData.holoMaps 130
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers130,holoSigns130) (by decide +kernel)

theorem holo_representative_code130 : directData.holoMaps[130]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers130 holoSigns130 holo_map_data_code130

theorem holo_numbers_code130 : directData.holoMaps[130]!.pairNumbers = holoNumbers130 :=
  map_numbers_of_tuple _ 2 holoNumbers130 holoSigns130 holo_map_data_code130

theorem holo_signs_code130 : directData.holoMaps[130]!.signs = holoSigns130 :=
  map_signs_of_tuple _ 2 holoNumbers130 holoSigns130 holo_map_data_code130

theorem holo_dimension_code130 :
    ((holoCoordinates directData).gram 130).dimension = 14 :=
  holo_dimension_of_queries directData 130 2 14
    holo_representative_code130 holo_gram_dimension002

theorem holo_shape_code130 :
    directData.holoMaps[130]!.representative < 5 ∧
      directData.holoMaps[130]!.signs.size = directData.holoMaps[130]!.pairNumbers.size ∧
      directData.holoMaps[130]!.pairNumbers.size =
        ((holoCoordinates directData).gram 130).dimension := by
  apply holo_shape_of_queries directData 130 2 14
    holo_representative_code130 (by decide)
  · rw [holo_signs_code130]
    decide
  · rw [holo_numbers_code130]
    decide
  · exact holo_gram_dimension002

def mixedNumbers130 : Array Nat := #[19, 217, 489, 758, 1027, 2724, 3404, 4084, 151, 85, 1075, 1347, 1418, 1489, 2988, 3668, 4348, 1273, 1207, 1141, 1574, 1772, 1706, 1640, 2036, 2234, 2168, 2102]
def mixedSigns130 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code130 :
    (directData.mixedMaps[130]!.representative,
      directData.mixedMaps[130]!.pairNumbers,
      directData.mixedMaps[130]!.signs) =
        (2,mixedNumbers130,mixedSigns130) := by
  exact projection_of_list_query directData.mixedMaps 130
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers130,mixedSigns130) (by decide +kernel)

theorem mixed_representative_code130 : directData.mixedMaps[130]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers130 mixedSigns130 mixed_map_data_code130

theorem mixed_numbers_code130 : directData.mixedMaps[130]!.pairNumbers = mixedNumbers130 :=
  map_numbers_of_tuple _ 2 mixedNumbers130 mixedSigns130 mixed_map_data_code130

theorem mixed_signs_code130 : directData.mixedMaps[130]!.signs = mixedSigns130 :=
  map_signs_of_tuple _ 2 mixedNumbers130 mixedSigns130 mixed_map_data_code130

theorem mixed_dimension_code130 :
    ((mixedCoordinates directData).gram 130).dimension = 28 :=
  mixed_dimension_of_queries directData 130 2 28
    mixed_representative_code130 mixed_gram_dimension002

theorem mixed_shape_code130 :
    directData.mixedMaps[130]!.representative < 5 ∧
      directData.mixedMaps[130]!.signs.size = directData.mixedMaps[130]!.pairNumbers.size ∧
      directData.mixedMaps[130]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 130).dimension := by
  apply mixed_shape_of_queries directData 130 2 28
    mixed_representative_code130 (by decide)
  · rw [mixed_signs_code130]
    decide
  · rw [mixed_numbers_code130]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers131 : Array Nat := #[239, 976, 1120, 1073, 1025, 1437, 1695, 2139, 2193]
def holoSigns131 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code131 :
    (directData.holoMaps[131]!.representative,
      directData.holoMaps[131]!.pairNumbers,
      directData.holoMaps[131]!.signs) =
        (3,holoNumbers131,holoSigns131) := by
  exact projection_of_list_query directData.holoMaps 131
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers131,holoSigns131) (by decide +kernel)

theorem holo_representative_code131 : directData.holoMaps[131]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers131 holoSigns131 holo_map_data_code131

theorem holo_numbers_code131 : directData.holoMaps[131]!.pairNumbers = holoNumbers131 :=
  map_numbers_of_tuple _ 3 holoNumbers131 holoSigns131 holo_map_data_code131

theorem holo_signs_code131 : directData.holoMaps[131]!.signs = holoSigns131 :=
  map_signs_of_tuple _ 3 holoNumbers131 holoSigns131 holo_map_data_code131

theorem holo_dimension_code131 :
    ((holoCoordinates directData).gram 131).dimension = 9 :=
  holo_dimension_of_queries directData 131 3 9
    holo_representative_code131 holo_gram_dimension003

theorem holo_shape_code131 :
    directData.holoMaps[131]!.representative < 5 ∧
      directData.holoMaps[131]!.signs.size = directData.holoMaps[131]!.pairNumbers.size ∧
      directData.holoMaps[131]!.pairNumbers.size =
        ((holoCoordinates directData).gram 131).dimension := by
  apply holo_shape_of_queries directData 131 3 9
    holo_representative_code131 (by decide)
  · rw [holo_signs_code131]
    decide
  · rw [holo_numbers_code131]
    decide
  · exact holo_gram_dimension003

def mixedNumbers131 : Array Nat := #[245, 1112, 1310, 1244, 1178, 1788, 2256, 2498, 2696, 2630, 2564, 2951, 3048, 3108, 3414, 3678, 4074, 4338]
def mixedSigns131 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code131 :
    (directData.mixedMaps[131]!.representative,
      directData.mixedMaps[131]!.pairNumbers,
      directData.mixedMaps[131]!.signs) =
        (3,mixedNumbers131,mixedSigns131) := by
  exact projection_of_list_query directData.mixedMaps 131
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers131,mixedSigns131) (by decide +kernel)

theorem mixed_representative_code131 : directData.mixedMaps[131]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers131 mixedSigns131 mixed_map_data_code131

theorem mixed_numbers_code131 : directData.mixedMaps[131]!.pairNumbers = mixedNumbers131 :=
  map_numbers_of_tuple _ 3 mixedNumbers131 mixedSigns131 mixed_map_data_code131

theorem mixed_signs_code131 : directData.mixedMaps[131]!.signs = mixedSigns131 :=
  map_signs_of_tuple _ 3 mixedNumbers131 mixedSigns131 mixed_map_data_code131

theorem mixed_dimension_code131 :
    ((mixedCoordinates directData).gram 131).dimension = 18 :=
  mixed_dimension_of_queries directData 131 3 18
    mixed_representative_code131 mixed_gram_dimension003

theorem mixed_shape_code131 :
    directData.mixedMaps[131]!.representative < 5 ∧
      directData.mixedMaps[131]!.signs.size = directData.mixedMaps[131]!.pairNumbers.size ∧
      directData.mixedMaps[131]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 131).dimension := by
  apply mixed_shape_of_queries directData 131 3 18
    mixed_representative_code131 (by decide)
  · rw [mixed_signs_code131]
    decide
  · rw [mixed_numbers_code131]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers132 : Array Nat := #[7, 199, 1103, 1418, 1684, 1901, 2126, 2251, 136, 72, 515, 683, 628, 572]
def holoSigns132 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code132 :
    (directData.holoMaps[132]!.representative,
      directData.holoMaps[132]!.pairNumbers,
      directData.holoMaps[132]!.signs) =
        (2,holoNumbers132,holoSigns132) := by
  exact projection_of_list_query directData.holoMaps 132
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers132,holoSigns132) (by decide +kernel)

theorem holo_representative_code132 : directData.holoMaps[132]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers132 holoSigns132 holo_map_data_code132

theorem holo_numbers_code132 : directData.holoMaps[132]!.pairNumbers = holoNumbers132 :=
  map_numbers_of_tuple _ 2 holoNumbers132 holoSigns132 holo_map_data_code132

theorem holo_signs_code132 : directData.holoMaps[132]!.signs = holoSigns132 :=
  map_signs_of_tuple _ 2 holoNumbers132 holoSigns132 holo_map_data_code132

theorem holo_dimension_code132 :
    ((holoCoordinates directData).gram 132).dimension = 14 :=
  holo_dimension_of_queries directData 132 2 14
    holo_representative_code132 holo_gram_dimension002

theorem holo_shape_code132 :
    directData.holoMaps[132]!.representative < 5 ∧
      directData.holoMaps[132]!.signs.size = directData.holoMaps[132]!.pairNumbers.size ∧
      directData.holoMaps[132]!.pairNumbers.size =
        ((holoCoordinates directData).gram 132).dimension := by
  apply holo_shape_of_queries directData 132 2 14
    holo_representative_code132 (by decide)
  · rw [holo_signs_code132]
    decide
  · rw [holo_numbers_code132]
    decide
  · exact holo_gram_dimension002

def mixedNumbers132 : Array Nat := #[7, 205, 1293, 1769, 2245, 2721, 3401, 4081, 139, 73, 271, 1359, 1835, 2311, 2787, 3467, 4147, 469, 403, 337, 551, 749, 683, 617, 815, 1013, 947, 881]
def mixedSigns132 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code132 :
    (directData.mixedMaps[132]!.representative,
      directData.mixedMaps[132]!.pairNumbers,
      directData.mixedMaps[132]!.signs) =
        (2,mixedNumbers132,mixedSigns132) := by
  exact projection_of_list_query directData.mixedMaps 132
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers132,mixedSigns132) (by decide +kernel)

theorem mixed_representative_code132 : directData.mixedMaps[132]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers132 mixedSigns132 mixed_map_data_code132

theorem mixed_numbers_code132 : directData.mixedMaps[132]!.pairNumbers = mixedNumbers132 :=
  map_numbers_of_tuple _ 2 mixedNumbers132 mixedSigns132 mixed_map_data_code132

theorem mixed_signs_code132 : directData.mixedMaps[132]!.signs = mixedSigns132 :=
  map_signs_of_tuple _ 2 mixedNumbers132 mixedSigns132 mixed_map_data_code132

theorem mixed_dimension_code132 :
    ((mixedCoordinates directData).gram 132).dimension = 28 :=
  mixed_dimension_of_queries directData 132 2 28
    mixed_representative_code132 mixed_gram_dimension002

theorem mixed_shape_code132 :
    directData.mixedMaps[132]!.representative < 5 ∧
      directData.mixedMaps[132]!.signs.size = directData.mixedMaps[132]!.pairNumbers.size ∧
      directData.mixedMaps[132]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 132).dimension := by
  apply mixed_shape_of_queries directData 132 2 28
    mixed_representative_code132 (by decide)
  · rw [mixed_signs_code132]
    decide
  · rw [mixed_numbers_code132]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers133 : Array Nat := #[236, 298, 478, 419, 359, 714, 927, 2136, 2151]
def holoSigns133 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code133 :
    (directData.holoMaps[133]!.representative,
      directData.holoMaps[133]!.pairNumbers,
      directData.holoMaps[133]!.signs) =
        (3,holoNumbers133,holoSigns133) := by
  exact projection_of_list_query directData.holoMaps 133
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers133,holoSigns133) (by decide +kernel)

theorem holo_representative_code133 : directData.holoMaps[133]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers133 holoSigns133 holo_map_data_code133

theorem holo_numbers_code133 : directData.holoMaps[133]!.pairNumbers = holoNumbers133 :=
  map_numbers_of_tuple _ 3 holoNumbers133 holoSigns133 holo_map_data_code133

theorem holo_signs_code133 : directData.holoMaps[133]!.signs = holoSigns133 :=
  map_signs_of_tuple _ 3 holoNumbers133 holoSigns133 holo_map_data_code133

theorem holo_dimension_code133 :
    ((holoCoordinates directData).gram 133).dimension = 9 :=
  holo_dimension_of_queries directData 133 3 9
    holo_representative_code133 holo_gram_dimension003

theorem holo_shape_code133 :
    directData.holoMaps[133]!.representative < 5 ∧
      directData.holoMaps[133]!.signs.size = directData.holoMaps[133]!.pairNumbers.size ∧
      directData.holoMaps[133]!.pairNumbers.size =
        ((holoCoordinates directData).gram 133).dimension := by
  apply holo_shape_of_queries directData 133 3 9
    holo_representative_code133 (by decide)
  · rw [holo_signs_code133]
    decide
  · rw [holo_numbers_code133]
    decide
  · exact holo_gram_dimension003

def mixedNumbers133 : Array Nat := #[242, 308, 506, 440, 374, 780, 1047, 2486, 2684, 2618, 2552, 2750, 2829, 2892, 3411, 3477, 4071, 4137]
def mixedSigns133 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code133 :
    (directData.mixedMaps[133]!.representative,
      directData.mixedMaps[133]!.pairNumbers,
      directData.mixedMaps[133]!.signs) =
        (3,mixedNumbers133,mixedSigns133) := by
  exact projection_of_list_query directData.mixedMaps 133
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers133,mixedSigns133) (by decide +kernel)

theorem mixed_representative_code133 : directData.mixedMaps[133]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers133 mixedSigns133 mixed_map_data_code133

theorem mixed_numbers_code133 : directData.mixedMaps[133]!.pairNumbers = mixedNumbers133 :=
  map_numbers_of_tuple _ 3 mixedNumbers133 mixedSigns133 mixed_map_data_code133

theorem mixed_signs_code133 : directData.mixedMaps[133]!.signs = mixedSigns133 :=
  map_signs_of_tuple _ 3 mixedNumbers133 mixedSigns133 mixed_map_data_code133

theorem mixed_dimension_code133 :
    ((mixedCoordinates directData).gram 133).dimension = 18 :=
  mixed_dimension_of_queries directData 133 3 18
    mixed_representative_code133 mixed_gram_dimension003

theorem mixed_shape_code133 :
    directData.mixedMaps[133]!.representative < 5 ∧
      directData.mixedMaps[133]!.signs.size = directData.mixedMaps[133]!.pairNumbers.size ∧
      directData.mixedMaps[133]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 133).dimension := by
  apply mixed_shape_of_queries directData 133 3 18
    mixed_representative_code133 (by decide)
  · rw [mixed_signs_code133]
    decide
  · rw [mixed_numbers_code133]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers134 : Array Nat := #[215, 277, 457, 398, 338, 693, 906, 1425, 1464]
def holoSigns134 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code134 :
    (directData.holoMaps[134]!.representative,
      directData.holoMaps[134]!.pairNumbers,
      directData.holoMaps[134]!.signs) =
        (3,holoNumbers134,holoSigns134) := by
  exact projection_of_list_query directData.holoMaps 134
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers134,holoSigns134) (by decide +kernel)

theorem holo_representative_code134 : directData.holoMaps[134]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers134 holoSigns134 holo_map_data_code134

theorem holo_numbers_code134 : directData.holoMaps[134]!.pairNumbers = holoNumbers134 :=
  map_numbers_of_tuple _ 3 holoNumbers134 holoSigns134 holo_map_data_code134

theorem holo_signs_code134 : directData.holoMaps[134]!.signs = holoSigns134 :=
  map_signs_of_tuple _ 3 holoNumbers134 holoSigns134 holo_map_data_code134

theorem holo_dimension_code134 :
    ((holoCoordinates directData).gram 134).dimension = 9 :=
  holo_dimension_of_queries directData 134 3 9
    holo_representative_code134 holo_gram_dimension003

theorem holo_shape_code134 :
    directData.holoMaps[134]!.representative < 5 ∧
      directData.holoMaps[134]!.signs.size = directData.holoMaps[134]!.pairNumbers.size ∧
      directData.holoMaps[134]!.pairNumbers.size =
        ((holoCoordinates directData).gram 134).dimension := by
  apply holo_shape_of_queries directData 134 3 9
    holo_representative_code134 (by decide)
  · rw [holo_signs_code134]
    decide
  · rw [holo_numbers_code134]
    decide
  · exact holo_gram_dimension003

def mixedNumbers134 : Array Nat := #[221, 287, 485, 419, 353, 759, 1026, 1079, 1277, 1211, 1145, 1343, 1422, 1485, 1776, 1842, 2238, 2304]
def mixedSigns134 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code134 :
    (directData.mixedMaps[134]!.representative,
      directData.mixedMaps[134]!.pairNumbers,
      directData.mixedMaps[134]!.signs) =
        (3,mixedNumbers134,mixedSigns134) := by
  exact projection_of_list_query directData.mixedMaps 134
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers134,mixedSigns134) (by decide +kernel)

theorem mixed_representative_code134 : directData.mixedMaps[134]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers134 mixedSigns134 mixed_map_data_code134

theorem mixed_numbers_code134 : directData.mixedMaps[134]!.pairNumbers = mixedNumbers134 :=
  map_numbers_of_tuple _ 3 mixedNumbers134 mixedSigns134 mixed_map_data_code134

theorem mixed_signs_code134 : directData.mixedMaps[134]!.signs = mixedSigns134 :=
  map_signs_of_tuple _ 3 mixedNumbers134 mixedSigns134 mixed_map_data_code134

theorem mixed_dimension_code134 :
    ((mixedCoordinates directData).gram 134).dimension = 18 :=
  mixed_dimension_of_queries directData 134 3 18
    mixed_representative_code134 mixed_gram_dimension003

theorem mixed_shape_code134 :
    directData.mixedMaps[134]!.representative < 5 ∧
      directData.mixedMaps[134]!.signs.size = directData.mixedMaps[134]!.pairNumbers.size ∧
      directData.mixedMaps[134]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 134).dimension := by
  apply mixed_shape_of_queries directData 134 3 18
    mixed_representative_code134 (by decide)
  · rw [mixed_signs_code134]
    decide
  · rw [mixed_numbers_code134]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers135 : Array Nat := #[485, 1124, 1170]
def holoSigns135 : Array Int := #[1, 1, 1]

theorem holo_map_data_code135 :
    (directData.holoMaps[135]!.representative,
      directData.holoMaps[135]!.pairNumbers,
      directData.holoMaps[135]!.signs) =
        (4,holoNumbers135,holoSigns135) := by
  exact projection_of_list_query directData.holoMaps 135
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers135,holoSigns135) (by decide +kernel)

theorem holo_representative_code135 : directData.holoMaps[135]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers135 holoSigns135 holo_map_data_code135

theorem holo_numbers_code135 : directData.holoMaps[135]!.pairNumbers = holoNumbers135 :=
  map_numbers_of_tuple _ 4 holoNumbers135 holoSigns135 holo_map_data_code135

theorem holo_signs_code135 : directData.holoMaps[135]!.signs = holoSigns135 :=
  map_signs_of_tuple _ 4 holoNumbers135 holoSigns135 holo_map_data_code135

theorem holo_dimension_code135 :
    ((holoCoordinates directData).gram 135).dimension = 3 :=
  holo_dimension_of_queries directData 135 4 3
    holo_representative_code135 holo_gram_dimension004

theorem holo_shape_code135 :
    directData.holoMaps[135]!.representative < 5 ∧
      directData.holoMaps[135]!.signs.size = directData.holoMaps[135]!.pairNumbers.size ∧
      directData.holoMaps[135]!.pairNumbers.size =
        ((holoCoordinates directData).gram 135).dimension := by
  apply holo_shape_of_queries directData 135 4 3
    holo_representative_code135 (by decide)
  · rw [holo_signs_code135]
    decide
  · rw [holo_numbers_code135]
    decide
  · exact holo_gram_dimension004

def mixedNumbers135 : Array Nat := #[513, 1314, 1380, 2700, 2766, 2955]
def mixedSigns135 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code135 :
    (directData.mixedMaps[135]!.representative,
      directData.mixedMaps[135]!.pairNumbers,
      directData.mixedMaps[135]!.signs) =
        (4,mixedNumbers135,mixedSigns135) := by
  exact projection_of_list_query directData.mixedMaps 135
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers135,mixedSigns135) (by decide +kernel)

theorem mixed_representative_code135 : directData.mixedMaps[135]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers135 mixedSigns135 mixed_map_data_code135

theorem mixed_numbers_code135 : directData.mixedMaps[135]!.pairNumbers = mixedNumbers135 :=
  map_numbers_of_tuple _ 4 mixedNumbers135 mixedSigns135 mixed_map_data_code135

theorem mixed_signs_code135 : directData.mixedMaps[135]!.signs = mixedSigns135 :=
  map_signs_of_tuple _ 4 mixedNumbers135 mixedSigns135 mixed_map_data_code135

theorem mixed_dimension_code135 :
    ((mixedCoordinates directData).gram 135).dimension = 6 :=
  mixed_dimension_of_queries directData 135 4 6
    mixed_representative_code135 mixed_gram_dimension004

theorem mixed_shape_code135 :
    directData.mixedMaps[135]!.representative < 5 ∧
      directData.mixedMaps[135]!.signs.size = directData.mixedMaps[135]!.pairNumbers.size ∧
      directData.mixedMaps[135]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 135).dimension := by
  apply mixed_shape_of_queries directData 135 4 6
    mixed_representative_code135 (by decide)
  · rw [mixed_signs_code135]
    decide
  · rw [mixed_numbers_code135]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers136 : Array Nat := #[2, 264, 510, 740, 954, 1290, 1577, 1815, 2070, 2225, 69, 327, 569, 795, 1005, 1334, 1614, 1845, 2090, 2235]
def holoSigns136 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code136 :
    (directData.holoMaps[136]!.representative,
      directData.holoMaps[136]!.pairNumbers,
      directData.holoMaps[136]!.signs) =
        (1,holoNumbers136,holoSigns136) := by
  exact projection_of_list_query directData.holoMaps 136
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers136,holoSigns136) (by decide +kernel)

theorem holo_representative_code136 : directData.holoMaps[136]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers136 holoSigns136 holo_map_data_code136

theorem holo_numbers_code136 : directData.holoMaps[136]!.pairNumbers = holoNumbers136 :=
  map_numbers_of_tuple _ 1 holoNumbers136 holoSigns136 holo_map_data_code136

theorem holo_signs_code136 : directData.holoMaps[136]!.signs = holoSigns136 :=
  map_signs_of_tuple _ 1 holoNumbers136 holoSigns136 holo_map_data_code136

theorem holo_dimension_code136 :
    ((holoCoordinates directData).gram 136).dimension = 20 :=
  holo_dimension_of_queries directData 136 1 20
    holo_representative_code136 holo_gram_dimension001

theorem holo_shape_code136 :
    directData.holoMaps[136]!.representative < 5 ∧
      directData.holoMaps[136]!.signs.size = directData.holoMaps[136]!.pairNumbers.size ∧
      directData.holoMaps[136]!.pairNumbers.size =
        ((holoCoordinates directData).gram 136).dimension := by
  apply holo_shape_of_queries directData 136 1 20
    holo_representative_code136 (by decide)
  · rw [holo_signs_code136]
    decide
  · rw [holo_numbers_code136]
    decide
  · exact holo_gram_dimension001

def mixedNumbers136 : Array Nat := #[2, 274, 546, 818, 1090, 1566, 2042, 2518, 3198, 3878, 134, 406, 678, 950, 1222, 1698, 2174, 2650, 3330, 4010, 70, 342, 614, 886, 1158, 1634, 2110, 2586, 3266, 3946, 202, 474, 746, 1018, 1290, 1766, 2242, 2718, 3398, 4078]
def mixedSigns136 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code136 :
    (directData.mixedMaps[136]!.representative,
      directData.mixedMaps[136]!.pairNumbers,
      directData.mixedMaps[136]!.signs) =
        (1,mixedNumbers136,mixedSigns136) := by
  exact projection_of_list_query directData.mixedMaps 136
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers136,mixedSigns136) (by decide +kernel)

theorem mixed_representative_code136 : directData.mixedMaps[136]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers136 mixedSigns136 mixed_map_data_code136

theorem mixed_numbers_code136 : directData.mixedMaps[136]!.pairNumbers = mixedNumbers136 :=
  map_numbers_of_tuple _ 1 mixedNumbers136 mixedSigns136 mixed_map_data_code136

theorem mixed_signs_code136 : directData.mixedMaps[136]!.signs = mixedSigns136 :=
  map_signs_of_tuple _ 1 mixedNumbers136 mixedSigns136 mixed_map_data_code136

theorem mixed_dimension_code136 :
    ((mixedCoordinates directData).gram 136).dimension = 40 :=
  mixed_dimension_of_queries directData 136 1 40
    mixed_representative_code136 mixed_gram_dimension001

theorem mixed_shape_code136 :
    directData.mixedMaps[136]!.representative < 5 ∧
      directData.mixedMaps[136]!.signs.size = directData.mixedMaps[136]!.pairNumbers.size ∧
      directData.mixedMaps[136]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 136).dimension := by
  apply mixed_shape_of_queries directData 136 1 40
    mixed_representative_code136 (by decide)
  · rw [mixed_signs_code136]
    decide
  · rw [mixed_numbers_code136]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers137 : Array Nat := #[39, 168, 422, 657, 876, 1079, 1395, 1662, 106, 233, 2080, 2115, 2100, 2133]
def holoSigns137 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code137 :
    (directData.holoMaps[137]!.representative,
      directData.holoMaps[137]!.pairNumbers,
      directData.holoMaps[137]!.signs) =
        (2,holoNumbers137,holoSigns137) := by
  exact projection_of_list_query directData.holoMaps 137
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers137,holoSigns137) (by decide +kernel)

theorem holo_representative_code137 : directData.holoMaps[137]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers137 holoSigns137 holo_map_data_code137

theorem holo_numbers_code137 : directData.holoMaps[137]!.pairNumbers = holoNumbers137 :=
  map_numbers_of_tuple _ 2 holoNumbers137 holoSigns137 holo_map_data_code137

theorem holo_signs_code137 : directData.holoMaps[137]!.signs = holoSigns137 :=
  map_signs_of_tuple _ 2 holoNumbers137 holoSigns137 holo_map_data_code137

theorem holo_dimension_code137 :
    ((holoCoordinates directData).gram 137).dimension = 14 :=
  holo_dimension_of_queries directData 137 2 14
    holo_representative_code137 holo_gram_dimension002

theorem holo_shape_code137 :
    directData.holoMaps[137]!.representative < 5 ∧
      directData.holoMaps[137]!.signs.size = directData.holoMaps[137]!.pairNumbers.size ∧
      directData.holoMaps[137]!.pairNumbers.size =
        ((holoCoordinates directData).gram 137).dimension := by
  apply holo_shape_of_queries directData 137 2 14
    holo_representative_code137 (by decide)
  · rw [holo_signs_code137]
    decide
  · rw [holo_numbers_code137]
    decide
  · exact holo_gram_dimension002

def mixedNumbers137 : Array Nat := #[39, 171, 443, 712, 981, 1250, 1720, 2190, 107, 239, 2481, 2753, 2824, 2895, 2966, 3040, 3114, 2613, 2549, 2681, 3208, 3340, 3276, 3408, 3868, 4000, 3936, 4068]
def mixedSigns137 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code137 :
    (directData.mixedMaps[137]!.representative,
      directData.mixedMaps[137]!.pairNumbers,
      directData.mixedMaps[137]!.signs) =
        (2,mixedNumbers137,mixedSigns137) := by
  exact projection_of_list_query directData.mixedMaps 137
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers137,mixedSigns137) (by decide +kernel)

theorem mixed_representative_code137 : directData.mixedMaps[137]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers137 mixedSigns137 mixed_map_data_code137

theorem mixed_numbers_code137 : directData.mixedMaps[137]!.pairNumbers = mixedNumbers137 :=
  map_numbers_of_tuple _ 2 mixedNumbers137 mixedSigns137 mixed_map_data_code137

theorem mixed_signs_code137 : directData.mixedMaps[137]!.signs = mixedSigns137 :=
  map_signs_of_tuple _ 2 mixedNumbers137 mixedSigns137 mixed_map_data_code137

theorem mixed_dimension_code137 :
    ((mixedCoordinates directData).gram 137).dimension = 28 :=
  mixed_dimension_of_queries directData 137 2 28
    mixed_representative_code137 mixed_gram_dimension002

theorem mixed_shape_code137 :
    directData.mixedMaps[137]!.representative < 5 ∧
      directData.mixedMaps[137]!.signs.size = directData.mixedMaps[137]!.pairNumbers.size ∧
      directData.mixedMaps[137]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 137).dimension := by
  apply mixed_shape_of_queries directData 137 2 28
    mixed_representative_code137 (by decide)
  · rw [mixed_signs_code137]
    decide
  · rw [mixed_numbers_code137]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers138 : Array Nat := #[18, 147, 401, 636, 855, 1877, 2112, 2247, 85, 212, 1297, 1380, 1341, 1422]
def holoSigns138 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code138 :
    (directData.holoMaps[138]!.representative,
      directData.holoMaps[138]!.pairNumbers,
      directData.holoMaps[138]!.signs) =
        (2,holoNumbers138,holoSigns138) := by
  exact projection_of_list_query directData.holoMaps 138
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers138,holoSigns138) (by decide +kernel)

theorem holo_representative_code138 : directData.holoMaps[138]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers138 holoSigns138 holo_map_data_code138

theorem holo_numbers_code138 : directData.holoMaps[138]!.pairNumbers = holoNumbers138 :=
  map_numbers_of_tuple _ 2 holoNumbers138 holoSigns138 holo_map_data_code138

theorem holo_signs_code138 : directData.holoMaps[138]!.signs = holoSigns138 :=
  map_signs_of_tuple _ 2 holoNumbers138 holoSigns138 holo_map_data_code138

theorem holo_dimension_code138 :
    ((holoCoordinates directData).gram 138).dimension = 14 :=
  holo_dimension_of_queries directData 138 2 14
    holo_representative_code138 holo_gram_dimension002

theorem holo_shape_code138 :
    directData.holoMaps[138]!.representative < 5 ∧
      directData.holoMaps[138]!.signs.size = directData.holoMaps[138]!.pairNumbers.size ∧
      directData.holoMaps[138]!.pairNumbers.size =
        ((holoCoordinates directData).gram 138).dimension := by
  apply holo_shape_of_queries directData 138 2 14
    holo_representative_code138 (by decide)
  · rw [holo_signs_code138]
    decide
  · rw [holo_numbers_code138]
    decide
  · exact holo_gram_dimension002

def mixedNumbers138 : Array Nat := #[18, 150, 422, 691, 960, 2657, 3337, 4017, 86, 218, 1074, 1346, 1417, 1488, 2987, 3667, 4347, 1206, 1142, 1274, 1573, 1705, 1641, 1773, 2035, 2167, 2103, 2235]
def mixedSigns138 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code138 :
    (directData.mixedMaps[138]!.representative,
      directData.mixedMaps[138]!.pairNumbers,
      directData.mixedMaps[138]!.signs) =
        (2,mixedNumbers138,mixedSigns138) := by
  exact projection_of_list_query directData.mixedMaps 138
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers138,mixedSigns138) (by decide +kernel)

theorem mixed_representative_code138 : directData.mixedMaps[138]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers138 mixedSigns138 mixed_map_data_code138

theorem mixed_numbers_code138 : directData.mixedMaps[138]!.pairNumbers = mixedNumbers138 :=
  map_numbers_of_tuple _ 2 mixedNumbers138 mixedSigns138 mixed_map_data_code138

theorem mixed_signs_code138 : directData.mixedMaps[138]!.signs = mixedSigns138 :=
  map_signs_of_tuple _ 2 mixedNumbers138 mixedSigns138 mixed_map_data_code138

theorem mixed_dimension_code138 :
    ((mixedCoordinates directData).gram 138).dimension = 28 :=
  mixed_dimension_of_queries directData 138 2 28
    mixed_representative_code138 mixed_gram_dimension002

theorem mixed_shape_code138 :
    directData.mixedMaps[138]!.representative < 5 ∧
      directData.mixedMaps[138]!.signs.size = directData.mixedMaps[138]!.pairNumbers.size ∧
      directData.mixedMaps[138]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 138).dimension := by
  apply mixed_shape_of_queries directData 138 2 28
    mixed_representative_code138 (by decide)
  · rw [mixed_signs_code138]
    decide
  · rw [mixed_numbers_code138]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
