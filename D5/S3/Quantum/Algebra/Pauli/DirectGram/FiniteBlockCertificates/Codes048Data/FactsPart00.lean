/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/FactsPart00.holo_map_data_code048
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers048 : Array Nat := #[66, 1602, 1639, 1675, 1710, 1744, 1777, 1809, 1329, 1001, 2048, 1832, 2013, 2034]
def holoSigns048 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code048 :
    (directData.holoMaps[48]!.representative,
      directData.holoMaps[48]!.pairNumbers,
      directData.holoMaps[48]!.signs) =
        (2,holoNumbers048,holoSigns048) := by
  exact projection_of_list_query directData.holoMaps 48
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers048,holoSigns048) (by decide +kernel)

theorem holo_representative_code048 : directData.holoMaps[48]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers048 holoSigns048 holo_map_data_code048

theorem holo_numbers_code048 : directData.holoMaps[48]!.pairNumbers = holoNumbers048 :=
  map_numbers_of_tuple _ 2 holoNumbers048 holoSigns048 holo_map_data_code048

theorem holo_signs_code048 : directData.holoMaps[48]!.signs = holoSigns048 :=
  map_signs_of_tuple _ 2 holoNumbers048 holoSigns048 holo_map_data_code048

theorem holo_dimension_code048 :
    ((holoCoordinates directData).gram 48).dimension = 14 :=
  holo_dimension_of_queries directData 48 2 14
    holo_representative_code048 holo_gram_dimension002

theorem holo_shape_code048 :
    directData.holoMaps[48]!.representative < 5 ∧
      directData.holoMaps[48]!.signs.size = directData.holoMaps[48]!.pairNumbers.size ∧
      directData.holoMaps[48]!.pairNumbers.size =
        ((holoCoordinates directData).gram 48).dimension := by
  apply holo_shape_of_queries directData 48 2 14
    holo_representative_code048 (by decide)
  · rw [holo_signs_code048]
    decide
  · rw [holo_numbers_code048]
    decide
  · exact holo_gram_dimension002

def mixedNumbers048 : Array Nat := #[66, 2067, 2135, 2203, 2271, 2339, 2407, 2475, 1605, 1137, 3849, 3917, 3985, 4053, 4121, 4189, 4257, 4422, 4371, 4311, 3195, 3789, 3729, 3663, 2535, 3129, 3069, 3003]
def mixedSigns048 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code048 :
    (directData.mixedMaps[48]!.representative,
      directData.mixedMaps[48]!.pairNumbers,
      directData.mixedMaps[48]!.signs) =
        (2,mixedNumbers048,mixedSigns048) := by
  exact projection_of_list_query directData.mixedMaps 48
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers048,mixedSigns048) (by decide +kernel)

theorem mixed_representative_code048 : directData.mixedMaps[48]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers048 mixedSigns048 mixed_map_data_code048

theorem mixed_numbers_code048 : directData.mixedMaps[48]!.pairNumbers = mixedNumbers048 :=
  map_numbers_of_tuple _ 2 mixedNumbers048 mixedSigns048 mixed_map_data_code048

theorem mixed_signs_code048 : directData.mixedMaps[48]!.signs = mixedSigns048 :=
  map_signs_of_tuple _ 2 mixedNumbers048 mixedSigns048 mixed_map_data_code048

theorem mixed_dimension_code048 :
    ((mixedCoordinates directData).gram 48).dimension = 28 :=
  mixed_dimension_of_queries directData 48 2 28
    mixed_representative_code048 mixed_gram_dimension002

theorem mixed_shape_code048 :
    directData.mixedMaps[48]!.representative < 5 ∧
      directData.mixedMaps[48]!.signs.size = directData.mixedMaps[48]!.pairNumbers.size ∧
      directData.mixedMaps[48]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 48).dimension := by
  apply mixed_shape_of_queries directData 48 2 28
    mixed_representative_code048 (by decide)
  · rw [mixed_signs_code048]
    decide
  · rw [mixed_numbers_code048]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers049 : Array Nat := #[56, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1319, 991, 1842, 2058, 2044, 2023]
def holoSigns049 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code049 :
    (directData.holoMaps[49]!.representative,
      directData.holoMaps[49]!.pairNumbers,
      directData.holoMaps[49]!.signs) =
        (2,holoNumbers049,holoSigns049) := by
  exact projection_of_list_query directData.holoMaps 49
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers049,holoSigns049) (by decide +kernel)

theorem holo_representative_code049 : directData.holoMaps[49]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers049 holoSigns049 holo_map_data_code049

theorem holo_numbers_code049 : directData.holoMaps[49]!.pairNumbers = holoNumbers049 :=
  map_numbers_of_tuple _ 2 holoNumbers049 holoSigns049 holo_map_data_code049

theorem holo_signs_code049 : directData.holoMaps[49]!.signs = holoSigns049 :=
  map_signs_of_tuple _ 2 holoNumbers049 holoSigns049 holo_map_data_code049

theorem holo_dimension_code049 :
    ((holoCoordinates directData).gram 49).dimension = 14 :=
  holo_dimension_of_queries directData 49 2 14
    holo_representative_code049 holo_gram_dimension002

theorem holo_shape_code049 :
    directData.holoMaps[49]!.representative < 5 ∧
      directData.holoMaps[49]!.signs.size = directData.holoMaps[49]!.pairNumbers.size ∧
      directData.holoMaps[49]!.pairNumbers.size =
        ((holoCoordinates directData).gram 49).dimension := by
  apply holo_shape_of_queries directData 49 2 14
    holo_representative_code049 (by decide)
  · rw [holo_signs_code049]
    decide
  · rw [holo_numbers_code049]
    decide
  · exact holo_gram_dimension002

def mixedNumbers049 : Array Nat := #[56, 2057, 2125, 2193, 2261, 2329, 2397, 2465, 1595, 1127, 3179, 3247, 3315, 3383, 3451, 3519, 3587, 3752, 3701, 3641, 2545, 3139, 3079, 3013, 3865, 4459, 4399, 4333]
def mixedSigns049 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code049 :
    (directData.mixedMaps[49]!.representative,
      directData.mixedMaps[49]!.pairNumbers,
      directData.mixedMaps[49]!.signs) =
        (2,mixedNumbers049,mixedSigns049) := by
  exact projection_of_list_query directData.mixedMaps 49
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers049,mixedSigns049) (by decide +kernel)

theorem mixed_representative_code049 : directData.mixedMaps[49]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers049 mixedSigns049 mixed_map_data_code049

theorem mixed_numbers_code049 : directData.mixedMaps[49]!.pairNumbers = mixedNumbers049 :=
  map_numbers_of_tuple _ 2 mixedNumbers049 mixedSigns049 mixed_map_data_code049

theorem mixed_signs_code049 : directData.mixedMaps[49]!.signs = mixedSigns049 :=
  map_signs_of_tuple _ 2 mixedNumbers049 mixedSigns049 mixed_map_data_code049

theorem mixed_dimension_code049 :
    ((mixedCoordinates directData).gram 49).dimension = 28 :=
  mixed_dimension_of_queries directData 49 2 28
    mixed_representative_code049 mixed_gram_dimension002

theorem mixed_shape_code049 :
    directData.mixedMaps[49]!.representative < 5 ∧
      directData.mixedMaps[49]!.signs.size = directData.mixedMaps[49]!.pairNumbers.size ∧
      directData.mixedMaps[49]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 49).dimension := by
  apply mixed_shape_of_queries directData 49 2 28
    mixed_representative_code049 (by decide)
  · rw [mixed_signs_code049]
    decide
  · rw [mixed_numbers_code049]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers050 : Array Nat := #[65, 1322, 1366, 1409, 1451, 1492, 1532, 1571, 1002, 1609, 2027, 1831, 2055, 2014]
def holoSigns050 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code050 :
    (directData.holoMaps[50]!.representative,
      directData.holoMaps[50]!.pairNumbers,
      directData.holoMaps[50]!.signs) =
        (2,holoNumbers050,holoSigns050) := by
  exact projection_of_list_query directData.holoMaps 50
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers050,holoSigns050) (by decide +kernel)

theorem holo_representative_code050 : directData.holoMaps[50]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers050 holoSigns050 holo_map_data_code050

theorem holo_numbers_code050 : directData.holoMaps[50]!.pairNumbers = holoNumbers050 :=
  map_numbers_of_tuple _ 2 holoNumbers050 holoSigns050 holo_map_data_code050

theorem holo_signs_code050 : directData.holoMaps[50]!.signs = holoSigns050 :=
  map_signs_of_tuple _ 2 holoNumbers050 holoSigns050 holo_map_data_code050

theorem holo_dimension_code050 :
    ((holoCoordinates directData).gram 50).dimension = 14 :=
  holo_dimension_of_queries directData 50 2 14
    holo_representative_code050 holo_gram_dimension002

theorem holo_shape_code050 :
    directData.holoMaps[50]!.representative < 5 ∧
      directData.holoMaps[50]!.signs.size = directData.holoMaps[50]!.pairNumbers.size ∧
      directData.holoMaps[50]!.pairNumbers.size =
        ((holoCoordinates directData).gram 50).dimension := by
  apply holo_shape_of_queries directData 50 2 14
    holo_representative_code050 (by decide)
  · rw [holo_signs_code050]
    decide
  · rw [holo_numbers_code050]
    decide
  · exact holo_gram_dimension002

def mixedNumbers050 : Array Nat := #[65, 1598, 1666, 1734, 1802, 1870, 1938, 2006, 1138, 2074, 3842, 3910, 3978, 4046, 4114, 4182, 4250, 4355, 4318, 4438, 3194, 3722, 3664, 3796, 2534, 3062, 3004, 3136]
def mixedSigns050 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code050 :
    (directData.mixedMaps[50]!.representative,
      directData.mixedMaps[50]!.pairNumbers,
      directData.mixedMaps[50]!.signs) =
        (2,mixedNumbers050,mixedSigns050) := by
  exact projection_of_list_query directData.mixedMaps 50
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers050,mixedSigns050) (by decide +kernel)

theorem mixed_representative_code050 : directData.mixedMaps[50]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers050 mixedSigns050 mixed_map_data_code050

theorem mixed_numbers_code050 : directData.mixedMaps[50]!.pairNumbers = mixedNumbers050 :=
  map_numbers_of_tuple _ 2 mixedNumbers050 mixedSigns050 mixed_map_data_code050

theorem mixed_signs_code050 : directData.mixedMaps[50]!.signs = mixedSigns050 :=
  map_signs_of_tuple _ 2 mixedNumbers050 mixedSigns050 mixed_map_data_code050

theorem mixed_dimension_code050 :
    ((mixedCoordinates directData).gram 50).dimension = 28 :=
  mixed_dimension_of_queries directData 50 2 28
    mixed_representative_code050 mixed_gram_dimension002

theorem mixed_shape_code050 :
    directData.mixedMaps[50]!.representative < 5 ∧
      directData.mixedMaps[50]!.signs.size = directData.mixedMaps[50]!.pairNumbers.size ∧
      directData.mixedMaps[50]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 50).dimension := by
  apply mixed_shape_of_queries directData 50 2 28
    mixed_representative_code050 (by decide)
  · rw [mixed_signs_code050]
    decide
  · rw [mixed_numbers_code050]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers051 : Array Nat := #[55, 1312, 1356, 1399, 1441, 1482, 1522, 1561, 992, 1599, 1841, 2037, 2024, 2065]
def holoSigns051 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code051 :
    (directData.holoMaps[51]!.representative,
      directData.holoMaps[51]!.pairNumbers,
      directData.holoMaps[51]!.signs) =
        (2,holoNumbers051,holoSigns051) := by
  exact projection_of_list_query directData.holoMaps 51
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers051,holoSigns051) (by decide +kernel)

theorem holo_representative_code051 : directData.holoMaps[51]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers051 holoSigns051 holo_map_data_code051

theorem holo_numbers_code051 : directData.holoMaps[51]!.pairNumbers = holoNumbers051 :=
  map_numbers_of_tuple _ 2 holoNumbers051 holoSigns051 holo_map_data_code051

theorem holo_signs_code051 : directData.holoMaps[51]!.signs = holoSigns051 :=
  map_signs_of_tuple _ 2 holoNumbers051 holoSigns051 holo_map_data_code051

theorem holo_dimension_code051 :
    ((holoCoordinates directData).gram 51).dimension = 14 :=
  holo_dimension_of_queries directData 51 2 14
    holo_representative_code051 holo_gram_dimension002

theorem holo_shape_code051 :
    directData.holoMaps[51]!.representative < 5 ∧
      directData.holoMaps[51]!.signs.size = directData.holoMaps[51]!.pairNumbers.size ∧
      directData.holoMaps[51]!.pairNumbers.size =
        ((holoCoordinates directData).gram 51).dimension := by
  apply holo_shape_of_queries directData 51 2 14
    holo_representative_code051 (by decide)
  · rw [holo_signs_code051]
    decide
  · rw [holo_numbers_code051]
    decide
  · exact holo_gram_dimension002

def mixedNumbers051 : Array Nat := #[55, 1588, 1656, 1724, 1792, 1860, 1928, 1996, 1128, 2064, 3172, 3240, 3308, 3376, 3444, 3512, 3580, 3685, 3648, 3768, 2544, 3072, 3014, 3146, 3864, 4392, 4334, 4466]
def mixedSigns051 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code051 :
    (directData.mixedMaps[51]!.representative,
      directData.mixedMaps[51]!.pairNumbers,
      directData.mixedMaps[51]!.signs) =
        (2,mixedNumbers051,mixedSigns051) := by
  exact projection_of_list_query directData.mixedMaps 51
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers051,mixedSigns051) (by decide +kernel)

theorem mixed_representative_code051 : directData.mixedMaps[51]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers051 mixedSigns051 mixed_map_data_code051

theorem mixed_numbers_code051 : directData.mixedMaps[51]!.pairNumbers = mixedNumbers051 :=
  map_numbers_of_tuple _ 2 mixedNumbers051 mixedSigns051 mixed_map_data_code051

theorem mixed_signs_code051 : directData.mixedMaps[51]!.signs = mixedSigns051 :=
  map_signs_of_tuple _ 2 mixedNumbers051 mixedSigns051 mixed_map_data_code051

theorem mixed_dimension_code051 :
    ((mixedCoordinates directData).gram 51).dimension = 28 :=
  mixed_dimension_of_queries directData 51 2 28
    mixed_representative_code051 mixed_gram_dimension002

theorem mixed_shape_code051 :
    directData.mixedMaps[51]!.representative < 5 ∧
      directData.mixedMaps[51]!.signs.size = directData.mixedMaps[51]!.pairNumbers.size ∧
      directData.mixedMaps[51]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 51).dimension := by
  apply mixed_shape_of_queries directData 51 2 28
    mixed_representative_code051 (by decide)
  · rw [mixed_signs_code051]
    decide
  · rw [mixed_numbers_code051]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers052 : Array Nat := #[324, 1606, 1740, 1778, 1808, 1495, 1195, 2052, 1942]
def holoSigns052 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code052 :
    (directData.holoMaps[52]!.representative,
      directData.holoMaps[52]!.pairNumbers,
      directData.holoMaps[52]!.signs) =
        (3,holoNumbers052,holoSigns052) := by
  exact projection_of_list_query directData.holoMaps 52
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers052,holoSigns052) (by decide +kernel)

theorem holo_representative_code052 : directData.holoMaps[52]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers052 holoSigns052 holo_map_data_code052

theorem holo_numbers_code052 : directData.holoMaps[52]!.pairNumbers = holoNumbers052 :=
  map_numbers_of_tuple _ 3 holoNumbers052 holoSigns052 holo_map_data_code052

theorem holo_signs_code052 : directData.holoMaps[52]!.signs = holoSigns052 :=
  map_signs_of_tuple _ 3 holoNumbers052 holoSigns052 holo_map_data_code052

theorem holo_dimension_code052 :
    ((holoCoordinates directData).gram 52).dimension = 9 :=
  holo_dimension_of_queries directData 52 3 9
    holo_representative_code052 holo_gram_dimension003

theorem holo_shape_code052 :
    directData.holoMaps[52]!.representative < 5 ∧
      directData.holoMaps[52]!.signs.size = directData.holoMaps[52]!.pairNumbers.size ∧
      directData.holoMaps[52]!.pairNumbers.size =
        ((holoCoordinates directData).gram 52).dimension := by
  apply holo_shape_of_queries directData 52 3 9
    holo_representative_code052 (by decide)
  · rw [holo_signs_code052]
    decide
  · rw [holo_numbers_code052]
    decide
  · exact holo_gram_dimension003

def mixedNumbers052 : Array Nat := #[334, 2071, 2335, 2408, 2474, 1873, 1405, 3853, 4117, 4190, 4256, 4426, 4375, 4315, 3463, 3793, 2803, 3133]
def mixedSigns052 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code052 :
    (directData.mixedMaps[52]!.representative,
      directData.mixedMaps[52]!.pairNumbers,
      directData.mixedMaps[52]!.signs) =
        (3,mixedNumbers052,mixedSigns052) := by
  exact projection_of_list_query directData.mixedMaps 52
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers052,mixedSigns052) (by decide +kernel)

theorem mixed_representative_code052 : directData.mixedMaps[52]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers052 mixedSigns052 mixed_map_data_code052

theorem mixed_numbers_code052 : directData.mixedMaps[52]!.pairNumbers = mixedNumbers052 :=
  map_numbers_of_tuple _ 3 mixedNumbers052 mixedSigns052 mixed_map_data_code052

theorem mixed_signs_code052 : directData.mixedMaps[52]!.signs = mixedSigns052 :=
  map_signs_of_tuple _ 3 mixedNumbers052 mixedSigns052 mixed_map_data_code052

theorem mixed_dimension_code052 :
    ((mixedCoordinates directData).gram 52).dimension = 18 :=
  mixed_dimension_of_queries directData 52 3 18
    mixed_representative_code052 mixed_gram_dimension003

theorem mixed_shape_code052 :
    directData.mixedMaps[52]!.representative < 5 ∧
      directData.mixedMaps[52]!.signs.size = directData.mixedMaps[52]!.pairNumbers.size ∧
      directData.mixedMaps[52]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 52).dimension := by
  apply mixed_shape_of_queries directData 52 3 18
    mixed_representative_code052 (by decide)
  · rw [mixed_signs_code052]
    decide
  · rw [mixed_numbers_code052]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers053 : Array Nat := #[314, 1596, 1730, 1768, 1798, 1485, 1185, 1952, 2062]
def holoSigns053 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code053 :
    (directData.holoMaps[53]!.representative,
      directData.holoMaps[53]!.pairNumbers,
      directData.holoMaps[53]!.signs) =
        (3,holoNumbers053,holoSigns053) := by
  exact projection_of_list_query directData.holoMaps 53
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers053,holoSigns053) (by decide +kernel)

theorem holo_representative_code053 : directData.holoMaps[53]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers053 holoSigns053 holo_map_data_code053

theorem holo_numbers_code053 : directData.holoMaps[53]!.pairNumbers = holoNumbers053 :=
  map_numbers_of_tuple _ 3 holoNumbers053 holoSigns053 holo_map_data_code053

theorem holo_signs_code053 : directData.holoMaps[53]!.signs = holoSigns053 :=
  map_signs_of_tuple _ 3 holoNumbers053 holoSigns053 holo_map_data_code053

theorem holo_dimension_code053 :
    ((holoCoordinates directData).gram 53).dimension = 9 :=
  holo_dimension_of_queries directData 53 3 9
    holo_representative_code053 holo_gram_dimension003

theorem holo_shape_code053 :
    directData.holoMaps[53]!.representative < 5 ∧
      directData.holoMaps[53]!.signs.size = directData.holoMaps[53]!.pairNumbers.size ∧
      directData.holoMaps[53]!.pairNumbers.size =
        ((holoCoordinates directData).gram 53).dimension := by
  apply holo_shape_of_queries directData 53 3 9
    holo_representative_code053 (by decide)
  · rw [holo_signs_code053]
    decide
  · rw [holo_numbers_code053]
    decide
  · exact holo_gram_dimension003

def mixedNumbers053 : Array Nat := #[324, 2061, 2325, 2398, 2464, 1863, 1395, 3183, 3447, 3520, 3586, 3756, 3705, 3645, 2813, 3143, 4133, 4463]
def mixedSigns053 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code053 :
    (directData.mixedMaps[53]!.representative,
      directData.mixedMaps[53]!.pairNumbers,
      directData.mixedMaps[53]!.signs) =
        (3,mixedNumbers053,mixedSigns053) := by
  exact projection_of_list_query directData.mixedMaps 53
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers053,mixedSigns053) (by decide +kernel)

theorem mixed_representative_code053 : directData.mixedMaps[53]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers053 mixedSigns053 mixed_map_data_code053

theorem mixed_numbers_code053 : directData.mixedMaps[53]!.pairNumbers = mixedNumbers053 :=
  map_numbers_of_tuple _ 3 mixedNumbers053 mixedSigns053 mixed_map_data_code053

theorem mixed_signs_code053 : directData.mixedMaps[53]!.signs = mixedSigns053 :=
  map_signs_of_tuple _ 3 mixedNumbers053 mixedSigns053 mixed_map_data_code053

theorem mixed_dimension_code053 :
    ((mixedCoordinates directData).gram 53).dimension = 18 :=
  mixed_dimension_of_queries directData 53 3 18
    mixed_representative_code053 mixed_gram_dimension003

theorem mixed_shape_code053 :
    directData.mixedMaps[53]!.representative < 5 ∧
      directData.mixedMaps[53]!.signs.size = directData.mixedMaps[53]!.pairNumbers.size ∧
      directData.mixedMaps[53]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 53).dimension := by
  apply mixed_shape_of_queries directData 53 3 18
    mixed_representative_code053 (by decide)
  · rw [mixed_signs_code053]
    decide
  · rw [mixed_numbers_code053]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers054 : Array Nat := #[323, 1326, 1488, 1533, 1570, 1196, 1747, 2031, 1941]
def holoSigns054 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code054 :
    (directData.holoMaps[54]!.representative,
      directData.holoMaps[54]!.pairNumbers,
      directData.holoMaps[54]!.signs) =
        (3,holoNumbers054,holoSigns054) := by
  exact projection_of_list_query directData.holoMaps 54
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers054,holoSigns054) (by decide +kernel)

theorem holo_representative_code054 : directData.holoMaps[54]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers054 holoSigns054 holo_map_data_code054

theorem holo_numbers_code054 : directData.holoMaps[54]!.pairNumbers = holoNumbers054 :=
  map_numbers_of_tuple _ 3 holoNumbers054 holoSigns054 holo_map_data_code054

theorem holo_signs_code054 : directData.holoMaps[54]!.signs = holoSigns054 :=
  map_signs_of_tuple _ 3 holoNumbers054 holoSigns054 holo_map_data_code054

theorem holo_dimension_code054 :
    ((holoCoordinates directData).gram 54).dimension = 9 :=
  holo_dimension_of_queries directData 54 3 9
    holo_representative_code054 holo_gram_dimension003

theorem holo_shape_code054 :
    directData.holoMaps[54]!.representative < 5 ∧
      directData.holoMaps[54]!.signs.size = directData.holoMaps[54]!.pairNumbers.size ∧
      directData.holoMaps[54]!.pairNumbers.size =
        ((holoCoordinates directData).gram 54).dimension := by
  apply holo_shape_of_queries directData 54 3 9
    holo_representative_code054 (by decide)
  · rw [holo_signs_code054]
    decide
  · rw [holo_numbers_code054]
    decide
  · exact holo_gram_dimension003

def mixedNumbers054 : Array Nat := #[333, 1602, 1866, 1939, 2005, 1406, 2342, 3846, 4110, 4183, 4249, 4359, 4322, 4442, 3462, 3726, 2802, 3066]
def mixedSigns054 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code054 :
    (directData.mixedMaps[54]!.representative,
      directData.mixedMaps[54]!.pairNumbers,
      directData.mixedMaps[54]!.signs) =
        (3,mixedNumbers054,mixedSigns054) := by
  exact projection_of_list_query directData.mixedMaps 54
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers054,mixedSigns054) (by decide +kernel)

theorem mixed_representative_code054 : directData.mixedMaps[54]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers054 mixedSigns054 mixed_map_data_code054

theorem mixed_numbers_code054 : directData.mixedMaps[54]!.pairNumbers = mixedNumbers054 :=
  map_numbers_of_tuple _ 3 mixedNumbers054 mixedSigns054 mixed_map_data_code054

theorem mixed_signs_code054 : directData.mixedMaps[54]!.signs = mixedSigns054 :=
  map_signs_of_tuple _ 3 mixedNumbers054 mixedSigns054 mixed_map_data_code054

theorem mixed_dimension_code054 :
    ((mixedCoordinates directData).gram 54).dimension = 18 :=
  mixed_dimension_of_queries directData 54 3 18
    mixed_representative_code054 mixed_gram_dimension003

theorem mixed_shape_code054 :
    directData.mixedMaps[54]!.representative < 5 ∧
      directData.mixedMaps[54]!.signs.size = directData.mixedMaps[54]!.pairNumbers.size ∧
      directData.mixedMaps[54]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 54).dimension := by
  apply mixed_shape_of_queries directData 54 3 18
    mixed_representative_code054 (by decide)
  · rw [mixed_signs_code054]
    decide
  · rw [mixed_numbers_code054]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers055 : Array Nat := #[313, 1316, 1478, 1523, 1560, 1186, 1737, 1951, 2041]
def holoSigns055 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code055 :
    (directData.holoMaps[55]!.representative,
      directData.holoMaps[55]!.pairNumbers,
      directData.holoMaps[55]!.signs) =
        (3,holoNumbers055,holoSigns055) := by
  exact projection_of_list_query directData.holoMaps 55
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers055,holoSigns055) (by decide +kernel)

theorem holo_representative_code055 : directData.holoMaps[55]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers055 holoSigns055 holo_map_data_code055

theorem holo_numbers_code055 : directData.holoMaps[55]!.pairNumbers = holoNumbers055 :=
  map_numbers_of_tuple _ 3 holoNumbers055 holoSigns055 holo_map_data_code055

theorem holo_signs_code055 : directData.holoMaps[55]!.signs = holoSigns055 :=
  map_signs_of_tuple _ 3 holoNumbers055 holoSigns055 holo_map_data_code055

theorem holo_dimension_code055 :
    ((holoCoordinates directData).gram 55).dimension = 9 :=
  holo_dimension_of_queries directData 55 3 9
    holo_representative_code055 holo_gram_dimension003

theorem holo_shape_code055 :
    directData.holoMaps[55]!.representative < 5 ∧
      directData.holoMaps[55]!.signs.size = directData.holoMaps[55]!.pairNumbers.size ∧
      directData.holoMaps[55]!.pairNumbers.size =
        ((holoCoordinates directData).gram 55).dimension := by
  apply holo_shape_of_queries directData 55 3 9
    holo_representative_code055 (by decide)
  · rw [holo_signs_code055]
    decide
  · rw [holo_numbers_code055]
    decide
  · exact holo_gram_dimension003

def mixedNumbers055 : Array Nat := #[323, 1592, 1856, 1929, 1995, 1396, 2332, 3176, 3440, 3513, 3579, 3689, 3652, 3772, 2812, 3076, 4132, 4396]
def mixedSigns055 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code055 :
    (directData.mixedMaps[55]!.representative,
      directData.mixedMaps[55]!.pairNumbers,
      directData.mixedMaps[55]!.signs) =
        (3,mixedNumbers055,mixedSigns055) := by
  exact projection_of_list_query directData.mixedMaps 55
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers055,mixedSigns055) (by decide +kernel)

theorem mixed_representative_code055 : directData.mixedMaps[55]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers055 mixedSigns055 mixed_map_data_code055

theorem mixed_numbers_code055 : directData.mixedMaps[55]!.pairNumbers = mixedNumbers055 :=
  map_numbers_of_tuple _ 3 mixedNumbers055 mixedSigns055 mixed_map_data_code055

theorem mixed_signs_code055 : directData.mixedMaps[55]!.signs = mixedSigns055 :=
  map_signs_of_tuple _ 3 mixedNumbers055 mixedSigns055 mixed_map_data_code055

theorem mixed_dimension_code055 :
    ((mixedCoordinates directData).gram 55).dimension = 18 :=
  mixed_dimension_of_queries directData 55 3 18
    mixed_representative_code055 mixed_gram_dimension003

theorem mixed_shape_code055 :
    directData.mixedMaps[55]!.representative < 5 ∧
      directData.mixedMaps[55]!.signs.size = directData.mixedMaps[55]!.pairNumbers.size ∧
      directData.mixedMaps[55]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 55).dimension := by
  apply mixed_shape_of_queries directData 55 3 18
    mixed_representative_code055 (by decide)
  · rw [mixed_signs_code055]
    decide
  · rw [mixed_numbers_code055]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers056 : Array Nat := #[132, 1603, 1638, 1676, 1709, 1372, 1051, 2049, 1861]
def holoSigns056 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code056 :
    (directData.holoMaps[56]!.representative,
      directData.holoMaps[56]!.pairNumbers,
      directData.holoMaps[56]!.signs) =
        (3,holoNumbers056,holoSigns056) := by
  exact projection_of_list_query directData.holoMaps 56
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers056,holoSigns056) (by decide +kernel)

theorem holo_representative_code056 : directData.holoMaps[56]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers056 holoSigns056 holo_map_data_code056

theorem holo_numbers_code056 : directData.holoMaps[56]!.pairNumbers = holoNumbers056 :=
  map_numbers_of_tuple _ 3 holoNumbers056 holoSigns056 holo_map_data_code056

theorem holo_signs_code056 : directData.holoMaps[56]!.signs = holoSigns056 :=
  map_signs_of_tuple _ 3 holoNumbers056 holoSigns056 holo_map_data_code056

theorem holo_dimension_code056 :
    ((holoCoordinates directData).gram 56).dimension = 9 :=
  holo_dimension_of_queries directData 56 3 9
    holo_representative_code056 holo_gram_dimension003

theorem holo_shape_code056 :
    directData.holoMaps[56]!.representative < 5 ∧
      directData.holoMaps[56]!.signs.size = directData.holoMaps[56]!.pairNumbers.size ∧
      directData.holoMaps[56]!.pairNumbers.size =
        ((holoCoordinates directData).gram 56).dimension := by
  apply holo_shape_of_queries directData 56 3 9
    holo_representative_code056 (by decide)
  · rw [holo_signs_code056]
    decide
  · rw [holo_numbers_code056]
    decide
  · exact holo_gram_dimension003

def mixedNumbers056 : Array Nat := #[133, 2068, 2134, 2204, 2270, 1672, 1204, 3850, 3916, 3986, 4052, 4423, 4372, 4312, 3262, 3790, 2602, 3130]
def mixedSigns056 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code056 :
    (directData.mixedMaps[56]!.representative,
      directData.mixedMaps[56]!.pairNumbers,
      directData.mixedMaps[56]!.signs) =
        (3,mixedNumbers056,mixedSigns056) := by
  exact projection_of_list_query directData.mixedMaps 56
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers056,mixedSigns056) (by decide +kernel)

theorem mixed_representative_code056 : directData.mixedMaps[56]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers056 mixedSigns056 mixed_map_data_code056

theorem mixed_numbers_code056 : directData.mixedMaps[56]!.pairNumbers = mixedNumbers056 :=
  map_numbers_of_tuple _ 3 mixedNumbers056 mixedSigns056 mixed_map_data_code056

theorem mixed_signs_code056 : directData.mixedMaps[56]!.signs = mixedSigns056 :=
  map_signs_of_tuple _ 3 mixedNumbers056 mixedSigns056 mixed_map_data_code056

theorem mixed_dimension_code056 :
    ((mixedCoordinates directData).gram 56).dimension = 18 :=
  mixed_dimension_of_queries directData 56 3 18
    mixed_representative_code056 mixed_gram_dimension003

theorem mixed_shape_code056 :
    directData.mixedMaps[56]!.representative < 5 ∧
      directData.mixedMaps[56]!.signs.size = directData.mixedMaps[56]!.pairNumbers.size ∧
      directData.mixedMaps[56]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 56).dimension := by
  apply mixed_shape_of_queries directData 56 3 18
    mixed_representative_code056 (by decide)
  · rw [mixed_signs_code056]
    decide
  · rw [mixed_numbers_code056]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers057 : Array Nat := #[122, 1593, 1628, 1666, 1699, 1362, 1041, 1871, 2059]
def holoSigns057 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code057 :
    (directData.holoMaps[57]!.representative,
      directData.holoMaps[57]!.pairNumbers,
      directData.holoMaps[57]!.signs) =
        (3,holoNumbers057,holoSigns057) := by
  exact projection_of_list_query directData.holoMaps 57
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers057,holoSigns057) (by decide +kernel)

theorem holo_representative_code057 : directData.holoMaps[57]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers057 holoSigns057 holo_map_data_code057

theorem holo_numbers_code057 : directData.holoMaps[57]!.pairNumbers = holoNumbers057 :=
  map_numbers_of_tuple _ 3 holoNumbers057 holoSigns057 holo_map_data_code057

theorem holo_signs_code057 : directData.holoMaps[57]!.signs = holoSigns057 :=
  map_signs_of_tuple _ 3 holoNumbers057 holoSigns057 holo_map_data_code057

theorem holo_dimension_code057 :
    ((holoCoordinates directData).gram 57).dimension = 9 :=
  holo_dimension_of_queries directData 57 3 9
    holo_representative_code057 holo_gram_dimension003

theorem holo_shape_code057 :
    directData.holoMaps[57]!.representative < 5 ∧
      directData.holoMaps[57]!.signs.size = directData.holoMaps[57]!.pairNumbers.size ∧
      directData.holoMaps[57]!.pairNumbers.size =
        ((holoCoordinates directData).gram 57).dimension := by
  apply holo_shape_of_queries directData 57 3 9
    holo_representative_code057 (by decide)
  · rw [holo_signs_code057]
    decide
  · rw [holo_numbers_code057]
    decide
  · exact holo_gram_dimension003

def mixedNumbers057 : Array Nat := #[123, 2058, 2124, 2194, 2260, 1662, 1194, 3180, 3246, 3316, 3382, 3753, 3702, 3642, 2612, 3140, 3932, 4460]
def mixedSigns057 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code057 :
    (directData.mixedMaps[57]!.representative,
      directData.mixedMaps[57]!.pairNumbers,
      directData.mixedMaps[57]!.signs) =
        (3,mixedNumbers057,mixedSigns057) := by
  exact projection_of_list_query directData.mixedMaps 57
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers057,mixedSigns057) (by decide +kernel)

theorem mixed_representative_code057 : directData.mixedMaps[57]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers057 mixedSigns057 mixed_map_data_code057

theorem mixed_numbers_code057 : directData.mixedMaps[57]!.pairNumbers = mixedNumbers057 :=
  map_numbers_of_tuple _ 3 mixedNumbers057 mixedSigns057 mixed_map_data_code057

theorem mixed_signs_code057 : directData.mixedMaps[57]!.signs = mixedSigns057 :=
  map_signs_of_tuple _ 3 mixedNumbers057 mixedSigns057 mixed_map_data_code057

theorem mixed_dimension_code057 :
    ((mixedCoordinates directData).gram 57).dimension = 18 :=
  mixed_dimension_of_queries directData 57 3 18
    mixed_representative_code057 mixed_gram_dimension003

theorem mixed_shape_code057 :
    directData.mixedMaps[57]!.representative < 5 ∧
      directData.mixedMaps[57]!.signs.size = directData.mixedMaps[57]!.pairNumbers.size ∧
      directData.mixedMaps[57]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 57).dimension := by
  apply mixed_shape_of_queries directData 57 3 18
    mixed_representative_code057 (by decide)
  · rw [mixed_signs_code057]
    decide
  · rw [mixed_numbers_code057]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers058 : Array Nat := #[131, 1323, 1365, 1410, 1450, 1052, 1645, 2028, 1860]
def holoSigns058 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code058 :
    (directData.holoMaps[58]!.representative,
      directData.holoMaps[58]!.pairNumbers,
      directData.holoMaps[58]!.signs) =
        (3,holoNumbers058,holoSigns058) := by
  exact projection_of_list_query directData.holoMaps 58
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers058,holoSigns058) (by decide +kernel)

theorem holo_representative_code058 : directData.holoMaps[58]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers058 holoSigns058 holo_map_data_code058

theorem holo_numbers_code058 : directData.holoMaps[58]!.pairNumbers = holoNumbers058 :=
  map_numbers_of_tuple _ 3 holoNumbers058 holoSigns058 holo_map_data_code058

theorem holo_signs_code058 : directData.holoMaps[58]!.signs = holoSigns058 :=
  map_signs_of_tuple _ 3 holoNumbers058 holoSigns058 holo_map_data_code058

theorem holo_dimension_code058 :
    ((holoCoordinates directData).gram 58).dimension = 9 :=
  holo_dimension_of_queries directData 58 3 9
    holo_representative_code058 holo_gram_dimension003

theorem holo_shape_code058 :
    directData.holoMaps[58]!.representative < 5 ∧
      directData.holoMaps[58]!.signs.size = directData.holoMaps[58]!.pairNumbers.size ∧
      directData.holoMaps[58]!.pairNumbers.size =
        ((holoCoordinates directData).gram 58).dimension := by
  apply holo_shape_of_queries directData 58 3 9
    holo_representative_code058 (by decide)
  · rw [holo_signs_code058]
    decide
  · rw [holo_numbers_code058]
    decide
  · exact holo_gram_dimension003

def mixedNumbers058 : Array Nat := #[132, 1599, 1665, 1735, 1801, 1205, 2141, 3843, 3909, 3979, 4045, 4356, 4319, 4439, 3261, 3723, 2601, 3063]
def mixedSigns058 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code058 :
    (directData.mixedMaps[58]!.representative,
      directData.mixedMaps[58]!.pairNumbers,
      directData.mixedMaps[58]!.signs) =
        (3,mixedNumbers058,mixedSigns058) := by
  exact projection_of_list_query directData.mixedMaps 58
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers058,mixedSigns058) (by decide +kernel)

theorem mixed_representative_code058 : directData.mixedMaps[58]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers058 mixedSigns058 mixed_map_data_code058

theorem mixed_numbers_code058 : directData.mixedMaps[58]!.pairNumbers = mixedNumbers058 :=
  map_numbers_of_tuple _ 3 mixedNumbers058 mixedSigns058 mixed_map_data_code058

theorem mixed_signs_code058 : directData.mixedMaps[58]!.signs = mixedSigns058 :=
  map_signs_of_tuple _ 3 mixedNumbers058 mixedSigns058 mixed_map_data_code058

theorem mixed_dimension_code058 :
    ((mixedCoordinates directData).gram 58).dimension = 18 :=
  mixed_dimension_of_queries directData 58 3 18
    mixed_representative_code058 mixed_gram_dimension003

theorem mixed_shape_code058 :
    directData.mixedMaps[58]!.representative < 5 ∧
      directData.mixedMaps[58]!.signs.size = directData.mixedMaps[58]!.pairNumbers.size ∧
      directData.mixedMaps[58]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 58).dimension := by
  apply mixed_shape_of_queries directData 58 3 18
    mixed_representative_code058 (by decide)
  · rw [mixed_signs_code058]
    decide
  · rw [mixed_numbers_code058]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
