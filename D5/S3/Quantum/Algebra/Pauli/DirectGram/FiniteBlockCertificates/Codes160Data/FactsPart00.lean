/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/FactsPart00.holo_map_data_code160
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers160 : Array Nat := #[33, 225, 475, 706, 921, 1906, 2131, 2256, 162, 98, 1106, 962, 1011, 1059]
def holoSigns160 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code160 :
    (directData.holoMaps[160]!.representative,
      directData.holoMaps[160]!.pairNumbers,
      directData.holoMaps[160]!.signs) =
        (2,holoNumbers160,holoSigns160) := by
  exact projection_of_list_query directData.holoMaps 160
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers160,holoSigns160) (by decide +kernel)

theorem holo_representative_code160 : directData.holoMaps[160]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers160 holoSigns160 holo_map_data_code160

theorem holo_numbers_code160 : directData.holoMaps[160]!.pairNumbers = holoNumbers160 :=
  map_numbers_of_tuple _ 2 holoNumbers160 holoSigns160 holo_map_data_code160

theorem holo_signs_code160 : directData.holoMaps[160]!.signs = holoSigns160 :=
  map_signs_of_tuple _ 2 holoNumbers160 holoSigns160 holo_map_data_code160

theorem holo_dimension_code160 :
    ((holoCoordinates directData).gram 160).dimension = 14 :=
  holo_dimension_of_queries directData 160 2 14
    holo_representative_code160 holo_gram_dimension002

theorem holo_shape_code160 :
    directData.holoMaps[160]!.representative < 5 ∧
      directData.holoMaps[160]!.signs.size = directData.holoMaps[160]!.pairNumbers.size ∧
      directData.holoMaps[160]!.pairNumbers.size =
        ((holoCoordinates directData).gram 160).dimension := by
  apply holo_shape_of_queries directData 160 2 14
    holo_representative_code160 (by decide)
  · rw [holo_signs_code160]
    decide
  · rw [holo_numbers_code160]
    decide
  · exact holo_gram_dimension002

def mixedNumbers160 : Array Nat := #[33, 231, 503, 772, 1041, 2726, 3406, 4086, 165, 99, 2013, 2285, 2356, 2427, 3122, 3802, 4482, 2211, 2145, 2079, 1560, 1758, 1692, 1626, 1098, 1296, 1230, 1164]
def mixedSigns160 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code160 :
    (directData.mixedMaps[160]!.representative,
      directData.mixedMaps[160]!.pairNumbers,
      directData.mixedMaps[160]!.signs) =
        (2,mixedNumbers160,mixedSigns160) := by
  exact projection_of_list_query directData.mixedMaps 160
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers160,mixedSigns160) (by decide +kernel)

theorem mixed_representative_code160 : directData.mixedMaps[160]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers160 mixedSigns160 mixed_map_data_code160

theorem mixed_numbers_code160 : directData.mixedMaps[160]!.pairNumbers = mixedNumbers160 :=
  map_numbers_of_tuple _ 2 mixedNumbers160 mixedSigns160 mixed_map_data_code160

theorem mixed_signs_code160 : directData.mixedMaps[160]!.signs = mixedSigns160 :=
  map_signs_of_tuple _ 2 mixedNumbers160 mixedSigns160 mixed_map_data_code160

theorem mixed_dimension_code160 :
    ((mixedCoordinates directData).gram 160).dimension = 28 :=
  mixed_dimension_of_queries directData 160 2 28
    mixed_representative_code160 mixed_gram_dimension002

theorem mixed_shape_code160 :
    directData.mixedMaps[160]!.representative < 5 ∧
      directData.mixedMaps[160]!.signs.size = directData.mixedMaps[160]!.pairNumbers.size ∧
      directData.mixedMaps[160]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 160).dimension := by
  apply mixed_shape_of_queries directData 160 2 28
    mixed_representative_code160 (by decide)
  · rw [mixed_signs_code160]
    decide
  · rw [mixed_numbers_code160]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers161 : Array Nat := #[241, 1585, 1687, 1654, 1620, 1435, 1128, 2141, 2216]
def holoSigns161 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code161 :
    (directData.holoMaps[161]!.representative,
      directData.holoMaps[161]!.pairNumbers,
      directData.holoMaps[161]!.signs) =
        (3,holoNumbers161,holoSigns161) := by
  exact projection_of_list_query directData.holoMaps 161
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers161,holoSigns161) (by decide +kernel)

theorem holo_representative_code161 : directData.holoMaps[161]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers161 holoSigns161 holo_map_data_code161

theorem holo_numbers_code161 : directData.holoMaps[161]!.pairNumbers = holoNumbers161 :=
  map_numbers_of_tuple _ 3 holoNumbers161 holoSigns161 holo_map_data_code161

theorem holo_signs_code161 : directData.holoMaps[161]!.signs = holoSigns161 :=
  map_signs_of_tuple _ 3 holoNumbers161 holoSigns161 holo_map_data_code161

theorem holo_dimension_code161 :
    ((holoCoordinates directData).gram 161).dimension = 9 :=
  holo_dimension_of_queries directData 161 3 9
    holo_representative_code161 holo_gram_dimension003

theorem holo_shape_code161 :
    directData.holoMaps[161]!.representative < 5 ∧
      directData.holoMaps[161]!.signs.size = directData.holoMaps[161]!.pairNumbers.size ∧
      directData.holoMaps[161]!.pairNumbers.size =
        ((holoCoordinates directData).gram 161).dimension := by
  apply holo_shape_of_queries directData 161 3 9
    holo_representative_code161 (by decide)
  · rw [holo_signs_code161]
    decide
  · rw [holo_numbers_code161]
    decide
  · exact holo_gram_dimension003

def mixedNumbers161 : Array Nat := #[247, 2050, 2248, 2182, 2116, 1786, 1318, 2512, 2710, 2644, 2578, 3085, 3034, 2974, 3416, 3812, 4076, 4472]
def mixedSigns161 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code161 :
    (directData.mixedMaps[161]!.representative,
      directData.mixedMaps[161]!.pairNumbers,
      directData.mixedMaps[161]!.signs) =
        (3,mixedNumbers161,mixedSigns161) := by
  exact projection_of_list_query directData.mixedMaps 161
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers161,mixedSigns161) (by decide +kernel)

theorem mixed_representative_code161 : directData.mixedMaps[161]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers161 mixedSigns161 mixed_map_data_code161

theorem mixed_numbers_code161 : directData.mixedMaps[161]!.pairNumbers = mixedNumbers161 :=
  map_numbers_of_tuple _ 3 mixedNumbers161 mixedSigns161 mixed_map_data_code161

theorem mixed_signs_code161 : directData.mixedMaps[161]!.signs = mixedSigns161 :=
  map_signs_of_tuple _ 3 mixedNumbers161 mixedSigns161 mixed_map_data_code161

theorem mixed_dimension_code161 :
    ((mixedCoordinates directData).gram 161).dimension = 18 :=
  mixed_dimension_of_queries directData 161 3 18
    mixed_representative_code161 mixed_gram_dimension003

theorem mixed_shape_code161 :
    directData.mixedMaps[161]!.representative < 5 ∧
      directData.mixedMaps[161]!.signs.size = directData.mixedMaps[161]!.pairNumbers.size ∧
      directData.mixedMaps[161]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 161).dimension := by
  apply mixed_shape_of_queries directData 161 3 18
    mixed_representative_code161 (by decide)
  · rw [mixed_signs_code161]
    decide
  · rw [mixed_numbers_code161]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers162 : Array Nat := #[26, 218, 468, 699, 914, 1905, 2130, 2255, 155, 91, 969, 1113, 1066, 1018]
def holoSigns162 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code162 :
    (directData.holoMaps[162]!.representative,
      directData.holoMaps[162]!.pairNumbers,
      directData.holoMaps[162]!.signs) =
        (2,holoNumbers162,holoSigns162) := by
  exact projection_of_list_query directData.holoMaps 162
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers162,holoSigns162) (by decide +kernel)

theorem holo_representative_code162 : directData.holoMaps[162]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers162 holoSigns162 holo_map_data_code162

theorem holo_numbers_code162 : directData.holoMaps[162]!.pairNumbers = holoNumbers162 :=
  map_numbers_of_tuple _ 2 holoNumbers162 holoSigns162 holo_map_data_code162

theorem holo_signs_code162 : directData.holoMaps[162]!.signs = holoSigns162 :=
  map_signs_of_tuple _ 2 holoNumbers162 holoSigns162 holo_map_data_code162

theorem holo_dimension_code162 :
    ((holoCoordinates directData).gram 162).dimension = 14 :=
  holo_dimension_of_queries directData 162 2 14
    holo_representative_code162 holo_gram_dimension002

theorem holo_shape_code162 :
    directData.holoMaps[162]!.representative < 5 ∧
      directData.holoMaps[162]!.signs.size = directData.holoMaps[162]!.pairNumbers.size ∧
      directData.holoMaps[162]!.pairNumbers.size =
        ((holoCoordinates directData).gram 162).dimension := by
  apply holo_shape_of_queries directData 162 2 14
    holo_representative_code162 (by decide)
  · rw [holo_signs_code162]
    decide
  · rw [holo_numbers_code162]
    decide
  · exact holo_gram_dimension002

def mixedNumbers162 : Array Nat := #[26, 224, 496, 765, 1034, 2725, 3405, 4085, 158, 92, 1544, 1816, 1887, 1958, 3055, 3735, 4415, 1742, 1676, 1610, 1105, 1303, 1237, 1171, 2029, 2227, 2161, 2095]
def mixedSigns162 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code162 :
    (directData.mixedMaps[162]!.representative,
      directData.mixedMaps[162]!.pairNumbers,
      directData.mixedMaps[162]!.signs) =
        (2,mixedNumbers162,mixedSigns162) := by
  exact projection_of_list_query directData.mixedMaps 162
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers162,mixedSigns162) (by decide +kernel)

theorem mixed_representative_code162 : directData.mixedMaps[162]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers162 mixedSigns162 mixed_map_data_code162

theorem mixed_numbers_code162 : directData.mixedMaps[162]!.pairNumbers = mixedNumbers162 :=
  map_numbers_of_tuple _ 2 mixedNumbers162 mixedSigns162 mixed_map_data_code162

theorem mixed_signs_code162 : directData.mixedMaps[162]!.signs = mixedSigns162 :=
  map_signs_of_tuple _ 2 mixedNumbers162 mixedSigns162 mixed_map_data_code162

theorem mixed_dimension_code162 :
    ((mixedCoordinates directData).gram 162).dimension = 28 :=
  mixed_dimension_of_queries directData 162 2 28
    mixed_representative_code162 mixed_gram_dimension002

theorem mixed_shape_code162 :
    directData.mixedMaps[162]!.representative < 5 ∧
      directData.mixedMaps[162]!.signs.size = directData.mixedMaps[162]!.pairNumbers.size ∧
      directData.mixedMaps[162]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 162).dimension := by
  apply mixed_shape_of_queries directData 162 2 28
    mixed_representative_code162 (by decide)
  · rw [mixed_signs_code162]
    decide
  · rw [mixed_numbers_code162]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers163 : Array Nat := #[240, 1305, 1428, 1388, 1347, 1129, 1694, 2140, 2205]
def holoSigns163 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code163 :
    (directData.holoMaps[163]!.representative,
      directData.holoMaps[163]!.pairNumbers,
      directData.holoMaps[163]!.signs) =
        (3,holoNumbers163,holoSigns163) := by
  exact projection_of_list_query directData.holoMaps 163
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers163,holoSigns163) (by decide +kernel)

theorem holo_representative_code163 : directData.holoMaps[163]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers163 holoSigns163 holo_map_data_code163

theorem holo_numbers_code163 : directData.holoMaps[163]!.pairNumbers = holoNumbers163 :=
  map_numbers_of_tuple _ 3 holoNumbers163 holoSigns163 holo_map_data_code163

theorem holo_signs_code163 : directData.holoMaps[163]!.signs = holoSigns163 :=
  map_signs_of_tuple _ 3 holoNumbers163 holoSigns163 holo_map_data_code163

theorem holo_dimension_code163 :
    ((holoCoordinates directData).gram 163).dimension = 9 :=
  holo_dimension_of_queries directData 163 3 9
    holo_representative_code163 holo_gram_dimension003

theorem holo_shape_code163 :
    directData.holoMaps[163]!.representative < 5 ∧
      directData.holoMaps[163]!.signs.size = directData.holoMaps[163]!.pairNumbers.size ∧
      directData.holoMaps[163]!.pairNumbers.size =
        ((holoCoordinates directData).gram 163).dimension := by
  apply holo_shape_of_queries directData 163 3 9
    holo_representative_code163 (by decide)
  · rw [holo_signs_code163]
    decide
  · rw [holo_numbers_code163]
    decide
  · exact holo_gram_dimension003

def mixedNumbers163 : Array Nat := #[246, 1581, 1779, 1713, 1647, 1319, 2255, 2505, 2703, 2637, 2571, 3018, 2981, 3101, 3415, 3745, 4075, 4405]
def mixedSigns163 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code163 :
    (directData.mixedMaps[163]!.representative,
      directData.mixedMaps[163]!.pairNumbers,
      directData.mixedMaps[163]!.signs) =
        (3,mixedNumbers163,mixedSigns163) := by
  exact projection_of_list_query directData.mixedMaps 163
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers163,mixedSigns163) (by decide +kernel)

theorem mixed_representative_code163 : directData.mixedMaps[163]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers163 mixedSigns163 mixed_map_data_code163

theorem mixed_numbers_code163 : directData.mixedMaps[163]!.pairNumbers = mixedNumbers163 :=
  map_numbers_of_tuple _ 3 mixedNumbers163 mixedSigns163 mixed_map_data_code163

theorem mixed_signs_code163 : directData.mixedMaps[163]!.signs = mixedSigns163 :=
  map_signs_of_tuple _ 3 mixedNumbers163 mixedSigns163 mixed_map_data_code163

theorem mixed_dimension_code163 :
    ((mixedCoordinates directData).gram 163).dimension = 18 :=
  mixed_dimension_of_queries directData 163 3 18
    mixed_representative_code163 mixed_gram_dimension003

theorem mixed_shape_code163 :
    directData.mixedMaps[163]!.representative < 5 ∧
      directData.mixedMaps[163]!.signs.size = directData.mixedMaps[163]!.pairNumbers.size ∧
      directData.mixedMaps[163]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 163).dimension := by
  apply mixed_shape_of_queries directData 163 3 18
    mixed_representative_code163 (by decide)
  · rw [mixed_signs_code163]
    decide
  · rw [mixed_numbers_code163]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers164 : Array Nat := #[229, 291, 471, 412, 352, 707, 920, 1156, 1110]
def holoSigns164 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code164 :
    (directData.holoMaps[164]!.representative,
      directData.holoMaps[164]!.pairNumbers,
      directData.holoMaps[164]!.signs) =
        (3,holoNumbers164,holoSigns164) := by
  exact projection_of_list_query directData.holoMaps 164
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers164,holoSigns164) (by decide +kernel)

theorem holo_representative_code164 : directData.holoMaps[164]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers164 holoSigns164 holo_map_data_code164

theorem holo_numbers_code164 : directData.holoMaps[164]!.pairNumbers = holoNumbers164 :=
  map_numbers_of_tuple _ 3 holoNumbers164 holoSigns164 holo_map_data_code164

theorem holo_signs_code164 : directData.holoMaps[164]!.signs = holoSigns164 :=
  map_signs_of_tuple _ 3 holoNumbers164 holoSigns164 holo_map_data_code164

theorem holo_dimension_code164 :
    ((holoCoordinates directData).gram 164).dimension = 9 :=
  holo_dimension_of_queries directData 164 3 9
    holo_representative_code164 holo_gram_dimension003

theorem holo_shape_code164 :
    directData.holoMaps[164]!.representative < 5 ∧
      directData.holoMaps[164]!.signs.size = directData.holoMaps[164]!.pairNumbers.size ∧
      directData.holoMaps[164]!.pairNumbers.size =
        ((holoCoordinates directData).gram 164).dimension := by
  apply holo_shape_of_queries directData 164 3 9
    holo_representative_code164 (by decide)
  · rw [holo_signs_code164]
    decide
  · rw [holo_numbers_code164]
    decide
  · exact holo_gram_dimension003

def mixedNumbers164 : Array Nat := #[235, 301, 499, 433, 367, 773, 1040, 2017, 2215, 2149, 2083, 2281, 2360, 2423, 1762, 1828, 1300, 1366]
def mixedSigns164 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code164 :
    (directData.mixedMaps[164]!.representative,
      directData.mixedMaps[164]!.pairNumbers,
      directData.mixedMaps[164]!.signs) =
        (3,mixedNumbers164,mixedSigns164) := by
  exact projection_of_list_query directData.mixedMaps 164
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers164,mixedSigns164) (by decide +kernel)

theorem mixed_representative_code164 : directData.mixedMaps[164]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers164 mixedSigns164 mixed_map_data_code164

theorem mixed_numbers_code164 : directData.mixedMaps[164]!.pairNumbers = mixedNumbers164 :=
  map_numbers_of_tuple _ 3 mixedNumbers164 mixedSigns164 mixed_map_data_code164

theorem mixed_signs_code164 : directData.mixedMaps[164]!.signs = mixedSigns164 :=
  map_signs_of_tuple _ 3 mixedNumbers164 mixedSigns164 mixed_map_data_code164

theorem mixed_dimension_code164 :
    ((mixedCoordinates directData).gram 164).dimension = 18 :=
  mixed_dimension_of_queries directData 164 3 18
    mixed_representative_code164 mixed_gram_dimension003

theorem mixed_shape_code164 :
    directData.mixedMaps[164]!.representative < 5 ∧
      directData.mixedMaps[164]!.signs.size = directData.mixedMaps[164]!.pairNumbers.size ∧
      directData.mixedMaps[164]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 164).dimension := by
  apply mixed_shape_of_queries directData 164 3 18
    mixed_representative_code164 (by decide)
  · rw [mixed_signs_code164]
    decide
  · rw [mixed_numbers_code164]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers165 : Array Nat := #[487, 1691, 1723]
def holoSigns165 : Array Int := #[1, 1, 1]

theorem holo_map_data_code165 :
    (directData.holoMaps[165]!.representative,
      directData.holoMaps[165]!.pairNumbers,
      directData.holoMaps[165]!.signs) =
        (4,holoNumbers165,holoSigns165) := by
  exact projection_of_list_query directData.holoMaps 165
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers165,holoSigns165) (by decide +kernel)

theorem holo_representative_code165 : directData.holoMaps[165]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers165 holoSigns165 holo_map_data_code165

theorem holo_numbers_code165 : directData.holoMaps[165]!.pairNumbers = holoNumbers165 :=
  map_numbers_of_tuple _ 4 holoNumbers165 holoSigns165 holo_map_data_code165

theorem holo_signs_code165 : directData.holoMaps[165]!.signs = holoSigns165 :=
  map_signs_of_tuple _ 4 holoNumbers165 holoSigns165 holo_map_data_code165

theorem holo_dimension_code165 :
    ((holoCoordinates directData).gram 165).dimension = 3 :=
  holo_dimension_of_queries directData 165 4 3
    holo_representative_code165 holo_gram_dimension004

theorem holo_shape_code165 :
    directData.holoMaps[165]!.representative < 5 ∧
      directData.holoMaps[165]!.signs.size = directData.holoMaps[165]!.pairNumbers.size ∧
      directData.holoMaps[165]!.pairNumbers.size =
        ((holoCoordinates directData).gram 165).dimension := by
  apply holo_shape_of_queries directData 165 4 3
    holo_representative_code165 (by decide)
  · rw [holo_signs_code165]
    decide
  · rw [holo_numbers_code165]
    decide
  · exact holo_gram_dimension004

def mixedNumbers165 : Array Nat := #[515, 2252, 2318, 2714, 2780, 3089]
def mixedSigns165 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code165 :
    (directData.mixedMaps[165]!.representative,
      directData.mixedMaps[165]!.pairNumbers,
      directData.mixedMaps[165]!.signs) =
        (4,mixedNumbers165,mixedSigns165) := by
  exact projection_of_list_query directData.mixedMaps 165
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers165,mixedSigns165) (by decide +kernel)

theorem mixed_representative_code165 : directData.mixedMaps[165]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers165 mixedSigns165 mixed_map_data_code165

theorem mixed_numbers_code165 : directData.mixedMaps[165]!.pairNumbers = mixedNumbers165 :=
  map_numbers_of_tuple _ 4 mixedNumbers165 mixedSigns165 mixed_map_data_code165

theorem mixed_signs_code165 : directData.mixedMaps[165]!.signs = mixedSigns165 :=
  map_signs_of_tuple _ 4 mixedNumbers165 mixedSigns165 mixed_map_data_code165

theorem mixed_dimension_code165 :
    ((mixedCoordinates directData).gram 165).dimension = 6 :=
  mixed_dimension_of_queries directData 165 4 6
    mixed_representative_code165 mixed_gram_dimension004

theorem mixed_shape_code165 :
    directData.mixedMaps[165]!.representative < 5 ∧
      directData.mixedMaps[165]!.signs.size = directData.mixedMaps[165]!.pairNumbers.size ∧
      directData.mixedMaps[165]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 165).dimension := by
  apply mixed_shape_of_queries directData 165 4 6
    mixed_representative_code165 (by decide)
  · rw [mixed_signs_code165]
    decide
  · rw [mixed_numbers_code165]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers166 : Array Nat := #[222, 284, 464, 405, 345, 700, 913, 1117, 1163]
def holoSigns166 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code166 :
    (directData.holoMaps[166]!.representative,
      directData.holoMaps[166]!.pairNumbers,
      directData.holoMaps[166]!.signs) =
        (3,holoNumbers166,holoSigns166) := by
  exact projection_of_list_query directData.holoMaps 166
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers166,holoSigns166) (by decide +kernel)

theorem holo_representative_code166 : directData.holoMaps[166]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers166 holoSigns166 holo_map_data_code166

theorem holo_numbers_code166 : directData.holoMaps[166]!.pairNumbers = holoNumbers166 :=
  map_numbers_of_tuple _ 3 holoNumbers166 holoSigns166 holo_map_data_code166

theorem holo_signs_code166 : directData.holoMaps[166]!.signs = holoSigns166 :=
  map_signs_of_tuple _ 3 holoNumbers166 holoSigns166 holo_map_data_code166

theorem holo_dimension_code166 :
    ((holoCoordinates directData).gram 166).dimension = 9 :=
  holo_dimension_of_queries directData 166 3 9
    holo_representative_code166 holo_gram_dimension003

theorem holo_shape_code166 :
    directData.holoMaps[166]!.representative < 5 ∧
      directData.holoMaps[166]!.signs.size = directData.holoMaps[166]!.pairNumbers.size ∧
      directData.holoMaps[166]!.pairNumbers.size =
        ((holoCoordinates directData).gram 166).dimension := by
  apply holo_shape_of_queries directData 166 3 9
    holo_representative_code166 (by decide)
  · rw [holo_signs_code166]
    decide
  · rw [holo_numbers_code166]
    decide
  · exact holo_gram_dimension003

def mixedNumbers166 : Array Nat := #[228, 294, 492, 426, 360, 766, 1033, 1548, 1746, 1680, 1614, 1812, 1891, 1954, 1307, 1373, 2231, 2297]
def mixedSigns166 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code166 :
    (directData.mixedMaps[166]!.representative,
      directData.mixedMaps[166]!.pairNumbers,
      directData.mixedMaps[166]!.signs) =
        (3,mixedNumbers166,mixedSigns166) := by
  exact projection_of_list_query directData.mixedMaps 166
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers166,mixedSigns166) (by decide +kernel)

theorem mixed_representative_code166 : directData.mixedMaps[166]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers166 mixedSigns166 mixed_map_data_code166

theorem mixed_numbers_code166 : directData.mixedMaps[166]!.pairNumbers = mixedNumbers166 :=
  map_numbers_of_tuple _ 3 mixedNumbers166 mixedSigns166 mixed_map_data_code166

theorem mixed_signs_code166 : directData.mixedMaps[166]!.signs = mixedSigns166 :=
  map_signs_of_tuple _ 3 mixedNumbers166 mixedSigns166 mixed_map_data_code166

theorem mixed_dimension_code166 :
    ((mixedCoordinates directData).gram 166).dimension = 18 :=
  mixed_dimension_of_queries directData 166 3 18
    mixed_representative_code166 mixed_gram_dimension003

theorem mixed_shape_code166 :
    directData.mixedMaps[166]!.representative < 5 ∧
      directData.mixedMaps[166]!.signs.size = directData.mixedMaps[166]!.pairNumbers.size ∧
      directData.mixedMaps[166]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 166).dimension := by
  apply mixed_shape_of_queries directData 166 3 18
    mixed_representative_code166 (by decide)
  · rw [mixed_signs_code166]
    decide
  · rw [mixed_numbers_code166]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers167 : Array Nat := #[486, 1432, 1471]
def holoSigns167 : Array Int := #[1, 1, 1]

theorem holo_map_data_code167 :
    (directData.holoMaps[167]!.representative,
      directData.holoMaps[167]!.pairNumbers,
      directData.holoMaps[167]!.signs) =
        (4,holoNumbers167,holoSigns167) := by
  exact projection_of_list_query directData.holoMaps 167
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers167,holoSigns167) (by decide +kernel)

theorem holo_representative_code167 : directData.holoMaps[167]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers167 holoSigns167 holo_map_data_code167

theorem holo_numbers_code167 : directData.holoMaps[167]!.pairNumbers = holoNumbers167 :=
  map_numbers_of_tuple _ 4 holoNumbers167 holoSigns167 holo_map_data_code167

theorem holo_signs_code167 : directData.holoMaps[167]!.signs = holoSigns167 :=
  map_signs_of_tuple _ 4 holoNumbers167 holoSigns167 holo_map_data_code167

theorem holo_dimension_code167 :
    ((holoCoordinates directData).gram 167).dimension = 3 :=
  holo_dimension_of_queries directData 167 4 3
    holo_representative_code167 holo_gram_dimension004

theorem holo_shape_code167 :
    directData.holoMaps[167]!.representative < 5 ∧
      directData.holoMaps[167]!.signs.size = directData.holoMaps[167]!.pairNumbers.size ∧
      directData.holoMaps[167]!.pairNumbers.size =
        ((holoCoordinates directData).gram 167).dimension := by
  apply holo_shape_of_queries directData 167 4 3
    holo_representative_code167 (by decide)
  · rw [holo_signs_code167]
    decide
  · rw [holo_numbers_code167]
    decide
  · exact holo_gram_dimension004

def mixedNumbers167 : Array Nat := #[514, 1783, 1849, 2707, 2773, 3022]
def mixedSigns167 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code167 :
    (directData.mixedMaps[167]!.representative,
      directData.mixedMaps[167]!.pairNumbers,
      directData.mixedMaps[167]!.signs) =
        (4,mixedNumbers167,mixedSigns167) := by
  exact projection_of_list_query directData.mixedMaps 167
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers167,mixedSigns167) (by decide +kernel)

theorem mixed_representative_code167 : directData.mixedMaps[167]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers167 mixedSigns167 mixed_map_data_code167

theorem mixed_numbers_code167 : directData.mixedMaps[167]!.pairNumbers = mixedNumbers167 :=
  map_numbers_of_tuple _ 4 mixedNumbers167 mixedSigns167 mixed_map_data_code167

theorem mixed_signs_code167 : directData.mixedMaps[167]!.signs = mixedSigns167 :=
  map_signs_of_tuple _ 4 mixedNumbers167 mixedSigns167 mixed_map_data_code167

theorem mixed_dimension_code167 :
    ((mixedCoordinates directData).gram 167).dimension = 6 :=
  mixed_dimension_of_queries directData 167 4 6
    mixed_representative_code167 mixed_gram_dimension004

theorem mixed_shape_code167 :
    directData.mixedMaps[167]!.representative < 5 ∧
      directData.mixedMaps[167]!.signs.size = directData.mixedMaps[167]!.pairNumbers.size ∧
      directData.mixedMaps[167]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 167).dimension := by
  apply mixed_shape_of_queries directData 167 4 6
    mixed_representative_code167 (by decide)
  · rw [mixed_signs_code167]
    decide
  · rw [mixed_numbers_code167]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers168 : Array Nat := #[32, 161, 415, 650, 869, 1879, 2114, 2249, 99, 226, 1058, 961, 1107, 1012]
def holoSigns168 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code168 :
    (directData.holoMaps[168]!.representative,
      directData.holoMaps[168]!.pairNumbers,
      directData.holoMaps[168]!.signs) =
        (2,holoNumbers168,holoSigns168) := by
  exact projection_of_list_query directData.holoMaps 168
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers168,holoSigns168) (by decide +kernel)

theorem holo_representative_code168 : directData.holoMaps[168]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers168 holoSigns168 holo_map_data_code168

theorem holo_numbers_code168 : directData.holoMaps[168]!.pairNumbers = holoNumbers168 :=
  map_numbers_of_tuple _ 2 holoNumbers168 holoSigns168 holo_map_data_code168

theorem holo_signs_code168 : directData.holoMaps[168]!.signs = holoSigns168 :=
  map_signs_of_tuple _ 2 holoNumbers168 holoSigns168 holo_map_data_code168

theorem holo_dimension_code168 :
    ((holoCoordinates directData).gram 168).dimension = 14 :=
  holo_dimension_of_queries directData 168 2 14
    holo_representative_code168 holo_gram_dimension002

theorem holo_shape_code168 :
    directData.holoMaps[168]!.representative < 5 ∧
      directData.holoMaps[168]!.signs.size = directData.holoMaps[168]!.pairNumbers.size ∧
      directData.holoMaps[168]!.pairNumbers.size =
        ((holoCoordinates directData).gram 168).dimension := by
  apply holo_shape_of_queries directData 168 2 14
    holo_representative_code168 (by decide)
  · rw [holo_signs_code168]
    decide
  · rw [holo_numbers_code168]
    decide
  · exact holo_gram_dimension002

def mixedNumbers168 : Array Nat := #[32, 164, 436, 705, 974, 2659, 3339, 4019, 100, 232, 2012, 2284, 2355, 2426, 3121, 3801, 4481, 2144, 2080, 2212, 1559, 1691, 1627, 1759, 1097, 1229, 1165, 1297]
def mixedSigns168 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code168 :
    (directData.mixedMaps[168]!.representative,
      directData.mixedMaps[168]!.pairNumbers,
      directData.mixedMaps[168]!.signs) =
        (2,mixedNumbers168,mixedSigns168) := by
  exact projection_of_list_query directData.mixedMaps 168
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers168,mixedSigns168) (by decide +kernel)

theorem mixed_representative_code168 : directData.mixedMaps[168]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers168 mixedSigns168 mixed_map_data_code168

theorem mixed_numbers_code168 : directData.mixedMaps[168]!.pairNumbers = mixedNumbers168 :=
  map_numbers_of_tuple _ 2 mixedNumbers168 mixedSigns168 mixed_map_data_code168

theorem mixed_signs_code168 : directData.mixedMaps[168]!.signs = mixedSigns168 :=
  map_signs_of_tuple _ 2 mixedNumbers168 mixedSigns168 mixed_map_data_code168

theorem mixed_dimension_code168 :
    ((mixedCoordinates directData).gram 168).dimension = 28 :=
  mixed_dimension_of_queries directData 168 2 28
    mixed_representative_code168 mixed_gram_dimension002

theorem mixed_shape_code168 :
    directData.mixedMaps[168]!.representative < 5 ∧
      directData.mixedMaps[168]!.signs.size = directData.mixedMaps[168]!.pairNumbers.size ∧
      directData.mixedMaps[168]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 168).dimension := by
  apply mixed_shape_of_queries directData 168 2 28
    mixed_representative_code168 (by decide)
  · rw [mixed_signs_code168]
    decide
  · rw [mixed_numbers_code168]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers169 : Array Nat := #[177, 1584, 1653, 1621, 1688, 1394, 1080, 2124, 2215]
def holoSigns169 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code169 :
    (directData.holoMaps[169]!.representative,
      directData.holoMaps[169]!.pairNumbers,
      directData.holoMaps[169]!.signs) =
        (3,holoNumbers169,holoSigns169) := by
  exact projection_of_list_query directData.holoMaps 169
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers169,holoSigns169) (by decide +kernel)

theorem holo_representative_code169 : directData.holoMaps[169]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers169 holoSigns169 holo_map_data_code169

theorem holo_numbers_code169 : directData.holoMaps[169]!.pairNumbers = holoNumbers169 :=
  map_numbers_of_tuple _ 3 holoNumbers169 holoSigns169 holo_map_data_code169

theorem holo_signs_code169 : directData.holoMaps[169]!.signs = holoSigns169 :=
  map_signs_of_tuple _ 3 holoNumbers169 holoSigns169 holo_map_data_code169

theorem holo_dimension_code169 :
    ((holoCoordinates directData).gram 169).dimension = 9 :=
  holo_dimension_of_queries directData 169 3 9
    holo_representative_code169 holo_gram_dimension003

theorem holo_shape_code169 :
    directData.holoMaps[169]!.representative < 5 ∧
      directData.holoMaps[169]!.signs.size = directData.holoMaps[169]!.pairNumbers.size ∧
      directData.holoMaps[169]!.pairNumbers.size =
        ((holoCoordinates directData).gram 169).dimension := by
  apply holo_shape_of_queries directData 169 3 9
    holo_representative_code169 (by decide)
  · rw [holo_signs_code169]
    decide
  · rw [holo_numbers_code169]
    decide
  · exact holo_gram_dimension003

def mixedNumbers169 : Array Nat := #[180, 2049, 2181, 2117, 2249, 1719, 1251, 2511, 2643, 2579, 2711, 3084, 3033, 2973, 3349, 3811, 4009, 4471]
def mixedSigns169 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code169 :
    (directData.mixedMaps[169]!.representative,
      directData.mixedMaps[169]!.pairNumbers,
      directData.mixedMaps[169]!.signs) =
        (3,mixedNumbers169,mixedSigns169) := by
  exact projection_of_list_query directData.mixedMaps 169
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers169,mixedSigns169) (by decide +kernel)

theorem mixed_representative_code169 : directData.mixedMaps[169]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers169 mixedSigns169 mixed_map_data_code169

theorem mixed_numbers_code169 : directData.mixedMaps[169]!.pairNumbers = mixedNumbers169 :=
  map_numbers_of_tuple _ 3 mixedNumbers169 mixedSigns169 mixed_map_data_code169

theorem mixed_signs_code169 : directData.mixedMaps[169]!.signs = mixedSigns169 :=
  map_signs_of_tuple _ 3 mixedNumbers169 mixedSigns169 mixed_map_data_code169

theorem mixed_dimension_code169 :
    ((mixedCoordinates directData).gram 169).dimension = 18 :=
  mixed_dimension_of_queries directData 169 3 18
    mixed_representative_code169 mixed_gram_dimension003

theorem mixed_shape_code169 :
    directData.mixedMaps[169]!.representative < 5 ∧
      directData.mixedMaps[169]!.signs.size = directData.mixedMaps[169]!.pairNumbers.size ∧
      directData.mixedMaps[169]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 169).dimension := by
  apply mixed_shape_of_queries directData 169 3 18
    mixed_representative_code169 (by decide)
  · rw [mixed_signs_code169]
    decide
  · rw [mixed_numbers_code169]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers170 : Array Nat := #[25, 154, 408, 643, 862, 1878, 2113, 2248, 92, 219, 968, 1065, 1019, 1114]
def holoSigns170 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code170 :
    (directData.holoMaps[170]!.representative,
      directData.holoMaps[170]!.pairNumbers,
      directData.holoMaps[170]!.signs) =
        (2,holoNumbers170,holoSigns170) := by
  exact projection_of_list_query directData.holoMaps 170
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers170,holoSigns170) (by decide +kernel)

theorem holo_representative_code170 : directData.holoMaps[170]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers170 holoSigns170 holo_map_data_code170

theorem holo_numbers_code170 : directData.holoMaps[170]!.pairNumbers = holoNumbers170 :=
  map_numbers_of_tuple _ 2 holoNumbers170 holoSigns170 holo_map_data_code170

theorem holo_signs_code170 : directData.holoMaps[170]!.signs = holoSigns170 :=
  map_signs_of_tuple _ 2 holoNumbers170 holoSigns170 holo_map_data_code170

theorem holo_dimension_code170 :
    ((holoCoordinates directData).gram 170).dimension = 14 :=
  holo_dimension_of_queries directData 170 2 14
    holo_representative_code170 holo_gram_dimension002

theorem holo_shape_code170 :
    directData.holoMaps[170]!.representative < 5 ∧
      directData.holoMaps[170]!.signs.size = directData.holoMaps[170]!.pairNumbers.size ∧
      directData.holoMaps[170]!.pairNumbers.size =
        ((holoCoordinates directData).gram 170).dimension := by
  apply holo_shape_of_queries directData 170 2 14
    holo_representative_code170 (by decide)
  · rw [holo_signs_code170]
    decide
  · rw [holo_numbers_code170]
    decide
  · exact holo_gram_dimension002

def mixedNumbers170 : Array Nat := #[25, 157, 429, 698, 967, 2658, 3338, 4018, 93, 225, 1543, 1815, 1886, 1957, 3054, 3734, 4414, 1675, 1611, 1743, 1104, 1236, 1172, 1304, 2028, 2160, 2096, 2228]
def mixedSigns170 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code170 :
    (directData.mixedMaps[170]!.representative,
      directData.mixedMaps[170]!.pairNumbers,
      directData.mixedMaps[170]!.signs) =
        (2,mixedNumbers170,mixedSigns170) := by
  exact projection_of_list_query directData.mixedMaps 170
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers170,mixedSigns170) (by decide +kernel)

theorem mixed_representative_code170 : directData.mixedMaps[170]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers170 mixedSigns170 mixed_map_data_code170

theorem mixed_numbers_code170 : directData.mixedMaps[170]!.pairNumbers = mixedNumbers170 :=
  map_numbers_of_tuple _ 2 mixedNumbers170 mixedSigns170 mixed_map_data_code170

theorem mixed_signs_code170 : directData.mixedMaps[170]!.signs = mixedSigns170 :=
  map_signs_of_tuple _ 2 mixedNumbers170 mixedSigns170 mixed_map_data_code170

theorem mixed_dimension_code170 :
    ((mixedCoordinates directData).gram 170).dimension = 28 :=
  mixed_dimension_of_queries directData 170 2 28
    mixed_representative_code170 mixed_gram_dimension002

theorem mixed_shape_code170 :
    directData.mixedMaps[170]!.representative < 5 ∧
      directData.mixedMaps[170]!.signs.size = directData.mixedMaps[170]!.pairNumbers.size ∧
      directData.mixedMaps[170]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 170).dimension := by
  apply mixed_shape_of_queries directData 170 2 28
    mixed_representative_code170 (by decide)
  · rw [mixed_signs_code170]
    decide
  · rw [mixed_numbers_code170]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
