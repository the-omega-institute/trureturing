/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/FactsPart00.holo_map_data_code080
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers080 : Array Nat := #[63, 783, 838, 892, 945, 1285, 1573, 1812, 561, 320, 1982, 1829, 1938, 1962]
def holoSigns080 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code080 :
    (directData.holoMaps[80]!.representative,
      directData.holoMaps[80]!.pairNumbers,
      directData.holoMaps[80]!.signs) =
        (2,holoNumbers080,holoSigns080) := by
  exact projection_of_list_query directData.holoMaps 80
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers080,holoSigns080) (by decide +kernel)

theorem holo_representative_code080 : directData.holoMaps[80]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers080 holoSigns080 holo_map_data_code080

theorem holo_numbers_code080 : directData.holoMaps[80]!.pairNumbers = holoNumbers080 :=
  map_numbers_of_tuple _ 2 holoNumbers080 holoSigns080 holo_map_data_code080

theorem holo_signs_code080 : directData.holoMaps[80]!.signs = holoSigns080 :=
  map_signs_of_tuple _ 2 holoNumbers080 holoSigns080 holo_map_data_code080

theorem holo_dimension_code080 :
    ((holoCoordinates directData).gram 80).dimension = 14 :=
  holo_dimension_of_queries directData 80 2 14
    holo_representative_code080 holo_gram_dimension002

theorem holo_shape_code080 :
    directData.holoMaps[80]!.representative < 5 ∧
      directData.holoMaps[80]!.signs.size = directData.holoMaps[80]!.pairNumbers.size ∧
      directData.holoMaps[80]!.pairNumbers.size =
        ((holoCoordinates directData).gram 80).dimension := by
  apply holo_shape_of_queries directData 80 2 14
    holo_representative_code080 (by decide)
  · rw [holo_signs_code080]
    decide
  · rw [holo_numbers_code080]
    decide
  · exact holo_gram_dimension002

def mixedNumbers080 : Array Nat := #[63, 861, 929, 997, 1065, 1538, 2008, 2478, 597, 330, 3831, 3899, 3967, 4035, 4310, 4384, 4458, 4221, 4158, 4095, 3192, 3588, 3525, 3459, 2532, 2928, 2865, 2799]
def mixedSigns080 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code080 :
    (directData.mixedMaps[80]!.representative,
      directData.mixedMaps[80]!.pairNumbers,
      directData.mixedMaps[80]!.signs) =
        (2,mixedNumbers080,mixedSigns080) := by
  exact projection_of_list_query directData.mixedMaps 80
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers080,mixedSigns080) (by decide +kernel)

theorem mixed_representative_code080 : directData.mixedMaps[80]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers080 mixedSigns080 mixed_map_data_code080

theorem mixed_numbers_code080 : directData.mixedMaps[80]!.pairNumbers = mixedNumbers080 :=
  map_numbers_of_tuple _ 2 mixedNumbers080 mixedSigns080 mixed_map_data_code080

theorem mixed_signs_code080 : directData.mixedMaps[80]!.signs = mixedSigns080 :=
  map_signs_of_tuple _ 2 mixedNumbers080 mixedSigns080 mixed_map_data_code080

theorem mixed_dimension_code080 :
    ((mixedCoordinates directData).gram 80).dimension = 28 :=
  mixed_dimension_of_queries directData 80 2 28
    mixed_representative_code080 mixed_gram_dimension002

theorem mixed_shape_code080 :
    directData.mixedMaps[80]!.representative < 5 ∧
      directData.mixedMaps[80]!.signs.size = directData.mixedMaps[80]!.pairNumbers.size ∧
      directData.mixedMaps[80]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 80).dimension := by
  apply mixed_shape_of_queries directData 80 2 28
    mixed_representative_code080 (by decide)
  · rw [mixed_signs_code080]
    decide
  · rw [mixed_numbers_code080]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers081 : Array Nat := #[53, 773, 828, 882, 935, 1275, 1563, 1802, 551, 310, 1839, 1992, 1972, 1948]
def holoSigns081 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code081 :
    (directData.holoMaps[81]!.representative,
      directData.holoMaps[81]!.pairNumbers,
      directData.holoMaps[81]!.signs) =
        (2,holoNumbers081,holoSigns081) := by
  exact projection_of_list_query directData.holoMaps 81
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers081,holoSigns081) (by decide +kernel)

theorem holo_representative_code081 : directData.holoMaps[81]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers081 holoSigns081 holo_map_data_code081

theorem holo_numbers_code081 : directData.holoMaps[81]!.pairNumbers = holoNumbers081 :=
  map_numbers_of_tuple _ 2 holoNumbers081 holoSigns081 holo_map_data_code081

theorem holo_signs_code081 : directData.holoMaps[81]!.signs = holoSigns081 :=
  map_signs_of_tuple _ 2 holoNumbers081 holoSigns081 holo_map_data_code081

theorem holo_dimension_code081 :
    ((holoCoordinates directData).gram 81).dimension = 14 :=
  holo_dimension_of_queries directData 81 2 14
    holo_representative_code081 holo_gram_dimension002

theorem holo_shape_code081 :
    directData.holoMaps[81]!.representative < 5 ∧
      directData.holoMaps[81]!.signs.size = directData.holoMaps[81]!.pairNumbers.size ∧
      directData.holoMaps[81]!.pairNumbers.size =
        ((holoCoordinates directData).gram 81).dimension := by
  apply holo_shape_of_queries directData 81 2 14
    holo_representative_code081 (by decide)
  · rw [holo_signs_code081]
    decide
  · rw [holo_numbers_code081]
    decide
  · exact holo_gram_dimension002

def mixedNumbers081 : Array Nat := #[53, 851, 919, 987, 1055, 1528, 1998, 2468, 587, 320, 3161, 3229, 3297, 3365, 3640, 3714, 3788, 3551, 3488, 3425, 2542, 2938, 2875, 2809, 3862, 4258, 4195, 4129]
def mixedSigns081 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code081 :
    (directData.mixedMaps[81]!.representative,
      directData.mixedMaps[81]!.pairNumbers,
      directData.mixedMaps[81]!.signs) =
        (2,mixedNumbers081,mixedSigns081) := by
  exact projection_of_list_query directData.mixedMaps 81
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers081,mixedSigns081) (by decide +kernel)

theorem mixed_representative_code081 : directData.mixedMaps[81]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers081 mixedSigns081 mixed_map_data_code081

theorem mixed_numbers_code081 : directData.mixedMaps[81]!.pairNumbers = mixedNumbers081 :=
  map_numbers_of_tuple _ 2 mixedNumbers081 mixedSigns081 mixed_map_data_code081

theorem mixed_signs_code081 : directData.mixedMaps[81]!.signs = mixedSigns081 :=
  map_signs_of_tuple _ 2 mixedNumbers081 mixedSigns081 mixed_map_data_code081

theorem mixed_dimension_code081 :
    ((mixedCoordinates directData).gram 81).dimension = 28 :=
  mixed_dimension_of_queries directData 81 2 28
    mixed_representative_code081 mixed_gram_dimension002

theorem mixed_shape_code081 :
    directData.mixedMaps[81]!.representative < 5 ∧
      directData.mixedMaps[81]!.signs.size = directData.mixedMaps[81]!.pairNumbers.size ∧
      directData.mixedMaps[81]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 81).dimension := by
  apply mixed_shape_of_queries directData 81 2 28
    mixed_representative_code081 (by decide)
  · rw [mixed_signs_code081]
    decide
  · rw [mixed_numbers_code081]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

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

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers083 : Array Nat := #[780, 989, 1268, 1227, 1182, 1564, 1801, 1999, 2021]
def holoSigns083 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code083 :
    (directData.holoMaps[83]!.representative,
      directData.holoMaps[83]!.pairNumbers,
      directData.holoMaps[83]!.signs) =
        (3,holoNumbers083,holoSigns083) := by
  exact projection_of_list_query directData.holoMaps 83
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers083,holoSigns083) (by decide +kernel)

theorem holo_representative_code083 : directData.holoMaps[83]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers083 holoSigns083 holo_map_data_code083

theorem holo_numbers_code083 : directData.holoMaps[83]!.pairNumbers = holoNumbers083 :=
  map_numbers_of_tuple _ 3 holoNumbers083 holoSigns083 holo_map_data_code083

theorem holo_signs_code083 : directData.holoMaps[83]!.signs = holoSigns083 :=
  map_signs_of_tuple _ 3 holoNumbers083 holoSigns083 holo_map_data_code083

theorem holo_dimension_code083 :
    ((holoCoordinates directData).gram 83).dimension = 9 :=
  holo_dimension_of_queries directData 83 3 9
    holo_representative_code083 holo_gram_dimension003

theorem holo_shape_code083 :
    directData.holoMaps[83]!.representative < 5 ∧
      directData.holoMaps[83]!.signs.size = directData.holoMaps[83]!.pairNumbers.size ∧
      directData.holoMaps[83]!.pairNumbers.size =
        ((holoCoordinates directData).gram 83).dimension := by
  apply holo_shape_of_queries directData 83 3 9
    holo_representative_code083 (by decide)
  · rw [holo_signs_code083]
    decide
  · rw [holo_numbers_code083]
    decide
  · exact holo_gram_dimension003

def mixedNumbers083 : Array Nat := #[858, 1125, 1521, 1458, 1392, 1999, 2467, 3171, 3567, 3504, 3438, 3630, 3721, 3781, 2945, 3011, 4265, 4331]
def mixedSigns083 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code083 :
    (directData.mixedMaps[83]!.representative,
      directData.mixedMaps[83]!.pairNumbers,
      directData.mixedMaps[83]!.signs) =
        (3,mixedNumbers083,mixedSigns083) := by
  exact projection_of_list_query directData.mixedMaps 83
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers083,mixedSigns083) (by decide +kernel)

theorem mixed_representative_code083 : directData.mixedMaps[83]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers083 mixedSigns083 mixed_map_data_code083

theorem mixed_numbers_code083 : directData.mixedMaps[83]!.pairNumbers = mixedNumbers083 :=
  map_numbers_of_tuple _ 3 mixedNumbers083 mixedSigns083 mixed_map_data_code083

theorem mixed_signs_code083 : directData.mixedMaps[83]!.signs = mixedSigns083 :=
  map_signs_of_tuple _ 3 mixedNumbers083 mixedSigns083 mixed_map_data_code083

theorem mixed_dimension_code083 :
    ((mixedCoordinates directData).gram 83).dimension = 18 :=
  mixed_dimension_of_queries directData 83 3 18
    mixed_representative_code083 mixed_gram_dimension003

theorem mixed_shape_code083 :
    directData.mixedMaps[83]!.representative < 5 ∧
      directData.mixedMaps[83]!.signs.size = directData.mixedMaps[83]!.pairNumbers.size ∧
      directData.mixedMaps[83]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 83).dimension := by
  apply mixed_shape_of_queries directData 83 3 18
    mixed_representative_code083 (by decide)
  · rw [mixed_signs_code083]
    decide
  · rw [mixed_numbers_code083]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers084 : Array Nat := #[62, 557, 616, 674, 731, 1240, 1535, 1781, 321, 787, 1958, 1828, 1986, 1939]
def holoSigns084 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code084 :
    (directData.holoMaps[84]!.representative,
      directData.holoMaps[84]!.pairNumbers,
      directData.holoMaps[84]!.signs) =
        (2,holoNumbers084,holoSigns084) := by
  exact projection_of_list_query directData.holoMaps 84
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers084,holoSigns084) (by decide +kernel)

theorem holo_representative_code084 : directData.holoMaps[84]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers084 holoSigns084 holo_map_data_code084

theorem holo_numbers_code084 : directData.holoMaps[84]!.pairNumbers = holoNumbers084 :=
  map_numbers_of_tuple _ 2 holoNumbers084 holoSigns084 holo_map_data_code084

theorem holo_signs_code084 : directData.holoMaps[84]!.signs = holoSigns084 :=
  map_signs_of_tuple _ 2 holoNumbers084 holoSigns084 holo_map_data_code084

theorem holo_dimension_code084 :
    ((holoCoordinates directData).gram 84).dimension = 14 :=
  holo_dimension_of_queries directData 84 2 14
    holo_representative_code084 holo_gram_dimension002

theorem holo_shape_code084 :
    directData.holoMaps[84]!.representative < 5 ∧
      directData.holoMaps[84]!.signs.size = directData.holoMaps[84]!.pairNumbers.size ∧
      directData.holoMaps[84]!.pairNumbers.size =
        ((holoCoordinates directData).gram 84).dimension := by
  apply holo_shape_of_queries directData 84 2 14
    holo_representative_code084 (by decide)
  · rw [holo_signs_code084]
    decide
  · rw [holo_numbers_code084]
    decide
  · exact holo_gram_dimension002

def mixedNumbers084 : Array Nat := #[62, 593, 661, 729, 797, 1471, 1941, 2411, 331, 865, 3827, 3895, 3963, 4031, 4309, 4383, 4457, 4154, 4099, 4225, 3191, 3521, 3460, 3592, 2531, 2861, 2800, 2932]
def mixedSigns084 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code084 :
    (directData.mixedMaps[84]!.representative,
      directData.mixedMaps[84]!.pairNumbers,
      directData.mixedMaps[84]!.signs) =
        (2,mixedNumbers084,mixedSigns084) := by
  exact projection_of_list_query directData.mixedMaps 84
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers084,mixedSigns084) (by decide +kernel)

theorem mixed_representative_code084 : directData.mixedMaps[84]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers084 mixedSigns084 mixed_map_data_code084

theorem mixed_numbers_code084 : directData.mixedMaps[84]!.pairNumbers = mixedNumbers084 :=
  map_numbers_of_tuple _ 2 mixedNumbers084 mixedSigns084 mixed_map_data_code084

theorem mixed_signs_code084 : directData.mixedMaps[84]!.signs = mixedSigns084 :=
  map_signs_of_tuple _ 2 mixedNumbers084 mixedSigns084 mixed_map_data_code084

theorem mixed_dimension_code084 :
    ((mixedCoordinates directData).gram 84).dimension = 28 :=
  mixed_dimension_of_queries directData 84 2 28
    mixed_representative_code084 mixed_gram_dimension002

theorem mixed_shape_code084 :
    directData.mixedMaps[84]!.representative < 5 ∧
      directData.mixedMaps[84]!.signs.size = directData.mixedMaps[84]!.pairNumbers.size ∧
      directData.mixedMaps[84]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 84).dimension := by
  apply mixed_shape_of_queries directData 84 2 28
    mixed_representative_code084 (by decide)
  · rw [mixed_signs_code084]
    decide
  · rw [mixed_numbers_code084]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers085 : Array Nat := #[52, 547, 606, 664, 721, 1230, 1525, 1771, 311, 777, 1838, 1968, 1949, 1996]
def holoSigns085 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code085 :
    (directData.holoMaps[85]!.representative,
      directData.holoMaps[85]!.pairNumbers,
      directData.holoMaps[85]!.signs) =
        (2,holoNumbers085,holoSigns085) := by
  exact projection_of_list_query directData.holoMaps 85
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers085,holoSigns085) (by decide +kernel)

theorem holo_representative_code085 : directData.holoMaps[85]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers085 holoSigns085 holo_map_data_code085

theorem holo_numbers_code085 : directData.holoMaps[85]!.pairNumbers = holoNumbers085 :=
  map_numbers_of_tuple _ 2 holoNumbers085 holoSigns085 holo_map_data_code085

theorem holo_signs_code085 : directData.holoMaps[85]!.signs = holoSigns085 :=
  map_signs_of_tuple _ 2 holoNumbers085 holoSigns085 holo_map_data_code085

theorem holo_dimension_code085 :
    ((holoCoordinates directData).gram 85).dimension = 14 :=
  holo_dimension_of_queries directData 85 2 14
    holo_representative_code085 holo_gram_dimension002

theorem holo_shape_code085 :
    directData.holoMaps[85]!.representative < 5 ∧
      directData.holoMaps[85]!.signs.size = directData.holoMaps[85]!.pairNumbers.size ∧
      directData.holoMaps[85]!.pairNumbers.size =
        ((holoCoordinates directData).gram 85).dimension := by
  apply holo_shape_of_queries directData 85 2 14
    holo_representative_code085 (by decide)
  · rw [holo_signs_code085]
    decide
  · rw [holo_numbers_code085]
    decide
  · exact holo_gram_dimension002

def mixedNumbers085 : Array Nat := #[52, 583, 651, 719, 787, 1461, 1931, 2401, 321, 855, 3157, 3225, 3293, 3361, 3639, 3713, 3787, 3484, 3429, 3555, 2541, 2871, 2810, 2942, 3861, 4191, 4130, 4262]
def mixedSigns085 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code085 :
    (directData.mixedMaps[85]!.representative,
      directData.mixedMaps[85]!.pairNumbers,
      directData.mixedMaps[85]!.signs) =
        (2,mixedNumbers085,mixedSigns085) := by
  exact projection_of_list_query directData.mixedMaps 85
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers085,mixedSigns085) (by decide +kernel)

theorem mixed_representative_code085 : directData.mixedMaps[85]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers085 mixedSigns085 mixed_map_data_code085

theorem mixed_numbers_code085 : directData.mixedMaps[85]!.pairNumbers = mixedNumbers085 :=
  map_numbers_of_tuple _ 2 mixedNumbers085 mixedSigns085 mixed_map_data_code085

theorem mixed_signs_code085 : directData.mixedMaps[85]!.signs = mixedSigns085 :=
  map_signs_of_tuple _ 2 mixedNumbers085 mixedSigns085 mixed_map_data_code085

theorem mixed_dimension_code085 :
    ((mixedCoordinates directData).gram 85).dimension = 28 :=
  mixed_dimension_of_queries directData 85 2 28
    mixed_representative_code085 mixed_gram_dimension002

theorem mixed_shape_code085 :
    directData.mixedMaps[85]!.representative < 5 ∧
      directData.mixedMaps[85]!.signs.size = directData.mixedMaps[85]!.pairNumbers.size ∧
      directData.mixedMaps[85]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 85).dimension := by
  apply mixed_shape_of_queries directData 85 2 28
    mixed_representative_code085 (by decide)
  · rw [mixed_signs_code085]
    decide
  · rw [mixed_numbers_code085]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers086 : Array Nat := #[564, 998, 1233, 1193, 1282, 1536, 1780, 2010, 1965]
def holoSigns086 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code086 :
    (directData.holoMaps[86]!.representative,
      directData.holoMaps[86]!.pairNumbers,
      directData.holoMaps[86]!.signs) =
        (3,holoNumbers086,holoSigns086) := by
  exact projection_of_list_query directData.holoMaps 86
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers086,holoSigns086) (by decide +kernel)

theorem holo_representative_code086 : directData.holoMaps[86]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers086 holoSigns086 holo_map_data_code086

theorem holo_numbers_code086 : directData.holoMaps[86]!.pairNumbers = holoNumbers086 :=
  map_numbers_of_tuple _ 3 holoNumbers086 holoSigns086 holo_map_data_code086

theorem holo_signs_code086 : directData.holoMaps[86]!.signs = holoSigns086 :=
  map_signs_of_tuple _ 3 holoNumbers086 holoSigns086 holo_map_data_code086

theorem holo_dimension_code086 :
    ((holoCoordinates directData).gram 86).dimension = 9 :=
  holo_dimension_of_queries directData 86 3 9
    holo_representative_code086 holo_gram_dimension003

theorem holo_shape_code086 :
    directData.holoMaps[86]!.representative < 5 ∧
      directData.holoMaps[86]!.signs.size = directData.holoMaps[86]!.pairNumbers.size ∧
      directData.holoMaps[86]!.pairNumbers.size =
        ((holoCoordinates directData).gram 86).dimension := by
  apply holo_shape_of_queries directData 86 3 9
    holo_representative_code086 (by decide)
  · rw [holo_signs_code086]
    decide
  · rw [holo_numbers_code086]
    decide
  · exact holo_gram_dimension003

def mixedNumbers086 : Array Nat := #[600, 1134, 1464, 1403, 1535, 1942, 2410, 3840, 4170, 4109, 4241, 4296, 4390, 4450, 3528, 3660, 2868, 3000]
def mixedSigns086 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code086 :
    (directData.mixedMaps[86]!.representative,
      directData.mixedMaps[86]!.pairNumbers,
      directData.mixedMaps[86]!.signs) =
        (3,mixedNumbers086,mixedSigns086) := by
  exact projection_of_list_query directData.mixedMaps 86
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers086,mixedSigns086) (by decide +kernel)

theorem mixed_representative_code086 : directData.mixedMaps[86]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers086 mixedSigns086 mixed_map_data_code086

theorem mixed_numbers_code086 : directData.mixedMaps[86]!.pairNumbers = mixedNumbers086 :=
  map_numbers_of_tuple _ 3 mixedNumbers086 mixedSigns086 mixed_map_data_code086

theorem mixed_signs_code086 : directData.mixedMaps[86]!.signs = mixedSigns086 :=
  map_signs_of_tuple _ 3 mixedNumbers086 mixedSigns086 mixed_map_data_code086

theorem mixed_dimension_code086 :
    ((mixedCoordinates directData).gram 86).dimension = 18 :=
  mixed_dimension_of_queries directData 86 3 18
    mixed_representative_code086 mixed_gram_dimension003

theorem mixed_shape_code086 :
    directData.mixedMaps[86]!.representative < 5 ∧
      directData.mixedMaps[86]!.signs.size = directData.mixedMaps[86]!.pairNumbers.size ∧
      directData.mixedMaps[86]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 86).dimension := by
  apply mixed_shape_of_queries directData 86 3 18
    mixed_representative_code086 (by decide)
  · rw [mixed_signs_code086]
    decide
  · rw [mixed_numbers_code086]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers087 : Array Nat := #[554, 988, 1223, 1183, 1272, 1526, 1770, 1975, 2020]
def holoSigns087 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code087 :
    (directData.holoMaps[87]!.representative,
      directData.holoMaps[87]!.pairNumbers,
      directData.holoMaps[87]!.signs) =
        (3,holoNumbers087,holoSigns087) := by
  exact projection_of_list_query directData.holoMaps 87
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers087,holoSigns087) (by decide +kernel)

theorem holo_representative_code087 : directData.holoMaps[87]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers087 holoSigns087 holo_map_data_code087

theorem holo_numbers_code087 : directData.holoMaps[87]!.pairNumbers = holoNumbers087 :=
  map_numbers_of_tuple _ 3 holoNumbers087 holoSigns087 holo_map_data_code087

theorem holo_signs_code087 : directData.holoMaps[87]!.signs = holoSigns087 :=
  map_signs_of_tuple _ 3 holoNumbers087 holoSigns087 holo_map_data_code087

theorem holo_dimension_code087 :
    ((holoCoordinates directData).gram 87).dimension = 9 :=
  holo_dimension_of_queries directData 87 3 9
    holo_representative_code087 holo_gram_dimension003

theorem holo_shape_code087 :
    directData.holoMaps[87]!.representative < 5 ∧
      directData.holoMaps[87]!.signs.size = directData.holoMaps[87]!.pairNumbers.size ∧
      directData.holoMaps[87]!.pairNumbers.size =
        ((holoCoordinates directData).gram 87).dimension := by
  apply holo_shape_of_queries directData 87 3 9
    holo_representative_code087 (by decide)
  · rw [holo_signs_code087]
    decide
  · rw [holo_numbers_code087]
    decide
  · exact holo_gram_dimension003

def mixedNumbers087 : Array Nat := #[590, 1124, 1454, 1393, 1525, 1932, 2400, 3170, 3500, 3439, 3571, 3626, 3720, 3780, 2878, 3010, 4198, 4330]
def mixedSigns087 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code087 :
    (directData.mixedMaps[87]!.representative,
      directData.mixedMaps[87]!.pairNumbers,
      directData.mixedMaps[87]!.signs) =
        (3,mixedNumbers087,mixedSigns087) := by
  exact projection_of_list_query directData.mixedMaps 87
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers087,mixedSigns087) (by decide +kernel)

theorem mixed_representative_code087 : directData.mixedMaps[87]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers087 mixedSigns087 mixed_map_data_code087

theorem mixed_numbers_code087 : directData.mixedMaps[87]!.pairNumbers = mixedNumbers087 :=
  map_numbers_of_tuple _ 3 mixedNumbers087 mixedSigns087 mixed_map_data_code087

theorem mixed_signs_code087 : directData.mixedMaps[87]!.signs = mixedSigns087 :=
  map_signs_of_tuple _ 3 mixedNumbers087 mixedSigns087 mixed_map_data_code087

theorem mixed_dimension_code087 :
    ((mixedCoordinates directData).gram 87).dimension = 18 :=
  mixed_dimension_of_queries directData 87 3 18
    mixed_representative_code087 mixed_gram_dimension003

theorem mixed_shape_code087 :
    directData.mixedMaps[87]!.representative < 5 ∧
      directData.mixedMaps[87]!.signs.size = directData.mixedMaps[87]!.pairNumbers.size ∧
      directData.mixedMaps[87]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 87).dimension := by
  apply mixed_shape_of_queries directData 87 3 18
    mixed_representative_code087 (by decide)
  · rw [mixed_signs_code087]
    decide
  · rw [mixed_numbers_code087]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers088 : Array Nat := #[129, 784, 837, 893, 944, 619, 382, 1983, 1858]
def holoSigns088 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code088 :
    (directData.holoMaps[88]!.representative,
      directData.holoMaps[88]!.pairNumbers,
      directData.holoMaps[88]!.signs) =
        (3,holoNumbers088,holoSigns088) := by
  exact projection_of_list_query directData.holoMaps 88
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers088,holoSigns088) (by decide +kernel)

theorem holo_representative_code088 : directData.holoMaps[88]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers088 holoSigns088 holo_map_data_code088

theorem holo_numbers_code088 : directData.holoMaps[88]!.pairNumbers = holoNumbers088 :=
  map_numbers_of_tuple _ 3 holoNumbers088 holoSigns088 holo_map_data_code088

theorem holo_signs_code088 : directData.holoMaps[88]!.signs = holoSigns088 :=
  map_signs_of_tuple _ 3 holoNumbers088 holoSigns088 holo_map_data_code088

theorem holo_dimension_code088 :
    ((holoCoordinates directData).gram 88).dimension = 9 :=
  holo_dimension_of_queries directData 88 3 9
    holo_representative_code088 holo_gram_dimension003

theorem holo_shape_code088 :
    directData.holoMaps[88]!.representative < 5 ∧
      directData.holoMaps[88]!.signs.size = directData.holoMaps[88]!.pairNumbers.size ∧
      directData.holoMaps[88]!.pairNumbers.size =
        ((holoCoordinates directData).gram 88).dimension := by
  apply holo_shape_of_queries directData 88 3 9
    holo_representative_code088 (by decide)
  · rw [holo_signs_code088]
    decide
  · rw [holo_numbers_code088]
    decide
  · exact holo_gram_dimension003

def mixedNumbers088 : Array Nat := #[130, 862, 928, 998, 1064, 664, 397, 3832, 3898, 3968, 4034, 4222, 4159, 4096, 3259, 3589, 2599, 2929]
def mixedSigns088 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code088 :
    (directData.mixedMaps[88]!.representative,
      directData.mixedMaps[88]!.pairNumbers,
      directData.mixedMaps[88]!.signs) =
        (3,mixedNumbers088,mixedSigns088) := by
  exact projection_of_list_query directData.mixedMaps 88
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers088,mixedSigns088) (by decide +kernel)

theorem mixed_representative_code088 : directData.mixedMaps[88]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers088 mixedSigns088 mixed_map_data_code088

theorem mixed_numbers_code088 : directData.mixedMaps[88]!.pairNumbers = mixedNumbers088 :=
  map_numbers_of_tuple _ 3 mixedNumbers088 mixedSigns088 mixed_map_data_code088

theorem mixed_signs_code088 : directData.mixedMaps[88]!.signs = mixedSigns088 :=
  map_signs_of_tuple _ 3 mixedNumbers088 mixedSigns088 mixed_map_data_code088

theorem mixed_dimension_code088 :
    ((mixedCoordinates directData).gram 88).dimension = 18 :=
  mixed_dimension_of_queries directData 88 3 18
    mixed_representative_code088 mixed_gram_dimension003

theorem mixed_shape_code088 :
    directData.mixedMaps[88]!.representative < 5 ∧
      directData.mixedMaps[88]!.signs.size = directData.mixedMaps[88]!.pairNumbers.size ∧
      directData.mixedMaps[88]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 88).dimension := by
  apply mixed_shape_of_queries directData 88 3 18
    mixed_representative_code088 (by decide)
  · rw [mixed_signs_code088]
    decide
  · rw [mixed_numbers_code088]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers089 : Array Nat := #[119, 774, 827, 883, 934, 609, 372, 1868, 1993]
def holoSigns089 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code089 :
    (directData.holoMaps[89]!.representative,
      directData.holoMaps[89]!.pairNumbers,
      directData.holoMaps[89]!.signs) =
        (3,holoNumbers089,holoSigns089) := by
  exact projection_of_list_query directData.holoMaps 89
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers089,holoSigns089) (by decide +kernel)

theorem holo_representative_code089 : directData.holoMaps[89]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers089 holoSigns089 holo_map_data_code089

theorem holo_numbers_code089 : directData.holoMaps[89]!.pairNumbers = holoNumbers089 :=
  map_numbers_of_tuple _ 3 holoNumbers089 holoSigns089 holo_map_data_code089

theorem holo_signs_code089 : directData.holoMaps[89]!.signs = holoSigns089 :=
  map_signs_of_tuple _ 3 holoNumbers089 holoSigns089 holo_map_data_code089

theorem holo_dimension_code089 :
    ((holoCoordinates directData).gram 89).dimension = 9 :=
  holo_dimension_of_queries directData 89 3 9
    holo_representative_code089 holo_gram_dimension003

theorem holo_shape_code089 :
    directData.holoMaps[89]!.representative < 5 ∧
      directData.holoMaps[89]!.signs.size = directData.holoMaps[89]!.pairNumbers.size ∧
      directData.holoMaps[89]!.pairNumbers.size =
        ((holoCoordinates directData).gram 89).dimension := by
  apply holo_shape_of_queries directData 89 3 9
    holo_representative_code089 (by decide)
  · rw [holo_signs_code089]
    decide
  · rw [holo_numbers_code089]
    decide
  · exact holo_gram_dimension003

def mixedNumbers089 : Array Nat := #[120, 852, 918, 988, 1054, 654, 387, 3162, 3228, 3298, 3364, 3552, 3489, 3426, 2609, 2939, 3929, 4259]
def mixedSigns089 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code089 :
    (directData.mixedMaps[89]!.representative,
      directData.mixedMaps[89]!.pairNumbers,
      directData.mixedMaps[89]!.signs) =
        (3,mixedNumbers089,mixedSigns089) := by
  exact projection_of_list_query directData.mixedMaps 89
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers089,mixedSigns089) (by decide +kernel)

theorem mixed_representative_code089 : directData.mixedMaps[89]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers089 mixedSigns089 mixed_map_data_code089

theorem mixed_numbers_code089 : directData.mixedMaps[89]!.pairNumbers = mixedNumbers089 :=
  map_numbers_of_tuple _ 3 mixedNumbers089 mixedSigns089 mixed_map_data_code089

theorem mixed_signs_code089 : directData.mixedMaps[89]!.signs = mixedSigns089 :=
  map_signs_of_tuple _ 3 mixedNumbers089 mixedSigns089 mixed_map_data_code089

theorem mixed_dimension_code089 :
    ((mixedCoordinates directData).gram 89).dimension = 18 :=
  mixed_dimension_of_queries directData 89 3 18
    mixed_representative_code089 mixed_gram_dimension003

theorem mixed_shape_code089 :
    directData.mixedMaps[89]!.representative < 5 ∧
      directData.mixedMaps[89]!.signs.size = directData.mixedMaps[89]!.pairNumbers.size ∧
      directData.mixedMaps[89]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 89).dimension := by
  apply mixed_shape_of_queries directData 89 3 18
    mixed_representative_code089 (by decide)
  · rw [mixed_signs_code089]
    decide
  · rw [mixed_numbers_code089]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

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
