/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/FactsPart00.holo_map_data_code144
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers144 : Array Nat := #[60, 252, 502, 733, 948, 1147, 1456, 1716, 189, 125, 1907, 1826, 1854, 1881]
def holoSigns144 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code144 :
    (directData.holoMaps[144]!.representative,
      directData.holoMaps[144]!.pairNumbers,
      directData.holoMaps[144]!.signs) =
        (2,holoNumbers144,holoSigns144) := by
  exact projection_of_list_query directData.holoMaps 144
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers144,holoSigns144) (by decide +kernel)

theorem holo_representative_code144 : directData.holoMaps[144]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers144 holoSigns144 holo_map_data_code144

theorem holo_numbers_code144 : directData.holoMaps[144]!.pairNumbers = holoNumbers144 :=
  map_numbers_of_tuple _ 2 holoNumbers144 holoSigns144 holo_map_data_code144

theorem holo_signs_code144 : directData.holoMaps[144]!.signs = holoSigns144 :=
  map_signs_of_tuple _ 2 holoNumbers144 holoSigns144 holo_map_data_code144

theorem holo_dimension_code144 :
    ((holoCoordinates directData).gram 144).dimension = 14 :=
  holo_dimension_of_queries directData 144 2 14
    holo_representative_code144 holo_gram_dimension002

theorem holo_shape_code144 :
    directData.holoMaps[144]!.representative < 5 ∧
      directData.holoMaps[144]!.signs.size = directData.holoMaps[144]!.pairNumbers.size ∧
      directData.holoMaps[144]!.pairNumbers.size =
        ((holoCoordinates directData).gram 144).dimension := by
  apply holo_shape_of_queries directData 144 2 14
    holo_representative_code144 (by decide)
  · rw [holo_signs_code144]
    decide
  · rw [holo_numbers_code144]
    decide
  · exact holo_gram_dimension002

def mixedNumbers144 : Array Nat := #[60, 258, 530, 799, 1068, 1337, 1807, 2277, 192, 126, 3822, 4094, 4165, 4236, 4307, 4381, 4455, 4020, 3954, 3888, 3189, 3387, 3321, 3255, 2529, 2727, 2661, 2595]
def mixedSigns144 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code144 :
    (directData.mixedMaps[144]!.representative,
      directData.mixedMaps[144]!.pairNumbers,
      directData.mixedMaps[144]!.signs) =
        (2,mixedNumbers144,mixedSigns144) := by
  exact projection_of_list_query directData.mixedMaps 144
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers144,mixedSigns144) (by decide +kernel)

theorem mixed_representative_code144 : directData.mixedMaps[144]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers144 mixedSigns144 mixed_map_data_code144

theorem mixed_numbers_code144 : directData.mixedMaps[144]!.pairNumbers = mixedNumbers144 :=
  map_numbers_of_tuple _ 2 mixedNumbers144 mixedSigns144 mixed_map_data_code144

theorem mixed_signs_code144 : directData.mixedMaps[144]!.signs = mixedSigns144 :=
  map_signs_of_tuple _ 2 mixedNumbers144 mixedSigns144 mixed_map_data_code144

theorem mixed_dimension_code144 :
    ((mixedCoordinates directData).gram 144).dimension = 28 :=
  mixed_dimension_of_queries directData 144 2 28
    mixed_representative_code144 mixed_gram_dimension002

theorem mixed_shape_code144 :
    directData.mixedMaps[144]!.representative < 5 ∧
      directData.mixedMaps[144]!.signs.size = directData.mixedMaps[144]!.pairNumbers.size ∧
      directData.mixedMaps[144]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 144).dimension := by
  apply mixed_shape_of_queries directData 144 2 28
    mixed_representative_code144 (by decide)
  · rw [mixed_signs_code144]
    decide
  · rw [mixed_numbers_code144]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers145 : Array Nat := #[50, 242, 492, 723, 938, 1137, 1446, 1706, 179, 115, 1836, 1917, 1891, 1864]
def holoSigns145 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code145 :
    (directData.holoMaps[145]!.representative,
      directData.holoMaps[145]!.pairNumbers,
      directData.holoMaps[145]!.signs) =
        (2,holoNumbers145,holoSigns145) := by
  exact projection_of_list_query directData.holoMaps 145
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers145,holoSigns145) (by decide +kernel)

theorem holo_representative_code145 : directData.holoMaps[145]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers145 holoSigns145 holo_map_data_code145

theorem holo_numbers_code145 : directData.holoMaps[145]!.pairNumbers = holoNumbers145 :=
  map_numbers_of_tuple _ 2 holoNumbers145 holoSigns145 holo_map_data_code145

theorem holo_signs_code145 : directData.holoMaps[145]!.signs = holoSigns145 :=
  map_signs_of_tuple _ 2 holoNumbers145 holoSigns145 holo_map_data_code145

theorem holo_dimension_code145 :
    ((holoCoordinates directData).gram 145).dimension = 14 :=
  holo_dimension_of_queries directData 145 2 14
    holo_representative_code145 holo_gram_dimension002

theorem holo_shape_code145 :
    directData.holoMaps[145]!.representative < 5 ∧
      directData.holoMaps[145]!.signs.size = directData.holoMaps[145]!.pairNumbers.size ∧
      directData.holoMaps[145]!.pairNumbers.size =
        ((holoCoordinates directData).gram 145).dimension := by
  apply holo_shape_of_queries directData 145 2 14
    holo_representative_code145 (by decide)
  · rw [holo_signs_code145]
    decide
  · rw [holo_numbers_code145]
    decide
  · exact holo_gram_dimension002

def mixedNumbers145 : Array Nat := #[50, 248, 520, 789, 1058, 1327, 1797, 2267, 182, 116, 3152, 3424, 3495, 3566, 3637, 3711, 3785, 3350, 3284, 3218, 2539, 2737, 2671, 2605, 3859, 4057, 3991, 3925]
def mixedSigns145 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code145 :
    (directData.mixedMaps[145]!.representative,
      directData.mixedMaps[145]!.pairNumbers,
      directData.mixedMaps[145]!.signs) =
        (2,mixedNumbers145,mixedSigns145) := by
  exact projection_of_list_query directData.mixedMaps 145
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers145,mixedSigns145) (by decide +kernel)

theorem mixed_representative_code145 : directData.mixedMaps[145]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers145 mixedSigns145 mixed_map_data_code145

theorem mixed_numbers_code145 : directData.mixedMaps[145]!.pairNumbers = mixedNumbers145 :=
  map_numbers_of_tuple _ 2 mixedNumbers145 mixedSigns145 mixed_map_data_code145

theorem mixed_signs_code145 : directData.mixedMaps[145]!.signs = mixedSigns145 :=
  map_signs_of_tuple _ 2 mixedNumbers145 mixedSigns145 mixed_map_data_code145

theorem mixed_dimension_code145 :
    ((mixedCoordinates directData).gram 145).dimension = 28 :=
  mixed_dimension_of_queries directData 145 2 28
    mixed_representative_code145 mixed_gram_dimension002

theorem mixed_shape_code145 :
    directData.mixedMaps[145]!.representative < 5 ∧
      directData.mixedMaps[145]!.signs.size = directData.mixedMaps[145]!.pairNumbers.size ∧
      directData.mixedMaps[145]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 145).dimension := by
  apply mixed_shape_of_queries directData 145 2 28
    mixed_representative_code145 (by decide)
  · rw [mixed_signs_code145]
    decide
  · rw [mixed_numbers_code145]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers146 : Array Nat := #[259, 996, 1140, 1093, 1045, 1457, 1715, 2008, 1914]
def holoSigns146 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code146 :
    (directData.holoMaps[146]!.representative,
      directData.holoMaps[146]!.pairNumbers,
      directData.holoMaps[146]!.signs) =
        (3,holoNumbers146,holoSigns146) := by
  exact projection_of_list_query directData.holoMaps 146
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers146,holoSigns146) (by decide +kernel)

theorem holo_representative_code146 : directData.holoMaps[146]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers146 holoSigns146 holo_map_data_code146

theorem holo_numbers_code146 : directData.holoMaps[146]!.pairNumbers = holoNumbers146 :=
  map_numbers_of_tuple _ 3 holoNumbers146 holoSigns146 holo_map_data_code146

theorem holo_signs_code146 : directData.holoMaps[146]!.signs = holoSigns146 :=
  map_signs_of_tuple _ 3 holoNumbers146 holoSigns146 holo_map_data_code146

theorem holo_dimension_code146 :
    ((holoCoordinates directData).gram 146).dimension = 9 :=
  holo_dimension_of_queries directData 146 3 9
    holo_representative_code146 holo_gram_dimension003

theorem holo_shape_code146 :
    directData.holoMaps[146]!.representative < 5 ∧
      directData.holoMaps[146]!.signs.size = directData.holoMaps[146]!.pairNumbers.size ∧
      directData.holoMaps[146]!.pairNumbers.size =
        ((holoCoordinates directData).gram 146).dimension := by
  apply holo_shape_of_queries directData 146 3 9
    holo_representative_code146 (by decide)
  · rw [holo_signs_code146]
    decide
  · rw [holo_numbers_code146]
    decide
  · exact holo_gram_dimension003

def mixedNumbers146 : Array Nat := #[265, 1132, 1330, 1264, 1198, 1808, 2276, 3838, 4036, 3970, 3904, 4291, 4388, 4448, 3394, 3658, 2734, 2998]
def mixedSigns146 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code146 :
    (directData.mixedMaps[146]!.representative,
      directData.mixedMaps[146]!.pairNumbers,
      directData.mixedMaps[146]!.signs) =
        (3,mixedNumbers146,mixedSigns146) := by
  exact projection_of_list_query directData.mixedMaps 146
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers146,mixedSigns146) (by decide +kernel)

theorem mixed_representative_code146 : directData.mixedMaps[146]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers146 mixedSigns146 mixed_map_data_code146

theorem mixed_numbers_code146 : directData.mixedMaps[146]!.pairNumbers = mixedNumbers146 :=
  map_numbers_of_tuple _ 3 mixedNumbers146 mixedSigns146 mixed_map_data_code146

theorem mixed_signs_code146 : directData.mixedMaps[146]!.signs = mixedSigns146 :=
  map_signs_of_tuple _ 3 mixedNumbers146 mixedSigns146 mixed_map_data_code146

theorem mixed_dimension_code146 :
    ((mixedCoordinates directData).gram 146).dimension = 18 :=
  mixed_dimension_of_queries directData 146 3 18
    mixed_representative_code146 mixed_gram_dimension003

theorem mixed_shape_code146 :
    directData.mixedMaps[146]!.representative < 5 ∧
      directData.mixedMaps[146]!.signs.size = directData.mixedMaps[146]!.pairNumbers.size ∧
      directData.mixedMaps[146]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 146).dimension := by
  apply mixed_shape_of_queries directData 146 3 18
    mixed_representative_code146 (by decide)
  · rw [mixed_signs_code146]
    decide
  · rw [mixed_numbers_code146]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers147 : Array Nat := #[249, 986, 1130, 1083, 1035, 1447, 1705, 1924, 2018]
def holoSigns147 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code147 :
    (directData.holoMaps[147]!.representative,
      directData.holoMaps[147]!.pairNumbers,
      directData.holoMaps[147]!.signs) =
        (3,holoNumbers147,holoSigns147) := by
  exact projection_of_list_query directData.holoMaps 147
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers147,holoSigns147) (by decide +kernel)

theorem holo_representative_code147 : directData.holoMaps[147]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers147 holoSigns147 holo_map_data_code147

theorem holo_numbers_code147 : directData.holoMaps[147]!.pairNumbers = holoNumbers147 :=
  map_numbers_of_tuple _ 3 holoNumbers147 holoSigns147 holo_map_data_code147

theorem holo_signs_code147 : directData.holoMaps[147]!.signs = holoSigns147 :=
  map_signs_of_tuple _ 3 holoNumbers147 holoSigns147 holo_map_data_code147

theorem holo_dimension_code147 :
    ((holoCoordinates directData).gram 147).dimension = 9 :=
  holo_dimension_of_queries directData 147 3 9
    holo_representative_code147 holo_gram_dimension003

theorem holo_shape_code147 :
    directData.holoMaps[147]!.representative < 5 ∧
      directData.holoMaps[147]!.signs.size = directData.holoMaps[147]!.pairNumbers.size ∧
      directData.holoMaps[147]!.pairNumbers.size =
        ((holoCoordinates directData).gram 147).dimension := by
  apply holo_shape_of_queries directData 147 3 9
    holo_representative_code147 (by decide)
  · rw [holo_signs_code147]
    decide
  · rw [holo_numbers_code147]
    decide
  · exact holo_gram_dimension003

def mixedNumbers147 : Array Nat := #[255, 1122, 1320, 1254, 1188, 1798, 2266, 3168, 3366, 3300, 3234, 3621, 3718, 3778, 2744, 3008, 4064, 4328]
def mixedSigns147 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code147 :
    (directData.mixedMaps[147]!.representative,
      directData.mixedMaps[147]!.pairNumbers,
      directData.mixedMaps[147]!.signs) =
        (3,mixedNumbers147,mixedSigns147) := by
  exact projection_of_list_query directData.mixedMaps 147
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers147,mixedSigns147) (by decide +kernel)

theorem mixed_representative_code147 : directData.mixedMaps[147]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers147 mixedSigns147 mixed_map_data_code147

theorem mixed_numbers_code147 : directData.mixedMaps[147]!.pairNumbers = mixedNumbers147 :=
  map_numbers_of_tuple _ 3 mixedNumbers147 mixedSigns147 mixed_map_data_code147

theorem mixed_signs_code147 : directData.mixedMaps[147]!.signs = mixedSigns147 :=
  map_signs_of_tuple _ 3 mixedNumbers147 mixedSigns147 mixed_map_data_code147

theorem mixed_dimension_code147 :
    ((mixedCoordinates directData).gram 147).dimension = 18 :=
  mixed_dimension_of_queries directData 147 3 18
    mixed_representative_code147 mixed_gram_dimension003

theorem mixed_shape_code147 :
    directData.mixedMaps[147]!.representative < 5 ∧
      directData.mixedMaps[147]!.signs.size = directData.mixedMaps[147]!.pairNumbers.size ∧
      directData.mixedMaps[147]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 147).dimension := by
  apply mixed_shape_of_queries directData 147 3 18
    mixed_representative_code147 (by decide)
  · rw [mixed_signs_code147]
    decide
  · rw [mixed_numbers_code147]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers148 : Array Nat := #[256, 318, 498, 439, 379, 734, 947, 1936, 1911]
def holoSigns148 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code148 :
    (directData.holoMaps[148]!.representative,
      directData.holoMaps[148]!.pairNumbers,
      directData.holoMaps[148]!.signs) =
        (3,holoNumbers148,holoSigns148) := by
  exact projection_of_list_query directData.holoMaps 148
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers148,holoSigns148) (by decide +kernel)

theorem holo_representative_code148 : directData.holoMaps[148]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers148 holoSigns148 holo_map_data_code148

theorem holo_numbers_code148 : directData.holoMaps[148]!.pairNumbers = holoNumbers148 :=
  map_numbers_of_tuple _ 3 holoNumbers148 holoSigns148 holo_map_data_code148

theorem holo_signs_code148 : directData.holoMaps[148]!.signs = holoSigns148 :=
  map_signs_of_tuple _ 3 holoNumbers148 holoSigns148 holo_map_data_code148

theorem holo_dimension_code148 :
    ((holoCoordinates directData).gram 148).dimension = 9 :=
  holo_dimension_of_queries directData 148 3 9
    holo_representative_code148 holo_gram_dimension003

theorem holo_shape_code148 :
    directData.holoMaps[148]!.representative < 5 ∧
      directData.holoMaps[148]!.signs.size = directData.holoMaps[148]!.pairNumbers.size ∧
      directData.holoMaps[148]!.pairNumbers.size =
        ((holoCoordinates directData).gram 148).dimension := by
  apply holo_shape_of_queries directData 148 3 9
    holo_representative_code148 (by decide)
  · rw [holo_signs_code148]
    decide
  · rw [holo_numbers_code148]
    decide
  · exact holo_gram_dimension003

def mixedNumbers148 : Array Nat := #[262, 328, 526, 460, 394, 800, 1067, 3826, 4024, 3958, 3892, 4090, 4169, 4232, 3391, 3457, 2731, 2797]
def mixedSigns148 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code148 :
    (directData.mixedMaps[148]!.representative,
      directData.mixedMaps[148]!.pairNumbers,
      directData.mixedMaps[148]!.signs) =
        (3,mixedNumbers148,mixedSigns148) := by
  exact projection_of_list_query directData.mixedMaps 148
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers148,mixedSigns148) (by decide +kernel)

theorem mixed_representative_code148 : directData.mixedMaps[148]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers148 mixedSigns148 mixed_map_data_code148

theorem mixed_numbers_code148 : directData.mixedMaps[148]!.pairNumbers = mixedNumbers148 :=
  map_numbers_of_tuple _ 3 mixedNumbers148 mixedSigns148 mixed_map_data_code148

theorem mixed_signs_code148 : directData.mixedMaps[148]!.signs = mixedSigns148 :=
  map_signs_of_tuple _ 3 mixedNumbers148 mixedSigns148 mixed_map_data_code148

theorem mixed_dimension_code148 :
    ((mixedCoordinates directData).gram 148).dimension = 18 :=
  mixed_dimension_of_queries directData 148 3 18
    mixed_representative_code148 mixed_gram_dimension003

theorem mixed_shape_code148 :
    directData.mixedMaps[148]!.representative < 5 ∧
      directData.mixedMaps[148]!.signs.size = directData.mixedMaps[148]!.pairNumbers.size ∧
      directData.mixedMaps[148]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 148).dimension := by
  apply mixed_shape_of_queries directData 148 3 18
    mixed_representative_code148 (by decide)
  · rw [mixed_signs_code148]
    decide
  · rw [mixed_numbers_code148]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers149 : Array Nat := #[246, 308, 488, 429, 369, 724, 937, 1921, 1946]
def holoSigns149 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code149 :
    (directData.holoMaps[149]!.representative,
      directData.holoMaps[149]!.pairNumbers,
      directData.holoMaps[149]!.signs) =
        (3,holoNumbers149,holoSigns149) := by
  exact projection_of_list_query directData.holoMaps 149
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers149,holoSigns149) (by decide +kernel)

theorem holo_representative_code149 : directData.holoMaps[149]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers149 holoSigns149 holo_map_data_code149

theorem holo_numbers_code149 : directData.holoMaps[149]!.pairNumbers = holoNumbers149 :=
  map_numbers_of_tuple _ 3 holoNumbers149 holoSigns149 holo_map_data_code149

theorem holo_signs_code149 : directData.holoMaps[149]!.signs = holoSigns149 :=
  map_signs_of_tuple _ 3 holoNumbers149 holoSigns149 holo_map_data_code149

theorem holo_dimension_code149 :
    ((holoCoordinates directData).gram 149).dimension = 9 :=
  holo_dimension_of_queries directData 149 3 9
    holo_representative_code149 holo_gram_dimension003

theorem holo_shape_code149 :
    directData.holoMaps[149]!.representative < 5 ∧
      directData.holoMaps[149]!.signs.size = directData.holoMaps[149]!.pairNumbers.size ∧
      directData.holoMaps[149]!.pairNumbers.size =
        ((holoCoordinates directData).gram 149).dimension := by
  apply holo_shape_of_queries directData 149 3 9
    holo_representative_code149 (by decide)
  · rw [holo_signs_code149]
    decide
  · rw [holo_numbers_code149]
    decide
  · exact holo_gram_dimension003

def mixedNumbers149 : Array Nat := #[252, 318, 516, 450, 384, 790, 1057, 3156, 3354, 3288, 3222, 3420, 3499, 3562, 2741, 2807, 4061, 4127]
def mixedSigns149 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code149 :
    (directData.mixedMaps[149]!.representative,
      directData.mixedMaps[149]!.pairNumbers,
      directData.mixedMaps[149]!.signs) =
        (3,mixedNumbers149,mixedSigns149) := by
  exact projection_of_list_query directData.mixedMaps 149
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers149,mixedSigns149) (by decide +kernel)

theorem mixed_representative_code149 : directData.mixedMaps[149]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers149 mixedSigns149 mixed_map_data_code149

theorem mixed_numbers_code149 : directData.mixedMaps[149]!.pairNumbers = mixedNumbers149 :=
  map_numbers_of_tuple _ 3 mixedNumbers149 mixedSigns149 mixed_map_data_code149

theorem mixed_signs_code149 : directData.mixedMaps[149]!.signs = mixedSigns149 :=
  map_signs_of_tuple _ 3 mixedNumbers149 mixedSigns149 mixed_map_data_code149

theorem mixed_dimension_code149 :
    ((mixedCoordinates directData).gram 149).dimension = 18 :=
  mixed_dimension_of_queries directData 149 3 18
    mixed_representative_code149 mixed_gram_dimension003

theorem mixed_shape_code149 :
    directData.mixedMaps[149]!.representative < 5 ∧
      directData.mixedMaps[149]!.signs.size = directData.mixedMaps[149]!.pairNumbers.size ∧
      directData.mixedMaps[149]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 149).dimension := by
  apply mixed_shape_of_queries directData 149 3 18
    mixed_representative_code149 (by decide)
  · rw [mixed_signs_code149]
    decide
  · rw [mixed_numbers_code149]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers150 : Array Nat := #[505, 1144, 1190]
def holoSigns150 : Array Int := #[1, 1, 1]

theorem holo_map_data_code150 :
    (directData.holoMaps[150]!.representative,
      directData.holoMaps[150]!.pairNumbers,
      directData.holoMaps[150]!.signs) =
        (4,holoNumbers150,holoSigns150) := by
  exact projection_of_list_query directData.holoMaps 150
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers150,holoSigns150) (by decide +kernel)

theorem holo_representative_code150 : directData.holoMaps[150]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers150 holoSigns150 holo_map_data_code150

theorem holo_numbers_code150 : directData.holoMaps[150]!.pairNumbers = holoNumbers150 :=
  map_numbers_of_tuple _ 4 holoNumbers150 holoSigns150 holo_map_data_code150

theorem holo_signs_code150 : directData.holoMaps[150]!.signs = holoSigns150 :=
  map_signs_of_tuple _ 4 holoNumbers150 holoSigns150 holo_map_data_code150

theorem holo_dimension_code150 :
    ((holoCoordinates directData).gram 150).dimension = 3 :=
  holo_dimension_of_queries directData 150 4 3
    holo_representative_code150 holo_gram_dimension004

theorem holo_shape_code150 :
    directData.holoMaps[150]!.representative < 5 ∧
      directData.holoMaps[150]!.signs.size = directData.holoMaps[150]!.pairNumbers.size ∧
      directData.holoMaps[150]!.pairNumbers.size =
        ((holoCoordinates directData).gram 150).dimension := by
  apply holo_shape_of_queries directData 150 4 3
    holo_representative_code150 (by decide)
  · rw [holo_signs_code150]
    decide
  · rw [holo_numbers_code150]
    decide
  · exact holo_gram_dimension004

def mixedNumbers150 : Array Nat := #[533, 1334, 1400, 4040, 4106, 4295]
def mixedSigns150 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code150 :
    (directData.mixedMaps[150]!.representative,
      directData.mixedMaps[150]!.pairNumbers,
      directData.mixedMaps[150]!.signs) =
        (4,mixedNumbers150,mixedSigns150) := by
  exact projection_of_list_query directData.mixedMaps 150
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers150,mixedSigns150) (by decide +kernel)

theorem mixed_representative_code150 : directData.mixedMaps[150]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers150 mixedSigns150 mixed_map_data_code150

theorem mixed_numbers_code150 : directData.mixedMaps[150]!.pairNumbers = mixedNumbers150 :=
  map_numbers_of_tuple _ 4 mixedNumbers150 mixedSigns150 mixed_map_data_code150

theorem mixed_signs_code150 : directData.mixedMaps[150]!.signs = mixedSigns150 :=
  map_signs_of_tuple _ 4 mixedNumbers150 mixedSigns150 mixed_map_data_code150

theorem mixed_dimension_code150 :
    ((mixedCoordinates directData).gram 150).dimension = 6 :=
  mixed_dimension_of_queries directData 150 4 6
    mixed_representative_code150 mixed_gram_dimension004

theorem mixed_shape_code150 :
    directData.mixedMaps[150]!.representative < 5 ∧
      directData.mixedMaps[150]!.signs.size = directData.mixedMaps[150]!.pairNumbers.size ∧
      directData.mixedMaps[150]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 150).dimension := by
  apply mixed_shape_of_queries directData 150 4 6
    mixed_representative_code150 (by decide)
  · rw [mixed_signs_code150]
    decide
  · rw [mixed_numbers_code150]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers151 : Array Nat := #[495, 1134, 1180]
def holoSigns151 : Array Int := #[1, 1, 1]

theorem holo_map_data_code151 :
    (directData.holoMaps[151]!.representative,
      directData.holoMaps[151]!.pairNumbers,
      directData.holoMaps[151]!.signs) =
        (4,holoNumbers151,holoSigns151) := by
  exact projection_of_list_query directData.holoMaps 151
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers151,holoSigns151) (by decide +kernel)

theorem holo_representative_code151 : directData.holoMaps[151]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers151 holoSigns151 holo_map_data_code151

theorem holo_numbers_code151 : directData.holoMaps[151]!.pairNumbers = holoNumbers151 :=
  map_numbers_of_tuple _ 4 holoNumbers151 holoSigns151 holo_map_data_code151

theorem holo_signs_code151 : directData.holoMaps[151]!.signs = holoSigns151 :=
  map_signs_of_tuple _ 4 holoNumbers151 holoSigns151 holo_map_data_code151

theorem holo_dimension_code151 :
    ((holoCoordinates directData).gram 151).dimension = 3 :=
  holo_dimension_of_queries directData 151 4 3
    holo_representative_code151 holo_gram_dimension004

theorem holo_shape_code151 :
    directData.holoMaps[151]!.representative < 5 ∧
      directData.holoMaps[151]!.signs.size = directData.holoMaps[151]!.pairNumbers.size ∧
      directData.holoMaps[151]!.pairNumbers.size =
        ((holoCoordinates directData).gram 151).dimension := by
  apply holo_shape_of_queries directData 151 4 3
    holo_representative_code151 (by decide)
  · rw [holo_signs_code151]
    decide
  · rw [holo_numbers_code151]
    decide
  · exact holo_gram_dimension004

def mixedNumbers151 : Array Nat := #[523, 1324, 1390, 3370, 3436, 3625]
def mixedSigns151 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code151 :
    (directData.mixedMaps[151]!.representative,
      directData.mixedMaps[151]!.pairNumbers,
      directData.mixedMaps[151]!.signs) =
        (4,mixedNumbers151,mixedSigns151) := by
  exact projection_of_list_query directData.mixedMaps 151
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers151,mixedSigns151) (by decide +kernel)

theorem mixed_representative_code151 : directData.mixedMaps[151]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers151 mixedSigns151 mixed_map_data_code151

theorem mixed_numbers_code151 : directData.mixedMaps[151]!.pairNumbers = mixedNumbers151 :=
  map_numbers_of_tuple _ 4 mixedNumbers151 mixedSigns151 mixed_map_data_code151

theorem mixed_signs_code151 : directData.mixedMaps[151]!.signs = mixedSigns151 :=
  map_signs_of_tuple _ 4 mixedNumbers151 mixedSigns151 mixed_map_data_code151

theorem mixed_dimension_code151 :
    ((mixedCoordinates directData).gram 151).dimension = 6 :=
  mixed_dimension_of_queries directData 151 4 6
    mixed_representative_code151 mixed_gram_dimension004

theorem mixed_shape_code151 :
    directData.mixedMaps[151]!.representative < 5 ∧
      directData.mixedMaps[151]!.signs.size = directData.mixedMaps[151]!.pairNumbers.size ∧
      directData.mixedMaps[151]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 151).dimension := by
  apply mixed_shape_of_queries directData 151 4 6
    mixed_representative_code151 (by decide)
  · rw [mixed_signs_code151]
    decide
  · rw [mixed_numbers_code151]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers152 : Array Nat := #[59, 188, 442, 677, 896, 1099, 1415, 1682, 126, 253, 1880, 1825, 1908, 1855]
def holoSigns152 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code152 :
    (directData.holoMaps[152]!.representative,
      directData.holoMaps[152]!.pairNumbers,
      directData.holoMaps[152]!.signs) =
        (2,holoNumbers152,holoSigns152) := by
  exact projection_of_list_query directData.holoMaps 152
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers152,holoSigns152) (by decide +kernel)

theorem holo_representative_code152 : directData.holoMaps[152]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers152 holoSigns152 holo_map_data_code152

theorem holo_numbers_code152 : directData.holoMaps[152]!.pairNumbers = holoNumbers152 :=
  map_numbers_of_tuple _ 2 holoNumbers152 holoSigns152 holo_map_data_code152

theorem holo_signs_code152 : directData.holoMaps[152]!.signs = holoSigns152 :=
  map_signs_of_tuple _ 2 holoNumbers152 holoSigns152 holo_map_data_code152

theorem holo_dimension_code152 :
    ((holoCoordinates directData).gram 152).dimension = 14 :=
  holo_dimension_of_queries directData 152 2 14
    holo_representative_code152 holo_gram_dimension002

theorem holo_shape_code152 :
    directData.holoMaps[152]!.representative < 5 ∧
      directData.holoMaps[152]!.signs.size = directData.holoMaps[152]!.pairNumbers.size ∧
      directData.holoMaps[152]!.pairNumbers.size =
        ((holoCoordinates directData).gram 152).dimension := by
  apply holo_shape_of_queries directData 152 2 14
    holo_representative_code152 (by decide)
  · rw [holo_signs_code152]
    decide
  · rw [holo_numbers_code152]
    decide
  · exact holo_gram_dimension002

def mixedNumbers152 : Array Nat := #[59, 191, 463, 732, 1001, 1270, 1740, 2210, 127, 259, 3821, 4093, 4164, 4235, 4306, 4380, 4454, 3953, 3889, 4021, 3188, 3320, 3256, 3388, 2528, 2660, 2596, 2728]
def mixedSigns152 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code152 :
    (directData.mixedMaps[152]!.representative,
      directData.mixedMaps[152]!.pairNumbers,
      directData.mixedMaps[152]!.signs) =
        (2,mixedNumbers152,mixedSigns152) := by
  exact projection_of_list_query directData.mixedMaps 152
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers152,mixedSigns152) (by decide +kernel)

theorem mixed_representative_code152 : directData.mixedMaps[152]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers152 mixedSigns152 mixed_map_data_code152

theorem mixed_numbers_code152 : directData.mixedMaps[152]!.pairNumbers = mixedNumbers152 :=
  map_numbers_of_tuple _ 2 mixedNumbers152 mixedSigns152 mixed_map_data_code152

theorem mixed_signs_code152 : directData.mixedMaps[152]!.signs = mixedSigns152 :=
  map_signs_of_tuple _ 2 mixedNumbers152 mixedSigns152 mixed_map_data_code152

theorem mixed_dimension_code152 :
    ((mixedCoordinates directData).gram 152).dimension = 28 :=
  mixed_dimension_of_queries directData 152 2 28
    mixed_representative_code152 mixed_gram_dimension002

theorem mixed_shape_code152 :
    directData.mixedMaps[152]!.representative < 5 ∧
      directData.mixedMaps[152]!.signs.size = directData.mixedMaps[152]!.pairNumbers.size ∧
      directData.mixedMaps[152]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 152).dimension := by
  apply mixed_shape_of_queries directData 152 2 28
    mixed_representative_code152 (by decide)
  · rw [mixed_signs_code152]
    decide
  · rw [mixed_numbers_code152]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers153 : Array Nat := #[49, 178, 432, 667, 886, 1089, 1405, 1672, 116, 243, 1835, 1890, 1865, 1918]
def holoSigns153 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code153 :
    (directData.holoMaps[153]!.representative,
      directData.holoMaps[153]!.pairNumbers,
      directData.holoMaps[153]!.signs) =
        (2,holoNumbers153,holoSigns153) := by
  exact projection_of_list_query directData.holoMaps 153
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers153,holoSigns153) (by decide +kernel)

theorem holo_representative_code153 : directData.holoMaps[153]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers153 holoSigns153 holo_map_data_code153

theorem holo_numbers_code153 : directData.holoMaps[153]!.pairNumbers = holoNumbers153 :=
  map_numbers_of_tuple _ 2 holoNumbers153 holoSigns153 holo_map_data_code153

theorem holo_signs_code153 : directData.holoMaps[153]!.signs = holoSigns153 :=
  map_signs_of_tuple _ 2 holoNumbers153 holoSigns153 holo_map_data_code153

theorem holo_dimension_code153 :
    ((holoCoordinates directData).gram 153).dimension = 14 :=
  holo_dimension_of_queries directData 153 2 14
    holo_representative_code153 holo_gram_dimension002

theorem holo_shape_code153 :
    directData.holoMaps[153]!.representative < 5 ∧
      directData.holoMaps[153]!.signs.size = directData.holoMaps[153]!.pairNumbers.size ∧
      directData.holoMaps[153]!.pairNumbers.size =
        ((holoCoordinates directData).gram 153).dimension := by
  apply holo_shape_of_queries directData 153 2 14
    holo_representative_code153 (by decide)
  · rw [holo_signs_code153]
    decide
  · rw [holo_numbers_code153]
    decide
  · exact holo_gram_dimension002

def mixedNumbers153 : Array Nat := #[49, 181, 453, 722, 991, 1260, 1730, 2200, 117, 249, 3151, 3423, 3494, 3565, 3636, 3710, 3784, 3283, 3219, 3351, 2538, 2670, 2606, 2738, 3858, 3990, 3926, 4058]
def mixedSigns153 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code153 :
    (directData.mixedMaps[153]!.representative,
      directData.mixedMaps[153]!.pairNumbers,
      directData.mixedMaps[153]!.signs) =
        (2,mixedNumbers153,mixedSigns153) := by
  exact projection_of_list_query directData.mixedMaps 153
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers153,mixedSigns153) (by decide +kernel)

theorem mixed_representative_code153 : directData.mixedMaps[153]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers153 mixedSigns153 mixed_map_data_code153

theorem mixed_numbers_code153 : directData.mixedMaps[153]!.pairNumbers = mixedNumbers153 :=
  map_numbers_of_tuple _ 2 mixedNumbers153 mixedSigns153 mixed_map_data_code153

theorem mixed_signs_code153 : directData.mixedMaps[153]!.signs = mixedSigns153 :=
  map_signs_of_tuple _ 2 mixedNumbers153 mixedSigns153 mixed_map_data_code153

theorem mixed_dimension_code153 :
    ((mixedCoordinates directData).gram 153).dimension = 28 :=
  mixed_dimension_of_queries directData 153 2 28
    mixed_representative_code153 mixed_gram_dimension002

theorem mixed_shape_code153 :
    directData.mixedMaps[153]!.representative < 5 ∧
      directData.mixedMaps[153]!.signs.size = directData.mixedMaps[153]!.pairNumbers.size ∧
      directData.mixedMaps[153]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 153).dimension := by
  apply mixed_shape_of_queries directData 153 2 28
    mixed_representative_code153 (by decide)
  · rw [mixed_signs_code153]
    decide
  · rw [mixed_numbers_code153]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers154 : Array Nat := #[195, 995, 1092, 1046, 1141, 1416, 1681, 2007, 1887]
def holoSigns154 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code154 :
    (directData.holoMaps[154]!.representative,
      directData.holoMaps[154]!.pairNumbers,
      directData.holoMaps[154]!.signs) =
        (3,holoNumbers154,holoSigns154) := by
  exact projection_of_list_query directData.holoMaps 154
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers154,holoSigns154) (by decide +kernel)

theorem holo_representative_code154 : directData.holoMaps[154]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers154 holoSigns154 holo_map_data_code154

theorem holo_numbers_code154 : directData.holoMaps[154]!.pairNumbers = holoNumbers154 :=
  map_numbers_of_tuple _ 3 holoNumbers154 holoSigns154 holo_map_data_code154

theorem holo_signs_code154 : directData.holoMaps[154]!.signs = holoSigns154 :=
  map_signs_of_tuple _ 3 holoNumbers154 holoSigns154 holo_map_data_code154

theorem holo_dimension_code154 :
    ((holoCoordinates directData).gram 154).dimension = 9 :=
  holo_dimension_of_queries directData 154 3 9
    holo_representative_code154 holo_gram_dimension003

theorem holo_shape_code154 :
    directData.holoMaps[154]!.representative < 5 ∧
      directData.holoMaps[154]!.signs.size = directData.holoMaps[154]!.pairNumbers.size ∧
      directData.holoMaps[154]!.pairNumbers.size =
        ((holoCoordinates directData).gram 154).dimension := by
  apply holo_shape_of_queries directData 154 3 9
    holo_representative_code154 (by decide)
  · rw [holo_signs_code154]
    decide
  · rw [holo_numbers_code154]
    decide
  · exact holo_gram_dimension003

def mixedNumbers154 : Array Nat := #[198, 1131, 1263, 1199, 1331, 1741, 2209, 3837, 3969, 3905, 4037, 4290, 4387, 4447, 3327, 3657, 2667, 2997]
def mixedSigns154 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code154 :
    (directData.mixedMaps[154]!.representative,
      directData.mixedMaps[154]!.pairNumbers,
      directData.mixedMaps[154]!.signs) =
        (3,mixedNumbers154,mixedSigns154) := by
  exact projection_of_list_query directData.mixedMaps 154
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers154,mixedSigns154) (by decide +kernel)

theorem mixed_representative_code154 : directData.mixedMaps[154]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers154 mixedSigns154 mixed_map_data_code154

theorem mixed_numbers_code154 : directData.mixedMaps[154]!.pairNumbers = mixedNumbers154 :=
  map_numbers_of_tuple _ 3 mixedNumbers154 mixedSigns154 mixed_map_data_code154

theorem mixed_signs_code154 : directData.mixedMaps[154]!.signs = mixedSigns154 :=
  map_signs_of_tuple _ 3 mixedNumbers154 mixedSigns154 mixed_map_data_code154

theorem mixed_dimension_code154 :
    ((mixedCoordinates directData).gram 154).dimension = 18 :=
  mixed_dimension_of_queries directData 154 3 18
    mixed_representative_code154 mixed_gram_dimension003

theorem mixed_shape_code154 :
    directData.mixedMaps[154]!.representative < 5 ∧
      directData.mixedMaps[154]!.signs.size = directData.mixedMaps[154]!.pairNumbers.size ∧
      directData.mixedMaps[154]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 154).dimension := by
  apply mixed_shape_of_queries directData 154 3 18
    mixed_representative_code154 (by decide)
  · rw [mixed_signs_code154]
    decide
  · rw [mixed_numbers_code154]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
