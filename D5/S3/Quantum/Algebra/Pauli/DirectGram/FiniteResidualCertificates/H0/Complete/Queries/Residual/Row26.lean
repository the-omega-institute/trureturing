/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row26
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row26_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row26.full_residual_row26_query
   digest: Exact full_residual_row26_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow26 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, (-5088326693879), (-11512072667667),
    (-663966580563), (-20643119111394), (-7928347471616),
    (-4106019147516), 7643276855643, (-8468313766692),
    (-1212246661340), (-7225123040421), 8258832580713,
    (-8873247707103), 15536134337841, (-647394682077),
    (-8238962322591), 15026025624137, 6736640171547,
    651237139839, (-1324323458601), 21209865768102,
    (-1126421558878), (-12079055361703), 1917216538319772690,
    4297445779848, 1367356816332, (-2044973383518),
    18603257160033, 17551382739891, 6363197787804,
    30316704378059, 19619431418730, 16689342455214,
    13277012255364, 591841396861, 735082091172,
    (-17862810566172), (-18725151230994), (-8998443589278),
    (-8324325042462), (-9650395458132), (-8988727482306),
    (-15880053705009), (-558068066127), 591841396861,
    735082091172, (-17862810566172), (-18725151230994),
    (-8998443589278), (-8324325042462), (-9650395458132),
    (-8988727482306), (-15880053705009), (-558068066127),
    591841396861, 735082091172, (-17862810566172),
    (-18725151230994), (-8998443589278), (-8324325042462),
    (-9650395458132), (-8988727482306), (-15880053705009),
    (-558068066127)]

def fullResidualRow26List : List Int :=
  [(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, (-5088326693879), (-11512072667667),
    (-663966580563), (-20643119111394), (-7928347471616),
    (-4106019147516), 7643276855643, (-8468313766692),
    (-1212246661340), (-7225123040421), 8258832580713,
    (-8873247707103), 15536134337841, (-647394682077),
    (-8238962322591), 15026025624137, 6736640171547,
    651237139839, (-1324323458601), 21209865768102,
    (-1126421558878), (-12079055361703), 1917216538319772690,
    4297445779848, 1367356816332, (-2044973383518),
    18603257160033, 17551382739891, 6363197787804,
    30316704378059, 19619431418730, 16689342455214,
    13277012255364, 591841396861, 735082091172,
    (-17862810566172), (-18725151230994), (-8998443589278),
    (-8324325042462), (-9650395458132), (-8988727482306),
    (-15880053705009), (-558068066127), 591841396861,
    735082091172, (-17862810566172), (-18725151230994),
    (-8998443589278), (-8324325042462), (-9650395458132),
    (-8988727482306), (-15880053705009), (-558068066127),
    591841396861, 735082091172, (-17862810566172),
    (-18725151230994), (-8998443589278), (-8324325042462),
    (-9650395458132), (-8988727482306), (-15880053705009),
    (-558068066127)]

theorem full_residual_row26_slice :
    (completeResidualFlat.drop 1742).take 67 = fullResidualRow26List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row26_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 26 j = fullResidualRow26 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1742 + j.val]! = fullResidualRow26 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow26List
    1742 67 j (fullResidualRow26 j) complete_residual_actual_toList full_residual_row26_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
