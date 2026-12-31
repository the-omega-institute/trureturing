/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row27
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row27_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row27.full_residual_row27_query
   digest: Exact full_residual_row27_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow27 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 16750933625151, (-27568977048678),
    (-14510991974115), (-31454894239548), 8952282052545,
    (-33616955407035), (-12071511919467), (-25037572957683),
    59293449618, (-22116435405636), (-8042186176596),
    (-27503363769024), 20524860053529, (-6506558022822),
    (-22128187847766), (-2574555154314), (-60661026184),
    (-17818128666624), (-14193042837402), 31733224846620,
    446381385957, (-13339334844186), 4297445779848,
    1917219002017000539, 1377709438061, 9523089345440,
    22198942711920, (-2290284093240), (-16827046560324),
    631284829032, 21865174311794, (-321894213498),
    7823485693881, 35122345384555, (-1931000358144),
    (-6621099011670), (-5281140391956), (-22017520247073),
    (-30788957396769), (-29098168248864), 22885592297139,
    85732871445, 699149910030, 35122345384555,
    (-1931000358144), (-6621099011670), (-5281140391956),
    (-22017520247073), (-30788957396769), (-29098168248864),
    22885592297139, 85732871445, 699149910030,
    35122345384555, (-1931000358144), (-6621099011670),
    (-5281140391956), (-22017520247073), (-30788957396769),
    (-29098168248864), 22885592297139, 85732871445,
    699149910030]

def fullResidualRow27List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 16750933625151, (-27568977048678),
    (-14510991974115), (-31454894239548), 8952282052545,
    (-33616955407035), (-12071511919467), (-25037572957683),
    59293449618, (-22116435405636), (-8042186176596),
    (-27503363769024), 20524860053529, (-6506558022822),
    (-22128187847766), (-2574555154314), (-60661026184),
    (-17818128666624), (-14193042837402), 31733224846620,
    446381385957, (-13339334844186), 4297445779848,
    1917219002017000539, 1377709438061, 9523089345440,
    22198942711920, (-2290284093240), (-16827046560324),
    631284829032, 21865174311794, (-321894213498),
    7823485693881, 35122345384555, (-1931000358144),
    (-6621099011670), (-5281140391956), (-22017520247073),
    (-30788957396769), (-29098168248864), 22885592297139,
    85732871445, 699149910030, 35122345384555,
    (-1931000358144), (-6621099011670), (-5281140391956),
    (-22017520247073), (-30788957396769), (-29098168248864),
    22885592297139, 85732871445, 699149910030,
    35122345384555, (-1931000358144), (-6621099011670),
    (-5281140391956), (-22017520247073), (-30788957396769),
    (-29098168248864), 22885592297139, 85732871445,
    699149910030]

theorem full_residual_row27_slice :
    (completeResidualFlat.drop 1809).take 67 = fullResidualRow27List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row27_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 27 j = fullResidualRow27 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1809 + j.val]! = fullResidualRow27 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow27List
    1809 67 j (fullResidualRow27 j) complete_residual_actual_toList full_residual_row27_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
