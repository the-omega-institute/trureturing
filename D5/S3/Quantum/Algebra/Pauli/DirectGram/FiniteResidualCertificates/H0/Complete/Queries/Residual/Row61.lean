/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row61
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row61_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row61.full_residual_row61_query
   digest: Exact full_residual_row61_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow61 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 16750933625151, (-27568977048678),
    (-14510991974115), (-31454894239548), 8952282052545,
    (-33616955407035), (-12071511919467), (-25037572957683),
    59293449618, (-22116435405636), (-8042186176596),
    (-27503363769024), 4924155834169, 9086910304329,
    9822360111135, 5064561255897, (-8601875574357),
    (-457620154134), 5889822075852, 13013781619267,
    (-11147405432163), (-6283746406509), (-8998443589278),
    (-22017520247073), (-14170845097266), (-14172329010840),
    4288824180784, 6338006421318, 4804276296534,
    2720537631669, (-37922702182716), (-21349269342687),
    (-24586685626503), 4875497916120, 4780797985392,
    (-5931877023072), 9257631034080, 18364790904416,
    (-4404755877093), 3126663416448, (-12474229575522),
    615843692178, (-868165741872), 13285275179007,
    11923991745237, (-1339622722581), 10214862652566,
    (-223682544415), (-23216945593413), (-16518191617785),
    (-8379189851175), 8931735622095, 11858030444832,
    (-2003738143968), (-5143028326644), (-9509198616411),
    9844287878646, 1917211100992029414, 2499954546617,
    8274412499738, 22168188193515, 38697804412059,
    39154144262883]

def fullResidualRow61List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 16750933625151, (-27568977048678),
    (-14510991974115), (-31454894239548), 8952282052545,
    (-33616955407035), (-12071511919467), (-25037572957683),
    59293449618, (-22116435405636), (-8042186176596),
    (-27503363769024), 4924155834169, 9086910304329,
    9822360111135, 5064561255897, (-8601875574357),
    (-457620154134), 5889822075852, 13013781619267,
    (-11147405432163), (-6283746406509), (-8998443589278),
    (-22017520247073), (-14170845097266), (-14172329010840),
    4288824180784, 6338006421318, 4804276296534,
    2720537631669, (-37922702182716), (-21349269342687),
    (-24586685626503), 4875497916120, 4780797985392,
    (-5931877023072), 9257631034080, 18364790904416,
    (-4404755877093), 3126663416448, (-12474229575522),
    615843692178, (-868165741872), 13285275179007,
    11923991745237, (-1339622722581), 10214862652566,
    (-223682544415), (-23216945593413), (-16518191617785),
    (-8379189851175), 8931735622095, 11858030444832,
    (-2003738143968), (-5143028326644), (-9509198616411),
    9844287878646, 1917211100992029414, 2499954546617,
    8274412499738, 22168188193515, 38697804412059,
    39154144262883]

theorem full_residual_row61_slice :
    (completeResidualFlat.drop 4087).take 67 = fullResidualRow61List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row61_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 61 j = fullResidualRow61 j := by
  change IntegerResidualGenerated.H0.residualNumerators[4087 + j.val]! = fullResidualRow61 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow61List
    4087 67 j (fullResidualRow61 j) complete_residual_actual_toList full_residual_row61_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
