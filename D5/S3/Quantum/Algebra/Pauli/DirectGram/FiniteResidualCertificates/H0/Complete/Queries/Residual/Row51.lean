/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row51
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row51_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row51.full_residual_row51_query
   digest: Exact full_residual_row51_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow51 : Index → Int :=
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
    615843692178, (-868165741872), 6736077602265,
    12800320406094, (-7643313418377), 7906421369067,
    1917239964665893725, (-1959897852814), 3158804504669,
    (-11190321236874), 4882995392067, 3833749628787,
    3874960561446, 2697389079099, (-10002612390342),
    5495896703583, (-223682544415), (-23675319594498),
    (-18556617237015), (-7013105533434), 9060211095507,
    8010965332227]

def fullResidualRow51List : List Int :=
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
    615843692178, (-868165741872), 6736077602265,
    12800320406094, (-7643313418377), 7906421369067,
    1917239964665893725, (-1959897852814), 3158804504669,
    (-11190321236874), 4882995392067, 3833749628787,
    3874960561446, 2697389079099, (-10002612390342),
    5495896703583, (-223682544415), (-23675319594498),
    (-18556617237015), (-7013105533434), 9060211095507,
    8010965332227]

theorem full_residual_row51_slice :
    (completeResidualFlat.drop 3417).take 67 = fullResidualRow51List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row51_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 51 j = fullResidualRow51 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3417 + j.val]! = fullResidualRow51 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow51List
    3417 67 j (fullResidualRow51 j) complete_residual_actual_toList full_residual_row51_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
