/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row41
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row41_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row41.full_residual_row41_query
   digest: Exact full_residual_row41_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow41 : Index → Int :=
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
    (-24586685626503), 10668513758199, 14038312690623,
    (-411961004949), 13393935682920, 1917214402881865659,
    (-13048911748774), (-7574534096173), (-29395958404020),
    (-8790413120697), (-9124776809499), 12995244846129,
    8460947744535, (-13764431077683), 196601680704,
    18364790904416, (-16665214093671), (-11190836441070),
    (-11263998361473), 9341546921850, 9007183233048,
    12995244846129, 8460947744535, (-13764431077683),
    196601680704, 18364790904416, (-16665214093671),
    (-11190836441070), (-11263998361473), 9341546921850,
    9007183233048]

def fullResidualRow41List : List Int :=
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
    (-24586685626503), 10668513758199, 14038312690623,
    (-411961004949), 13393935682920, 1917214402881865659,
    (-13048911748774), (-7574534096173), (-29395958404020),
    (-8790413120697), (-9124776809499), 12995244846129,
    8460947744535, (-13764431077683), 196601680704,
    18364790904416, (-16665214093671), (-11190836441070),
    (-11263998361473), 9341546921850, 9007183233048,
    12995244846129, 8460947744535, (-13764431077683),
    196601680704, 18364790904416, (-16665214093671),
    (-11190836441070), (-11263998361473), 9341546921850,
    9007183233048]

theorem full_residual_row41_slice :
    (completeResidualFlat.drop 2747).take 67 = fullResidualRow41List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row41_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 41 j = fullResidualRow41 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2747 + j.val]! = fullResidualRow41 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow41List
    2747 67 j (fullResidualRow41 j) complete_residual_actual_toList full_residual_row41_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
