/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row34
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row34_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row34.full_residual_row34_query
   digest: Exact full_residual_row34_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow34 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 16750933625151, (-27568977048678),
    (-14510991974115), (-31454894239548), 8952282052545,
    (-33616955407035), (-12071511919467), (-25037572957683),
    59293449618, (-22116435405636), (-8042186176596),
    (-27503363769024), 20524860053529, (-6506558022822),
    (-22128187847766), (-2574555154314), (-60661026184),
    (-17818128666624), (-14193042837402), 16733156037000,
    17622618647205, 3259520081103, 19619431418730,
    21865174311794, 7532745996633, 19800491494212,
    32038293704142, 16812953079858, 4162543848684,
    22351880972928, 1917223335811517019, (-12448622695267),
    (-2620151201998), 12551431343308, (-23926345735578),
    (-27189657653301), (-26000590421091), (-37922702182716),
    (-18835761315657), (-18076118349432), 27676100518638,
    (-3858679129305), (-15320127484155), 12551431343308,
    (-23926345735578), (-27189657653301), (-26000590421091),
    (-37922702182716), (-18835761315657), (-18076118349432),
    27676100518638, (-3858679129305), (-15320127484155),
    12551431343308, (-23926345735578), (-27189657653301),
    (-26000590421091), (-37922702182716), (-18835761315657),
    (-18076118349432), 27676100518638, (-3858679129305),
    (-15320127484155)]

def fullResidualRow34List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 16750933625151, (-27568977048678),
    (-14510991974115), (-31454894239548), 8952282052545,
    (-33616955407035), (-12071511919467), (-25037572957683),
    59293449618, (-22116435405636), (-8042186176596),
    (-27503363769024), 20524860053529, (-6506558022822),
    (-22128187847766), (-2574555154314), (-60661026184),
    (-17818128666624), (-14193042837402), 16733156037000,
    17622618647205, 3259520081103, 19619431418730,
    21865174311794, 7532745996633, 19800491494212,
    32038293704142, 16812953079858, 4162543848684,
    22351880972928, 1917223335811517019, (-12448622695267),
    (-2620151201998), 12551431343308, (-23926345735578),
    (-27189657653301), (-26000590421091), (-37922702182716),
    (-18835761315657), (-18076118349432), 27676100518638,
    (-3858679129305), (-15320127484155), 12551431343308,
    (-23926345735578), (-27189657653301), (-26000590421091),
    (-37922702182716), (-18835761315657), (-18076118349432),
    27676100518638, (-3858679129305), (-15320127484155),
    12551431343308, (-23926345735578), (-27189657653301),
    (-26000590421091), (-37922702182716), (-18835761315657),
    (-18076118349432), 27676100518638, (-3858679129305),
    (-15320127484155)]

theorem full_residual_row34_slice :
    (completeResidualFlat.drop 2278).take 67 = fullResidualRow34List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row34_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 34 j = fullResidualRow34 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2278 + j.val]! = fullResidualRow34 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow34List
    2278 67 j (fullResidualRow34 j) complete_residual_actual_toList full_residual_row34_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
