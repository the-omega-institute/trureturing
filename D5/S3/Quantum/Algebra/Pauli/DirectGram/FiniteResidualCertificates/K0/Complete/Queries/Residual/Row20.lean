/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row20
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row20_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row20.full_residual_row20_query
   digest: Exact full_residual_row20_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow20 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 3423479418601, (-11807884495638),
    (-14120471644587), (-14978397270177), (-61164289285011),
    22184394914484, (-12857769669690), (-12758425593210),
    (-25887640913343), 3480778782954, (-18411948258363),
    (-15642898181262), (-69359304886454), 34398604946178,
    10646771917815, (-19219956149493), 7219847363163735663,
    48156653166864, 27157358594751, (-53125339181112),
    (-6775630740846), (-23433993478071), (-52730345038833),
    8430502013934, 5356205518455, (-15643089053658),
    (-53125339181112), (-6775630740846), (-23433993478071),
    (-52730345038833), 8430502013934, 5356205518455,
    (-15643089053658), (-73318010121477), 49400133493923,
    69241217641830, 55991822341788, (-20669571051525),
    16716167723376, (-4283126848737), 26432711725266,
    45781869196107, 45781869196107, (-73318010121477),
    49400133493923, 69241217641830, 55991822341788,
    (-20669571051525), 16716167723376, (-4283126848737),
    26432711725266, 45781869196107, 45781869196107,
    (-73318010121477), 49400133493923, 69241217641830,
    55991822341788, (-20669571051525), 16716167723376,
    (-4283126848737), 26432711725266, 45781869196107,
    45781869196107]

def fullResidualRow20List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 3423479418601, (-11807884495638),
    (-14120471644587), (-14978397270177), (-61164289285011),
    22184394914484, (-12857769669690), (-12758425593210),
    (-25887640913343), 3480778782954, (-18411948258363),
    (-15642898181262), (-69359304886454), 34398604946178,
    10646771917815, (-19219956149493), 7219847363163735663,
    48156653166864, 27157358594751, (-53125339181112),
    (-6775630740846), (-23433993478071), (-52730345038833),
    8430502013934, 5356205518455, (-15643089053658),
    (-53125339181112), (-6775630740846), (-23433993478071),
    (-52730345038833), 8430502013934, 5356205518455,
    (-15643089053658), (-73318010121477), 49400133493923,
    69241217641830, 55991822341788, (-20669571051525),
    16716167723376, (-4283126848737), 26432711725266,
    45781869196107, 45781869196107, (-73318010121477),
    49400133493923, 69241217641830, 55991822341788,
    (-20669571051525), 16716167723376, (-4283126848737),
    26432711725266, 45781869196107, 45781869196107,
    (-73318010121477), 49400133493923, 69241217641830,
    55991822341788, (-20669571051525), 16716167723376,
    (-4283126848737), 26432711725266, 45781869196107,
    45781869196107]

theorem full_residual_row20_slice :
    (completeResidualFlat.drop 1340).take 67 = fullResidualRow20List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row20_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 20 j = fullResidualRow20 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1340 + j.val]! = fullResidualRow20 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow20List
    1340 67 j (fullResidualRow20 j) complete_residual_actual_toList full_residual_row20_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
