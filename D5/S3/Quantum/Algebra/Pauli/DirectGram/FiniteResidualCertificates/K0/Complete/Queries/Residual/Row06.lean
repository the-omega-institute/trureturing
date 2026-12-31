/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row06
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row06_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row06.full_residual_row06_query
   digest: Exact full_residual_row06_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow06 : Index → Int :=
  ![(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), 16729701551926, (-66622951438032),
    7219702091266612101, (-35870790410004), (-48520640159442),
    (-36958811836815), 35824927113987, (-8146972022310),
    (-48520640159442), (-36958811836815), 35824927113987,
    (-8146972022310), (-4712196606480), (-17554506357564),
    77646936796704, 9277108558047, (-14120471644587),
    15516270329868, 15516270329868, (-4712196606480),
    (-17554506357564), 77646936796704, 9277108558047,
    (-14120471644587), 15516270329868, 15516270329868,
    (-4712196606480), (-17554506357564), 77646936796704,
    9277108558047, (-14120471644587), 15516270329868,
    15516270329868, (-4712196606480), (-17554506357564),
    77646936796704, 9277108558047, (-14120471644587),
    15516270329868, 15516270329868, (-22953002119902),
    (-22953002119902), (-22953002119902), (-4712196606480),
    (-17554506357564), 77646936796704, 9277108558047,
    (-14120471644587), 15516270329868, 15516270329868,
    (-22953002119902), (-22953002119902), (-22953002119902),
    (-4712196606480), (-17554506357564), 77646936796704,
    9277108558047, (-14120471644587), 15516270329868,
    15516270329868, (-22953002119902), (-22953002119902),
    (-22953002119902)]

def fullResidualRow06List : List Int :=
  [(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), 16729701551926, (-66622951438032),
    7219702091266612101, (-35870790410004), (-48520640159442),
    (-36958811836815), 35824927113987, (-8146972022310),
    (-48520640159442), (-36958811836815), 35824927113987,
    (-8146972022310), (-4712196606480), (-17554506357564),
    77646936796704, 9277108558047, (-14120471644587),
    15516270329868, 15516270329868, (-4712196606480),
    (-17554506357564), 77646936796704, 9277108558047,
    (-14120471644587), 15516270329868, 15516270329868,
    (-4712196606480), (-17554506357564), 77646936796704,
    9277108558047, (-14120471644587), 15516270329868,
    15516270329868, (-4712196606480), (-17554506357564),
    77646936796704, 9277108558047, (-14120471644587),
    15516270329868, 15516270329868, (-22953002119902),
    (-22953002119902), (-22953002119902), (-4712196606480),
    (-17554506357564), 77646936796704, 9277108558047,
    (-14120471644587), 15516270329868, 15516270329868,
    (-22953002119902), (-22953002119902), (-22953002119902),
    (-4712196606480), (-17554506357564), 77646936796704,
    9277108558047, (-14120471644587), 15516270329868,
    15516270329868, (-22953002119902), (-22953002119902),
    (-22953002119902)]

theorem full_residual_row06_slice :
    (completeResidualFlat.drop 402).take 67 = fullResidualRow06List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row06_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 6 j = fullResidualRow06 j := by
  change IntegerResidualGenerated.K0.residualNumerators[402 + j.val]! = fullResidualRow06 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow06List
    402 67 j (fullResidualRow06 j) complete_residual_actual_toList full_residual_row06_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
