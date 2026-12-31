/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row15
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row15_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row15.full_residual_row15_query
   digest: Exact full_residual_row15_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow15 : Index → Int :=
  ![(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), 2007908630640, 32168716914708,
    (-8146972022310), 69367140538773, (-23592619472103),
    29238882492897, (-5993082703674), 78655003075077,
    (-33944773290032), 8834549390106, (-25466187825606),
    7219847963321805834, (-46474143251085), (-2704790613888),
    (-4622781069522), 15732921501990, (-15642898181262),
    15368770367478, 13273845158871, (-46474143251085),
    (-2704790613888), (-4622781069522), 15732921501990,
    (-15642898181262), 15368770367478, 13273845158871,
    (-46474143251085), (-2704790613888), (-4622781069522),
    15732921501990, (-15642898181262), 15368770367478,
    13273845158871, (-46474143251085), (-2704790613888),
    (-4622781069522), 15732921501990, (-15642898181262),
    15368770367478, 13273845158871, (-19611561219588),
    (-19611561219588), (-19611561219588), (-46474143251085),
    (-2704790613888), (-4622781069522), 15732921501990,
    (-15642898181262), 15368770367478, 13273845158871,
    (-19611561219588), (-19611561219588), (-19611561219588),
    (-46474143251085), (-2704790613888), (-4622781069522),
    15732921501990, (-15642898181262), 15368770367478,
    13273845158871, (-19611561219588), (-19611561219588),
    (-19611561219588)]

def fullResidualRow15List : List Int :=
  [(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), 2007908630640, 32168716914708,
    (-8146972022310), 69367140538773, (-23592619472103),
    29238882492897, (-5993082703674), 78655003075077,
    (-33944773290032), 8834549390106, (-25466187825606),
    7219847963321805834, (-46474143251085), (-2704790613888),
    (-4622781069522), 15732921501990, (-15642898181262),
    15368770367478, 13273845158871, (-46474143251085),
    (-2704790613888), (-4622781069522), 15732921501990,
    (-15642898181262), 15368770367478, 13273845158871,
    (-46474143251085), (-2704790613888), (-4622781069522),
    15732921501990, (-15642898181262), 15368770367478,
    13273845158871, (-46474143251085), (-2704790613888),
    (-4622781069522), 15732921501990, (-15642898181262),
    15368770367478, 13273845158871, (-19611561219588),
    (-19611561219588), (-19611561219588), (-46474143251085),
    (-2704790613888), (-4622781069522), 15732921501990,
    (-15642898181262), 15368770367478, 13273845158871,
    (-19611561219588), (-19611561219588), (-19611561219588),
    (-46474143251085), (-2704790613888), (-4622781069522),
    15732921501990, (-15642898181262), 15368770367478,
    13273845158871, (-19611561219588), (-19611561219588),
    (-19611561219588)]

theorem full_residual_row15_slice :
    (completeResidualFlat.drop 1005).take 67 = fullResidualRow15List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row15_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 15 j = fullResidualRow15 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1005 + j.val]! = fullResidualRow15 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow15List
    1005 67 j (fullResidualRow15 j) complete_residual_actual_toList full_residual_row15_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
