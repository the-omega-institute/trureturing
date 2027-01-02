/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row42
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row42_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row42.full_residual_row42_query
   digest: Exact full_residual_row42_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow42 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-67938554636876),
    6084207491373, 24706918846665, 31038074966052,
    (-27731830849371), (-17603189286903), 20900892549636,
    15368770367478, (-9166125108591), (-29046165642117),
    (-36884730946401), (-53610093177066), 16716167723376,
    7397520298938, 25428968120457, 10501561751175,
    (-7351765765110), (-28174219217361), (-26380921461210),
    (-9500726839923), 7213805955180, 38474159360967,
    (-26220968899884), (-7699044066183), (-14632372572408),
    (-9184945547313), 29965064859081, 38883751746741,
    43692430791042, (-11754006799502), 3069049792248,
    2483771674230, (-12406576951890), (-55706214255879),
    7219758764816894538, (-48029162493378), (-8150354713611),
    (-12773839584627), 23752010010366, (-7311331039122),
    (-4079724184008), (-20753479477269), (-32150237706873),
    (-20442303199494), 50513085997242, (-23819388119109),
    (-6116349949578), (-10739834820594), 25786014774399,
    (-7311331039122), (-4079724184008), (-20753479477269),
    (-32150237706873), (-20442303199494), 50513085997242,
    (-23819388119109), (-6116349949578), (-10739834820594),
    25786014774399]

def fullResidualRow42List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-67938554636876),
    6084207491373, 24706918846665, 31038074966052,
    (-27731830849371), (-17603189286903), 20900892549636,
    15368770367478, (-9166125108591), (-29046165642117),
    (-36884730946401), (-53610093177066), 16716167723376,
    7397520298938, 25428968120457, 10501561751175,
    (-7351765765110), (-28174219217361), (-26380921461210),
    (-9500726839923), 7213805955180, 38474159360967,
    (-26220968899884), (-7699044066183), (-14632372572408),
    (-9184945547313), 29965064859081, 38883751746741,
    43692430791042, (-11754006799502), 3069049792248,
    2483771674230, (-12406576951890), (-55706214255879),
    7219758764816894538, (-48029162493378), (-8150354713611),
    (-12773839584627), 23752010010366, (-7311331039122),
    (-4079724184008), (-20753479477269), (-32150237706873),
    (-20442303199494), 50513085997242, (-23819388119109),
    (-6116349949578), (-10739834820594), 25786014774399,
    (-7311331039122), (-4079724184008), (-20753479477269),
    (-32150237706873), (-20442303199494), 50513085997242,
    (-23819388119109), (-6116349949578), (-10739834820594),
    25786014774399]

theorem full_residual_row42_slice :
    (completeResidualFlat.drop 2814).take 67 = fullResidualRow42List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row42_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 42 j = fullResidualRow42 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2814 + j.val]! = fullResidualRow42 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow42List
    2814 67 j (fullResidualRow42 j) complete_residual_actual_toList full_residual_row42_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
