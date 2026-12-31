/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row52
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row52_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row52.full_residual_row52_query
   digest: Exact full_residual_row52_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow52 : Index → Int :=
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
    43692430791042, (-38739313358361), 39438627176718,
    9738156042054, 6446343861342, 925416388809,
    50513085997242, (-6274798246134), (-4251850792101),
    (-24780697735761), 23526723989736, 10529035609741,
    5778724456197, (-6335542033920), (-9563834651778),
    (-27077164654188), 7219772162888979969, (-40977133699260),
    (-18378859814766), (-34151616316719), 9760118815458,
    (-19177778821014), 21187214307270, (-8911138517424),
    (-8452256965317), (-28035251826318), 33522267152913,
    (-7683188244336), 24771600569034, 8998844067081,
    52910579199258]

def fullResidualRow52List : List Int :=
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
    43692430791042, (-38739313358361), 39438627176718,
    9738156042054, 6446343861342, 925416388809,
    50513085997242, (-6274798246134), (-4251850792101),
    (-24780697735761), 23526723989736, 10529035609741,
    5778724456197, (-6335542033920), (-9563834651778),
    (-27077164654188), 7219772162888979969, (-40977133699260),
    (-18378859814766), (-34151616316719), 9760118815458,
    (-19177778821014), 21187214307270, (-8911138517424),
    (-8452256965317), (-28035251826318), 33522267152913,
    (-7683188244336), 24771600569034, 8998844067081,
    52910579199258]

theorem full_residual_row52_slice :
    (completeResidualFlat.drop 3484).take 67 = fullResidualRow52List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row52_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 52 j = fullResidualRow52 j := by
  change IntegerResidualGenerated.K0.residualNumerators[3484 + j.val]! = fullResidualRow52 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow52List
    3484 67 j (fullResidualRow52 j) complete_residual_actual_toList full_residual_row52_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
