/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row21
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row21_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row21.full_residual_row21_query
   digest: Exact full_residual_row21_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow21 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-67938554636876),
    6084207491373, 24706918846665, 31038074966052,
    (-27731830849371), (-17603189286903), 20900892549636,
    15368770367478, (-57910210522373), 19003168220751,
    (-25241145754671), (-49329737874846), 48156653166864,
    7219823531739929748, 78266102782659, (-62181093235239),
    (-18264780405531), (-55415624089815), (-78933839703444),
    25171717230396, 23082345438999, 36614205502182,
    (-62181093235239), (-18264780405531), (-55415624089815),
    (-78933839703444), 25171717230396, 23082345438999,
    36614205502182, (-28581415924050), 30545681864877,
    29894285065725, 22423025712816, 16566083082252,
    7397520298938, 59540041899459, 36034583848659,
    28177384086324, 28177384086324, (-28581415924050),
    30545681864877, 29894285065725, 22423025712816,
    16566083082252, 7397520298938, 59540041899459,
    36034583848659, 28177384086324, 28177384086324,
    (-28581415924050), 30545681864877, 29894285065725,
    22423025712816, 16566083082252, 7397520298938,
    59540041899459, 36034583848659, 28177384086324,
    28177384086324]

def fullResidualRow21List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-67938554636876),
    6084207491373, 24706918846665, 31038074966052,
    (-27731830849371), (-17603189286903), 20900892549636,
    15368770367478, (-57910210522373), 19003168220751,
    (-25241145754671), (-49329737874846), 48156653166864,
    7219823531739929748, 78266102782659, (-62181093235239),
    (-18264780405531), (-55415624089815), (-78933839703444),
    25171717230396, 23082345438999, 36614205502182,
    (-62181093235239), (-18264780405531), (-55415624089815),
    (-78933839703444), 25171717230396, 23082345438999,
    36614205502182, (-28581415924050), 30545681864877,
    29894285065725, 22423025712816, 16566083082252,
    7397520298938, 59540041899459, 36034583848659,
    28177384086324, 28177384086324, (-28581415924050),
    30545681864877, 29894285065725, 22423025712816,
    16566083082252, 7397520298938, 59540041899459,
    36034583848659, 28177384086324, 28177384086324,
    (-28581415924050), 30545681864877, 29894285065725,
    22423025712816, 16566083082252, 7397520298938,
    59540041899459, 36034583848659, 28177384086324,
    28177384086324]

theorem full_residual_row21_slice :
    (completeResidualFlat.drop 1407).take 67 = fullResidualRow21List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row21_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 21 j = fullResidualRow21 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1407 + j.val]! = fullResidualRow21 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow21List
    1407 67 j (fullResidualRow21 j) complete_residual_actual_toList full_residual_row21_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
