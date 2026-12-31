/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row19
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row19_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row19.full_residual_row19_query
   digest: Exact full_residual_row19_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow19 : Index → Int :=
  ![(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), (-64756160738280), 24292922399361,
    9277108558047, 34339359488940, (-2235280204278),
    19273902264540, (-21557097970353), 13377152890728,
    (-5709268917099), 12807151588440, (-29356214434965),
    15732921501990, (-60700241259812), 3246972131535,
    49851249406332, 7219860999509989413, (-19219956149493),
    (-49329737874846), (-31279864968693), (-2304808331364),
    (-40404795050169), (-3976657862958), 50053049281455,
    (-10984527367110), (-41094309092463), (-23044436186310),
    (-2304808331364), (-40404795050169), (-3976657862958),
    50053049281455, (-10984527367110), (-41094309092463),
    (-23044436186310), (-42681885285105), (-29071055060784),
    (-41473260537687), 35597910318300, (-23500311451713),
    (-53610093177066), (-35560220270913), (-25279959254319),
    4645039376934, 4645039376934, (-42681885285105),
    (-29071055060784), (-41473260537687), 35597910318300,
    (-23500311451713), (-53610093177066), (-35560220270913),
    (-25279959254319), 4645039376934, 4645039376934,
    (-42681885285105), (-29071055060784), (-41473260537687),
    35597910318300, (-23500311451713), (-53610093177066),
    (-35560220270913), (-25279959254319), 4645039376934,
    4645039376934]

def fullResidualRow19List : List Int :=
  [(-5611028577264), (-3236390081100), 715684780008,
    (-68053060236656), (-64756160738280), 24292922399361,
    9277108558047, 34339359488940, (-2235280204278),
    19273902264540, (-21557097970353), 13377152890728,
    (-5709268917099), 12807151588440, (-29356214434965),
    15732921501990, (-60700241259812), 3246972131535,
    49851249406332, 7219860999509989413, (-19219956149493),
    (-49329737874846), (-31279864968693), (-2304808331364),
    (-40404795050169), (-3976657862958), 50053049281455,
    (-10984527367110), (-41094309092463), (-23044436186310),
    (-2304808331364), (-40404795050169), (-3976657862958),
    50053049281455, (-10984527367110), (-41094309092463),
    (-23044436186310), (-42681885285105), (-29071055060784),
    (-41473260537687), 35597910318300, (-23500311451713),
    (-53610093177066), (-35560220270913), (-25279959254319),
    4645039376934, 4645039376934, (-42681885285105),
    (-29071055060784), (-41473260537687), 35597910318300,
    (-23500311451713), (-53610093177066), (-35560220270913),
    (-25279959254319), 4645039376934, 4645039376934,
    (-42681885285105), (-29071055060784), (-41473260537687),
    35597910318300, (-23500311451713), (-53610093177066),
    (-35560220270913), (-25279959254319), 4645039376934,
    4645039376934]

theorem full_residual_row19_slice :
    (completeResidualFlat.drop 1273).take 67 = fullResidualRow19List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row19_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 19 j = fullResidualRow19 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1273 + j.val]! = fullResidualRow19 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow19List
    1273 67 j (fullResidualRow19 j) complete_residual_actual_toList full_residual_row19_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
