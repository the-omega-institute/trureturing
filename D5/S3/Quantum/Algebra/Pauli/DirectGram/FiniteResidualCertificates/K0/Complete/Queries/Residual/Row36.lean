/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row36
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row36_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row36.full_residual_row36_query
   digest: Exact full_residual_row36_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow36 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, 8925476372406, 20863775696643,
    (-7981578304128), (-23044436186310), (-15643089053658),
    36614205502182, (-4674721639071), (-17592143395662),
    77221720822158, 55606290822225, 34676060598630,
    (-3673297441044), 50984766571167, 20274503521569,
    (-16336649414657), 71818796701773, 51125504988492,
    36614136686688, (-19818563714994), 37280216757597,
    7219806307845153660, (-28590303464613), 11529377364717,
    43492157149158, 32837707100322, 20389075621893,
    43692430791042, 19780615036710, (-35006957487513),
    (-24090487436961), (-9100216928583), (-28590303464613),
    11529377364717, 43492157149158, 32837707100322,
    20389075621893, 43692430791042, 19780615036710,
    (-35006957487513), (-24090487436961), (-9100216928583),
    (-28590303464613), 11529377364717, 43492157149158,
    32837707100322, 20389075621893, 43692430791042,
    19780615036710, (-35006957487513), (-24090487436961),
    (-9100216928583)]

def fullResidualRow36List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, 8925476372406, 20863775696643,
    (-7981578304128), (-23044436186310), (-15643089053658),
    36614205502182, (-4674721639071), (-17592143395662),
    77221720822158, 55606290822225, 34676060598630,
    (-3673297441044), 50984766571167, 20274503521569,
    (-16336649414657), 71818796701773, 51125504988492,
    36614136686688, (-19818563714994), 37280216757597,
    7219806307845153660, (-28590303464613), 11529377364717,
    43492157149158, 32837707100322, 20389075621893,
    43692430791042, 19780615036710, (-35006957487513),
    (-24090487436961), (-9100216928583), (-28590303464613),
    11529377364717, 43492157149158, 32837707100322,
    20389075621893, 43692430791042, 19780615036710,
    (-35006957487513), (-24090487436961), (-9100216928583),
    (-28590303464613), 11529377364717, 43492157149158,
    32837707100322, 20389075621893, 43692430791042,
    19780615036710, (-35006957487513), (-24090487436961),
    (-9100216928583)]

theorem full_residual_row36_slice :
    (completeResidualFlat.drop 2412).take 67 = fullResidualRow36List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row36_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 36 j = fullResidualRow36 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2412 + j.val]! = fullResidualRow36 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow36List
    2412 67 j (fullResidualRow36 j) complete_residual_actual_toList full_residual_row36_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
