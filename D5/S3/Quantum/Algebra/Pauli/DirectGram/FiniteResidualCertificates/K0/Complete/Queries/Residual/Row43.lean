/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row43
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row43_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row43.full_residual_row43_query
   digest: Exact full_residual_row43_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow43 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, (-2115496950435), (-22610965374027),
    (-16565221320876), (-35560220270913), (-4283126848737),
    59540041899459, 29627490156858, (-2812464956763),
    (-19260434779506), (-26198578874322), (-26674917837543),
    (-43446503916090), 36690832111329, (-2659204743228),
    (-43001266383306), (-19288714630347), (-12337733779137),
    (-9159943473414), (-10160895663270), 54441676459368,
    19780615036710, (-8979989518577), 1362750300747,
    14661781540164, (-2498203805328), (-77864953833381),
    (-48029162493378), 7219688409998930745, 7726958540928,
    (-6571282061916), 26542611109872, (-19749693139209),
    (-11126691917253), (-13916137853079), (-27582532802055),
    (-51146149506606), (-6274798246134), (-44404461019182),
    (-709223697369), (-15007464300213), 18106428871575,
    (-19749693139209), (-11126691917253), (-13916137853079),
    (-27582532802055), (-51146149506606), (-6274798246134),
    (-44404461019182), (-709223697369), (-15007464300213),
    18106428871575]

def fullResidualRow43List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 8204004456516, (-29133571075191),
    15516270329868, (-795536083584), (-69473923118226),
    (-18232753492503), 2126082236553, (-17634653057637),
    (-25703850036458), (-12088755324657), 21294543676626,
    13273845158871, (-2115496950435), (-22610965374027),
    (-16565221320876), (-35560220270913), (-4283126848737),
    59540041899459, 29627490156858, (-2812464956763),
    (-19260434779506), (-26198578874322), (-26674917837543),
    (-43446503916090), 36690832111329, (-2659204743228),
    (-43001266383306), (-19288714630347), (-12337733779137),
    (-9159943473414), (-10160895663270), 54441676459368,
    19780615036710, (-8979989518577), 1362750300747,
    14661781540164, (-2498203805328), (-77864953833381),
    (-48029162493378), 7219688409998930745, 7726958540928,
    (-6571282061916), 26542611109872, (-19749693139209),
    (-11126691917253), (-13916137853079), (-27582532802055),
    (-51146149506606), (-6274798246134), (-44404461019182),
    (-709223697369), (-15007464300213), 18106428871575,
    (-19749693139209), (-11126691917253), (-13916137853079),
    (-27582532802055), (-51146149506606), (-6274798246134),
    (-44404461019182), (-709223697369), (-15007464300213),
    18106428871575]

theorem full_residual_row43_slice :
    (completeResidualFlat.drop 2881).take 67 = fullResidualRow43List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row43_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 43 j = fullResidualRow43 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2881 + j.val]! = fullResidualRow43 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow43List
    2881 67 j (fullResidualRow43 j) complete_residual_actual_toList full_residual_row43_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
