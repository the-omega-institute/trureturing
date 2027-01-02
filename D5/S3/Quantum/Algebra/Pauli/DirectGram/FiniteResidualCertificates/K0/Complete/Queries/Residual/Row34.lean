/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row34
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row34_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row34.full_residual_row34_query
   digest: Exact full_residual_row34_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow34 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 3423479418601, (-11807884495638),
    (-14120471644587), (-14978397270177), (-61164289285011),
    22184394914484, (-12857769669690), (-12758425593210),
    (-25887640913343), 3480778782954, (-18411948258363),
    (-15642898181262), (-9574246149831), 29824012153980,
    7586829742833, (-10984527367110), 8430502013934,
    25171717230396, 8349147976059, (-47083948651080),
    63014261645016, 48007003234707, 23568273783351,
    (-35361550941222), (-7639349782680), (-11361669807609),
    (-56680538785013), 54319323190275, 40234203066618,
    22214335537053, 7219713342705250761, (-5373956654121),
    (-19818563714994), (-82270514201931), 19516669992801,
    58087621366866, 43924672090269, 4860687000609,
    29965064859081, (-10160895663270), (-32375833953804),
    (-6640823139390), 23988472015662, (-82270514201931),
    19516669992801, 58087621366866, 43924672090269,
    4860687000609, 29965064859081, (-10160895663270),
    (-32375833953804), (-6640823139390), 23988472015662,
    (-82270514201931), 19516669992801, 58087621366866,
    43924672090269, 4860687000609, 29965064859081,
    (-10160895663270), (-32375833953804), (-6640823139390),
    23988472015662]

def fullResidualRow34List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 3423479418601, (-11807884495638),
    (-14120471644587), (-14978397270177), (-61164289285011),
    22184394914484, (-12857769669690), (-12758425593210),
    (-25887640913343), 3480778782954, (-18411948258363),
    (-15642898181262), (-9574246149831), 29824012153980,
    7586829742833, (-10984527367110), 8430502013934,
    25171717230396, 8349147976059, (-47083948651080),
    63014261645016, 48007003234707, 23568273783351,
    (-35361550941222), (-7639349782680), (-11361669807609),
    (-56680538785013), 54319323190275, 40234203066618,
    22214335537053, 7219713342705250761, (-5373956654121),
    (-19818563714994), (-82270514201931), 19516669992801,
    58087621366866, 43924672090269, 4860687000609,
    29965064859081, (-10160895663270), (-32375833953804),
    (-6640823139390), 23988472015662, (-82270514201931),
    19516669992801, 58087621366866, 43924672090269,
    4860687000609, 29965064859081, (-10160895663270),
    (-32375833953804), (-6640823139390), 23988472015662,
    (-82270514201931), 19516669992801, 58087621366866,
    43924672090269, 4860687000609, 29965064859081,
    (-10160895663270), (-32375833953804), (-6640823139390),
    23988472015662]

theorem full_residual_row34_slice :
    (completeResidualFlat.drop 2278).take 67 = fullResidualRow34List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row34_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 34 j = fullResidualRow34 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2278 + j.val]! = fullResidualRow34 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow34List
    2278 67 j (fullResidualRow34 j) complete_residual_actual_toList full_residual_row34_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
