/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row27
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row27_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row27.full_residual_row27_query
   digest: Exact full_residual_row27_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow27 : Index → Int :=
  ![(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 3423479418601, (-11807884495638),
    (-14120471644587), (-14978397270177), (-61164289285011),
    22184394914484, (-12857769669690), (-12758425593210),
    (-25887640913343), 3480778782954, (-18411948258363),
    (-15642898181262), (-9574246149831), 29824012153980,
    7586829742833, (-10984527367110), 8430502013934,
    25171717230396, 8349147976059, (-49366930395332),
    31908266985969, 20817410538375, (-404043668721),
    7219714701683122551, 6880127959914, (-11063498766771),
    (-67406764932639), 33737287954986, 42430457789280,
    15900232297554, (-35361550941222), 14270329285641,
    (-3673297441044), (-66069177535152), 5785217669322,
    40465079604810, 21028692612645, (-32599083550572),
    (-9500726839923), (-43446503916090), (-7170198555069),
    61666207513713, 7760977887366, (-66069177535152),
    5785217669322, 40465079604810, 21028692612645,
    (-32599083550572), (-9500726839923), (-43446503916090),
    (-7170198555069), 61666207513713, 7760977887366,
    (-66069177535152), 5785217669322, 40465079604810,
    21028692612645, (-32599083550572), (-9500726839923),
    (-43446503916090), (-7170198555069), 61666207513713,
    7760977887366]

def fullResidualRow27List : List Int :=
  [(-5611028577264), (-22615558659144), (-42170082796908),
    (-5260870475388), 3423479418601, (-11807884495638),
    (-14120471644587), (-14978397270177), (-61164289285011),
    22184394914484, (-12857769669690), (-12758425593210),
    (-25887640913343), 3480778782954, (-18411948258363),
    (-15642898181262), (-9574246149831), 29824012153980,
    7586829742833, (-10984527367110), 8430502013934,
    25171717230396, 8349147976059, (-49366930395332),
    31908266985969, 20817410538375, (-404043668721),
    7219714701683122551, 6880127959914, (-11063498766771),
    (-67406764932639), 33737287954986, 42430457789280,
    15900232297554, (-35361550941222), 14270329285641,
    (-3673297441044), (-66069177535152), 5785217669322,
    40465079604810, 21028692612645, (-32599083550572),
    (-9500726839923), (-43446503916090), (-7170198555069),
    61666207513713, 7760977887366, (-66069177535152),
    5785217669322, 40465079604810, 21028692612645,
    (-32599083550572), (-9500726839923), (-43446503916090),
    (-7170198555069), 61666207513713, 7760977887366,
    (-66069177535152), 5785217669322, 40465079604810,
    21028692612645, (-32599083550572), (-9500726839923),
    (-43446503916090), (-7170198555069), 61666207513713,
    7760977887366]

theorem full_residual_row27_slice :
    (completeResidualFlat.drop 1809).take 67 = fullResidualRow27List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row27_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 27 j = fullResidualRow27 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1809 + j.val]! = fullResidualRow27 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow27List
    1809 67 j (fullResidualRow27 j) complete_residual_actual_toList full_residual_row27_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
