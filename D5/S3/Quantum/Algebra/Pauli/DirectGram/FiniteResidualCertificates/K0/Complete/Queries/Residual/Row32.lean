/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row32
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row32_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row32.full_residual_row32_query
   digest: Exact full_residual_row32_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow32 : Index → Int :=
  ![(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), (-45253842779079), 8398635458499,
    77646936796704, 12714500241531, 35072817355719,
    (-11672080789446), 44174018753172, 14359568838219,
    31687292521467, (-25369383586635), 18577634800131,
    (-4622781069522), 21478741159788, (-6589111063689),
    (-17544328000221), (-3976657862958), (-23433993478071),
    (-55415624089815), (-9794073436686), (-12708609520959),
    (-11010182378877), (-35624567271612), (-26160782162328),
    42430457789280, 20423744971839, 59595583613148,
    (-14698757272331), 20833942072020, 7219757153782307772,
    36946121762022, 40234203066618, 11881295342631,
    51125504988492, 15540190789464, 2159668620549,
    3099842124093, (-35378003281302), 26652339857124,
    (-14632372572408), (-12337733779137), 39950790653565,
    13854870606654, 24084430018605, 15540190789464,
    2159668620549, 3099842124093, (-35378003281302),
    26652339857124, (-14632372572408), (-12337733779137),
    39950790653565, 13854870606654, 24084430018605,
    15540190789464, 2159668620549, 3099842124093,
    (-35378003281302), 26652339857124, (-14632372572408),
    (-12337733779137), 39950790653565, 13854870606654,
    24084430018605]

def fullResidualRow32List : List Int :=
  [(-5611028577264), (-3236390081100), (-55165346684822),
    (-26563722116382), (-45253842779079), 8398635458499,
    77646936796704, 12714500241531, 35072817355719,
    (-11672080789446), 44174018753172, 14359568838219,
    31687292521467, (-25369383586635), 18577634800131,
    (-4622781069522), 21478741159788, (-6589111063689),
    (-17544328000221), (-3976657862958), (-23433993478071),
    (-55415624089815), (-9794073436686), (-12708609520959),
    (-11010182378877), (-35624567271612), (-26160782162328),
    42430457789280, 20423744971839, 59595583613148,
    (-14698757272331), 20833942072020, 7219757153782307772,
    36946121762022, 40234203066618, 11881295342631,
    51125504988492, 15540190789464, 2159668620549,
    3099842124093, (-35378003281302), 26652339857124,
    (-14632372572408), (-12337733779137), 39950790653565,
    13854870606654, 24084430018605, 15540190789464,
    2159668620549, 3099842124093, (-35378003281302),
    26652339857124, (-14632372572408), (-12337733779137),
    39950790653565, 13854870606654, 24084430018605,
    15540190789464, 2159668620549, 3099842124093,
    (-35378003281302), 26652339857124, (-14632372572408),
    (-12337733779137), 39950790653565, 13854870606654,
    24084430018605]

theorem full_residual_row32_slice :
    (completeResidualFlat.drop 2144).take 67 = fullResidualRow32List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row32_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 32 j = fullResidualRow32 j := by
  change IntegerResidualGenerated.K0.residualNumerators[2144 + j.val]! = fullResidualRow32 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow32List
    2144 67 j (fullResidualRow32 j) complete_residual_actual_toList full_residual_row32_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
