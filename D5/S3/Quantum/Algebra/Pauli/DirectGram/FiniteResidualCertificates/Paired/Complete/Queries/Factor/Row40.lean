/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row40
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Queries/Factor/Row40.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.full_factor_row40_slice
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow40 : Index → Int :=
  ![2872310, 2692752, 2565520,
    (-2762073), (-4106252), (-506713),
    (-223997), (-5089133), (-3741779),
    (-549241), (-110675), (-946338),
    (-3635006), (-225305), (-42898),
    (-544819), (-3896540), (-2205746),
    (-921720), (-8826900), (-3664762),
    (-1537439), (-992129), (-2717498),
    (-1210529), (-252278), (-1823935),
    (-1497525), (-338349), (-201996),
    (-2800307), (-705489), (-136892),
    (-1074456), (-813254), (-175274),
    (-104329), (-4754575), 14925774,
    3383052, 6279169, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow40List : List Int :=
  [2872310, 2692752, 2565520,
    (-2762073), (-4106252), (-506713),
    (-223997), (-5089133), (-3741779),
    (-549241), (-110675), (-946338),
    (-3635006), (-225305), (-42898),
    (-544819), (-3896540), (-2205746),
    (-921720), (-8826900), (-3664762),
    (-1537439), (-992129), (-2717498),
    (-1210529), (-252278), (-1823935),
    (-1497525), (-338349), (-201996),
    (-2800307), (-705489), (-136892),
    (-1074456), (-813254), (-175274),
    (-104329), (-4754575), 14925774,
    3383052, 6279169, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row40_slice :
    (completeFactorFlat.drop 2680).take 67 = fullFactorRow40List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row40_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 40 j = fullFactorRow40 j := by
  change IntegerResidualGenerated.H0.factorNumerators[2680 + j.val]! = fullFactorRow40 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.factorNumerators completeFactorFlat fullFactorRow40List
    2680 67 j (fullFactorRow40 j) complete_factor_actual_toList full_factor_row40_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullFactorRow40 : Index → Int :=
  ![5868668, 1526088, 2034922,
    (-1884070), (-611834), (-714675),
    (-417092), (-2798257), (-678519),
    (-972821), (-343614), (-937850),
    (-944341), (-738543), (-240620),
    (-589864), (-722772), (-1200374),
    (-677720), (-4418518), 872237,
    547026, 399935, (-939599),
    (-1683334), (-607688), (-1651846),
    841177, 339523, 217374,
    (-1531940), (-1354367), (-448852),
    (-1063247), 869100, 322998,
    203689, (-3077614), 4627335,
    2235182, 5385429, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

def fullFactorRow40List : List Int :=
  [5868668, 1526088, 2034922,
    (-1884070), (-611834), (-714675),
    (-417092), (-2798257), (-678519),
    (-972821), (-343614), (-937850),
    (-944341), (-738543), (-240620),
    (-589864), (-722772), (-1200374),
    (-677720), (-4418518), 872237,
    547026, 399935, (-939599),
    (-1683334), (-607688), (-1651846),
    841177, 339523, 217374,
    (-1531940), (-1354367), (-448852),
    (-1063247), 869100, 322998,
    203689, (-3077614), 4627335,
    2235182, 5385429, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row40_slice :
    (completeFactorFlat.drop 2680).take 67 = fullFactorRow40List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_factor_row40_query (j : Index) :
    IntegerResidualGenerated.K0.cnum 40 j = fullFactorRow40 j := by
  change IntegerResidualGenerated.K0.factorNumerators[2680 + j.val]! = fullFactorRow40 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.factorNumerators completeFactorFlat fullFactorRow40List
    2680 67 j (fullFactorRow40 j) complete_factor_actual_toList full_factor_row40_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
