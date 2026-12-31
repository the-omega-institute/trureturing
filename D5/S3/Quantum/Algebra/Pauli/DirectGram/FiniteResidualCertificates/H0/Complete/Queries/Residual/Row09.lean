/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row09
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row09_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row09.full_residual_row09_query
   digest: Exact full_residual_row09_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow09 : Index → Int :=
  ![(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, 10905733489053, 18304655977850,
    30623806255185, 23566976648787, (-13306155683238),
    1917209170146309897, 17300939903918, 11273781438590,
    (-2764622839719), 21763382441900, 297045371337,
    (-5730113093991), (-265285488611), (-1649868932634),
    5277406726020, (-4106019147516), (-33616955407035),
    (-3614252249244), 19712013055020, (-265285488611),
    (-1649868932634), 5277406726020, (-4106019147516),
    (-33616955407035), (-3614252249244), 19712013055020,
    (-265285488611), (-1649868932634), 5277406726020,
    (-4106019147516), (-33616955407035), (-3614252249244),
    19712013055020, (-265285488611), (-1649868932634),
    5277406726020, (-4106019147516), (-33616955407035),
    (-3614252249244), 19712013055020, 2355481472058,
    2355481472058, 2355481472058, (-265285488611),
    (-1649868932634), 5277406726020, (-4106019147516),
    (-33616955407035), (-3614252249244), 19712013055020,
    2355481472058, 2355481472058, 2355481472058,
    (-265285488611), (-1649868932634), 5277406726020,
    (-4106019147516), (-33616955407035), (-3614252249244),
    19712013055020, 2355481472058, 2355481472058,
    2355481472058]

def fullResidualRow09List : List Int :=
  [(-12811129236750), 18031146510102, (-6515992781610),
    15709934360094, 10905733489053, 18304655977850,
    30623806255185, 23566976648787, (-13306155683238),
    1917209170146309897, 17300939903918, 11273781438590,
    (-2764622839719), 21763382441900, 297045371337,
    (-5730113093991), (-265285488611), (-1649868932634),
    5277406726020, (-4106019147516), (-33616955407035),
    (-3614252249244), 19712013055020, (-265285488611),
    (-1649868932634), 5277406726020, (-4106019147516),
    (-33616955407035), (-3614252249244), 19712013055020,
    (-265285488611), (-1649868932634), 5277406726020,
    (-4106019147516), (-33616955407035), (-3614252249244),
    19712013055020, (-265285488611), (-1649868932634),
    5277406726020, (-4106019147516), (-33616955407035),
    (-3614252249244), 19712013055020, 2355481472058,
    2355481472058, 2355481472058, (-265285488611),
    (-1649868932634), 5277406726020, (-4106019147516),
    (-33616955407035), (-3614252249244), 19712013055020,
    2355481472058, 2355481472058, 2355481472058,
    (-265285488611), (-1649868932634), 5277406726020,
    (-4106019147516), (-33616955407035), (-3614252249244),
    19712013055020, 2355481472058, 2355481472058,
    2355481472058]

theorem full_residual_row09_slice :
    (completeResidualFlat.drop 603).take 67 = fullResidualRow09List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row09_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 9 j = fullResidualRow09 j := by
  change IntegerResidualGenerated.H0.residualNumerators[603 + j.val]! = fullResidualRow09 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow09List
    603 67 j (fullResidualRow09 j) complete_residual_actual_toList full_residual_row09_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
