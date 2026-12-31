import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow50 : Index → Int :=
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
    (-104329), 1071646, 5616824,
    1273100, 3327094, 14260,
    3652, 2201, 50895,
    27067, 18598, (-4706378),
    13997355, 2752436, 5021404,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row50_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 50 j = fullFactorRow50 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, complete_factor_actual_toList]
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
