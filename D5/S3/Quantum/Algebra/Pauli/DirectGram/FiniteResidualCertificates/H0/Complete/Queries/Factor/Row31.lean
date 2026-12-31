import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow31 : Index → Int :=
  ![2872310, (-2507452), 2817321,
    2690212, (-4106252), (-3853556),
    2821779, 1842248, (-3741779),
    (-848521), 601783, 356846,
    (-3635006), (-392567), 380422,
    224946, 3007275, 12124849,
    (-2887457), (-1861766), 2125928,
    891868, 575534, 1284760,
    4884567, (-541468), (-321670),
    541713, 122394, 73070,
    (-4530019), 14712436, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row31_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 31 j = fullFactorRow31 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, complete_factor_actual_toList]
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
