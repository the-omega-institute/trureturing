import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow46 : Index → Int :=
  ![2872310, (-3918744), (-3733585),
    (-3565138), (-3261693), (-3816642),
    (-1687177), (-1101503), (-2586829),
    (-1935670), (-390047), (-231291),
    (-2411563), (-1208489), (-230094),
    (-136056), 2902607, (-1512156),
    (-631888), (-407427), (-1655627),
    (-694568), (-448214), 3699287,
    (-708474), (-147648), (-87714),
    (-1063071), (-240189), (-143394),
    (-1402402), (-5482254), (-1063770),
    (-629587), (-8719256), (-1879185),
    (-1118553), (-4754575), (-7265440),
    (-1646773), (-983337), (-11986869),
    (-3070297), (-1850205), 4353938,
    2315461, 6027698, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row46_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 46 j = fullFactorRow46 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, complete_factor_actual_toList]
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
