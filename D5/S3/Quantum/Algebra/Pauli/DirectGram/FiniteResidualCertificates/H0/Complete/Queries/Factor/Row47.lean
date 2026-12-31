import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.FactorAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullFactorRow47 : Index → Int :=
  ![(-9704923), 1073181, 1022473,
    976343, 893242, (-3002377),
    (-1327225), (-866502), 1325421,
    (-1743726), (-351370), (-208356),
    1422249, (-1246521), (-237335),
    (-140338), (-354995), (-3106343),
    (-1298054), (-836956), (-3401068),
    (-1426814), (-920741), 853559,
    (-1117854), (-232965), (-138397),
    (-1677350), (-378979), (-226252),
    1162658, (-729127), (-141479),
    (-83733), (-1159640), (-249927),
    (-148765), (-2960349), 134896,
    30575, 18257, 222557,
    57005, 34352, 794339,
    422436, 290258, 14893323,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0, 0, 0,
    0]

theorem full_factor_row47_query (j : Index) :
    IntegerResidualGenerated.H0.cnum 47 j = fullFactorRow47 j := by
  unfold IntegerResidualBlock.cnum
  rw [← Array.getElem!_toList, complete_factor_actual_toList]
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
