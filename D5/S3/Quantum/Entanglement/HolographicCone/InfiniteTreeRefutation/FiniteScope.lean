/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/FiniteScope
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/FiniteScope
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Two fixed party counts -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.Primitive
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.SevenParty.Resolution

/-! Two fixed party counts -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

public section

/-- The unweakened tree-topology assertion at one fixed party number. -/
def TreeTopologyConjecture (N : ℕ) : Prop :=
  ∀ S : Finset (Fin (N + 1)) → ℝ,
    IsNowhereZero N S → IsExtremeRayHEC N S →
    ∃ G : GraphModel N, IsTreeModel G ∧ ∀ X, entropy G X = S X

/-- The second published open ray independently refutes the six-party assertion. -/
theorem six_refutation : ¬ TreeTopologyConjecture 6 := by
  obtain ⟨S, hz, he, hn⟩ := Ray207.resolution
  intro h
  exact hn (h S hz he)

/-- Splitting a repeated boundary color refutes the seven-party assertion. -/
theorem seven_refutation : ¬ TreeTopologyConjecture 7 := by
  obtain ⟨S, hz, he, hn⟩ := SevenParty.resolution
  intro h
  exact hn (h S hz he)

end
end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
