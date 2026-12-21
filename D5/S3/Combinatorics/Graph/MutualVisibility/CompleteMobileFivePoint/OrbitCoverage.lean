/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/OrbitCoverage
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/Classification.classifyGeometricSegmentGraph; instance=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/OrbitCoverage.checkedCoverage
   digest: Kernel-checked coverage of the necessary orientation tables by the three representatives. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.OrbitData

namespace VisibilityGeometry.FiveOrderTypes

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem relabel_injective : ∀ i : Fin 120, Function.Injective (relabel i) := by
  intro i
  fin_cases i <;> decide +kernel


def Matches (table : Table) (r : Representative) (p : Fin 120) (reverse : Bool) : Prop :=
  ∀ t : Slot, table t = acted r (relabel p) reverse t

instance (table : Table) (r : Representative) (p : Fin 120) (reverse : Bool) :
    Decidable (Matches table r p reverse) := by unfold Matches; infer_instance

private def joinCode (hi : Fin 64) (lo : Fin 16) : Code :=
  ⟨16 * hi.val + lo.val, by omega⟩

private theorem forall_code (P : Code → Prop)
    (h : ∀ hi lo, P (joinCode hi lo)) : ∀ n, P n := by
  intro n
  have he : joinCode ⟨n.val / 16, by omega⟩ ⟨n.val % 16, by omega⟩ = n := by
    apply Fin.ext
    simp only [joinCode]
    omega
  rw [← he]
  exact h _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checkedCoverage : ∀ n : Code, Necessary (decode n) →
    Matches (decode n) (witnessRep n) (witnessPerm n) (witnessFlip n) := by
  apply forall_code
  intro hi
  fin_cases hi <;> decide +kernel


theorem classifyTable (table : Table) (h : Necessary table) :
    ∃ (r : Representative) (p : Fin 120) (reverse : Bool),
      Matches table r p reverse := by
  have hc := checkedCoverage (encode table)
  rw [decode_encode] at hc
  exact ⟨_, _, _, hc h⟩

end VisibilityGeometry.FiveOrderTypes
