/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Scaling
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Scaling
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Positive scaling of graph entropies -/

module

import Mathlib.Tactic.Ring

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.CutTheory

/-! Positive scaling of graph entropies -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
open scoped BigOperators

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

/-- Positive scalar multiplication of every edge capacity. -/
noncomputable abbrev scaleGraph {N : ℕ} (G : GraphModel N) (c : ℝ) (hc : 0 ≤ c) :
    GraphModel N where
  numVerts := G.numVerts
  w u v := c * G.w u v
  nonneg u v := mul_nonneg hc (G.nonneg u v)
  symm u v := by rw [G.symm]
  diag u := by simp [G.diag]
  label := G.label
  appears := G.appears

theorem cutCost_scale {N : ℕ} (G : GraphModel N) (c : ℝ) (hc : 0 ≤ c)
    (A : Finset (Fin G.numVerts)) : cutCost (scaleGraph G c hc) A = c * cutCost G A := by
  simp only [cutCost]
  simp_rw [← Finset.mul_sum]

theorem entropy_scale {N : ℕ} (G : GraphModel N) (c : ℝ) (hc : 0 ≤ c)
    (X : Finset (Fin (N + 1))) : entropy (scaleGraph G c hc) X = c * entropy G X := by
  obtain ⟨A, hA, hvalA⟩ := exists_min (G := G) X
  obtain ⟨B, hB, hvalB⟩ := exists_min (G := scaleGraph G c hc) X
  have hA' : cutFeasible (scaleGraph G c hc) X A := hA
  have hB' : cutFeasible G X B := hB
  apply le_antisymm
  · calc
      entropy (scaleGraph G c hc) X ≤ cutCost (scaleGraph G c hc) A := entropy_le hA'
      _ = c * entropy G X := by rw [cutCost_scale G c hc A, hvalA]
  · calc
      c * entropy G X ≤ c * cutCost G B := mul_le_mul_of_nonneg_left (entropy_le hB') hc
      _ = entropy (scaleGraph G c hc) X := by rw [← cutCost_scale G c hc B, hvalB]

theorem tree_scale {N : ℕ} (G : GraphModel N) (c : ℝ) (hc : 0 ≤ c)
    (ht : IsTreeModel G) : IsTreeModel (scaleGraph G c hc) := by
  obtain ⟨T, ht, hs⟩ := ht
  refine ⟨T, ht, ?_⟩
  intro u v h
  apply hs
  change 0 < c * G.w u v at h
  change 0 < G.w u v
  by_contra hn
  have hz : G.w u v = 0 := le_antisymm (le_of_not_gt hn) (G.nonneg u v)
  simp [hz] at h

theorem holographic_scale {N : ℕ} {S : Finset (Fin (N + 1)) → ℝ}
    (hS : IsHolographicVector N S) (c : ℝ) (hc : 0 ≤ c) :
    IsHolographicVector N (fun X => c * S X) := by
  obtain ⟨G, hG⟩ := hS
  exact ⟨scaleGraph G c hc, fun X => by rw [entropy_scale, hG]⟩

/-- Exact extremality is invariant under positive scaling. -/
theorem extreme_scale {N : ℕ} {S : Finset (Fin (N + 1)) → ℝ}
    (hS : IsExtremeRayHEC N S) (c : ℝ) (hc : 0 < c) :
    IsExtremeRayHEC N (fun X => c * S X) := by
  refine ⟨holographic_scale hS.1 c hc.le, ?_⟩
  intro U V hU hV hsum
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hsum' : ∀ X, S X = c⁻¹ * U X + c⁻¹ * V X := by
    intro X
    rw [← mul_add, ← hsum]
    simp [ne_of_gt hc]
  obtain ⟨a, ha, b, hb, hUa, hVb⟩ := hS.2 _ _
    (holographic_scale hU c⁻¹ hci) (holographic_scale hV c⁻¹ hci) hsum'
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · intro X
    calc
      U X = c * (c⁻¹ * U X) := by simp [ne_of_gt hc]
      _ = c * (a * S X) := by rw [hUa]
      _ = a * (c * S X) := by ring
  · intro X
    calc
      V X = c * (c⁻¹ * V X) := by simp [ne_of_gt hc]
      _ = c * (b * S X) := by rw [hVb]
      _ = b * (c * S X) := by ring

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
