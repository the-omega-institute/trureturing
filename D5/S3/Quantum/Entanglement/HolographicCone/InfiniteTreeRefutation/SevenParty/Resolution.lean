/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/SevenParty/Resolution
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/SevenParty/Resolution
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: A strictly positive seven-party extreme ray has no finite tree realization. -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.SevenParty.RayWitness
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Coarsening
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.RayWitness

/-! A strictly positive seven-party extreme ray has no finite tree realization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine.maxLineLength 140
set_option linter.privateModule false
set_option maxRecDepth 10000

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.SevenParty
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

private def mergeE (p : Fin 8) : Fin 7 := if h : p.val < 7 then ⟨p.val, h⟩ else 4

private theorem mergeE_surjective : Function.Surjective mergeE := by
  intro p
  refine ⟨⟨p.val, by omega⟩, ?_⟩
  simp [mergeE, p.isLt]

private def coarseMask (x : Fin 128) : Fin 256 :=
  Fin.ofNat 256 (x.val + if x.val.testBit 4 then 128 else 0)

set_option maxHeartbeats 8000000 in
-- Check the color merge on all 128 six-party coalition masks.
private theorem pullback_mask (x : Fin 128) :
    pullbackCoalition mergeE
      (D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.coalition x) =
      coalition (coarseMask x) := by
  have h : ∀ y : Fin 128,
      pullbackCoalition mergeE
        (D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.coalition y) =
        coalition (coarseMask y) := by decide +kernel
  exact h x

set_option maxHeartbeats 8000000 in
-- Check the color merge on all 128 six-party coalition masks.
private theorem coarse_ray : ∀ X : Finset (Fin 7),
    ray (pullbackCoalition mergeE X) =
      D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray X := by
  intro X
  obtain ⟨x, rfl⟩ :=
    D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.coalition_surjective X
  rw [pullback_mask, ray_coalition,
    D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray_coalition]
  have h : ∀ y : Fin 128, rayNat (coarseMask y) =
      D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.rayNat y :=
    by decide +kernel
  exact_mod_cast h x

public section

/-- Splitting the two occurrences of E gives a strictly positive seven-party
extreme ray. Every finite tree for it would coarse-grain to a forbidden tree
for the published six-party ray ER111. -/
theorem resolution : ∃ S : Finset (Fin 8) → ℝ,
    IsNowhereZero 7 S ∧ IsExtremeRayHEC 7 S ∧
    ¬ ∃ G : GraphModel 7, IsTreeModel G ∧ ∀ X, entropy G X = S X := by
  refine ⟨ray, ray_nowhere_zero, ray_extreme, ?_⟩
  apply no_tree_of_coarsening mergeE mergeE_surjective ray
    D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray coarse_ray
  rintro ⟨G, ht, hG⟩
  obtain ⟨T, hT, hsub⟩ := ht
  exact D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray_no_forest
    hG (hT.isAcyclic.anti hsub)

end
end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.SevenParty
