/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/Primitive
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/Primitive
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Primitive coordinates of ray 207 -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.Resolution
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.RayWitness
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Scaling

/-! Primitive coordinates of ray 207 -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

public section

/-- Primitive published ER207 coordinates; the integral graph has twice these values. -/
noncomputable def primitive (X : Finset (Fin 7)) : ℝ := (2 : ℝ)⁻¹ * ray X

theorem primitive_extreme : IsExtremeRayHEC 6 primitive :=
  extreme_scale ray_extreme (2 : ℝ)⁻¹ (by norm_num)

theorem primitive_nowhere_zero : IsNowhereZero 6 primitive := by
  intro X hne hproper
  exact mul_pos (by norm_num) (ray_nowhere_zero X hne hproper)

/-- The primitive coordinates also have no finite tree. No normalization assumption
on a putative real-capacity tree is needed. -/
theorem primitive_no_tree (G : GraphModel 6) (h : ∀ X, entropy G X = primitive X) :
    ¬ IsTreeModel G := by
  intro ht
  apply no_tree (scaleGraph G 2 (by norm_num)) ?_ (tree_scale G 2 (by norm_num) ht)
  intro X
  rw [entropy_scale, h]
  norm_num [primitive, ← mul_assoc]

theorem primitive_resolution : IsNowhereZero 6 primitive ∧ IsExtremeRayHEC 6 primitive ∧
    ¬ ∃ G : GraphModel 6, IsTreeModel G ∧ ∀ X, entropy G X = primitive X := by
  refine ⟨primitive_nowhere_zero, primitive_extreme, ?_⟩
  rintro ⟨G, ht, h⟩
  exact primitive_no_tree G h ht

end
end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

/-- The positive support is unchanged by doubling every capacity. -/
public theorem primitive_no_forest (G : GraphModel 6) (h : ∀ X, entropy G X = primitive X) :
    ¬ (support G).IsAcyclic := by
  intro ha
  refine no_forest (scaleGraph G 2 (by norm_num)) ?_ (ha.anti ?_)
  · intro X
    rw [entropy_scale, h]
    norm_num [primitive, ← mul_assoc]
  · intro u v huv
    change 0 < 2 * G.w u v at huv
    change 0 < G.w u v
    linarith

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
