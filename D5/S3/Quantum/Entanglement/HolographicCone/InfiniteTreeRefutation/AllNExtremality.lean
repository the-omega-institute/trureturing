/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/AllNExtremality
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/AllNExtremality
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Exact SAC rigidity and holographic extreme rays in every dimension. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.ColorProfiles
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.TripleExtremality
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Coarsening
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.RayWitness
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.SevenParty.RayWitness
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.SevenParty.Resolution

/-! Exact SAC rigidity and holographic extreme rays in every dimension. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine.maxLineLength 140
set_option linter.privateModule false

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

/-- Rigidity against every pure subadditive decomposition. -/
def FullRigid {N : ℕ} (S : Finset (Fin (N + 1)) → ℝ) : Prop :=
  ∀ f g, FullSAC f → FullSAC g → (∀ X, S X = f X + g X) →
    ∃ c ≥ 0, ∃ d ≥ 0, (∀ X, f X = c * S X) ∧ (∀ X, g X = d * S X)

/-- The distinguished-color coordinates preserve the complete SAC cone. -/
theorem fullRigid_coarseRigid {N : ℕ} {S : Finset (Fin (N + 1)) → ℝ}
    (h : FullRigid S) : CoarseRigid (coarseProfile S) := by
  intro f g hf hg he
  have hsum : ∀ X, S X = uncoarseProfile f X + uncoarseProfile g X := by
    intro X
    obtain ⟨A, b, rfl⟩ := oldCoalition_surjective X
    change coarseProfile S A b =
      coarseProfile (uncoarseProfile f) A b + coarseProfile (uncoarseProfile g) A b
    simpa only [coarseProfile_uncoarse] using he A b
  obtain ⟨c, hc, d, hd, hfc, hgc⟩ :=
    h _ _ (uncoarseProfile_sac hf) (uncoarseProfile_sac hg) hsum
  refine ⟨c, hc, d, hd, ?_, ?_⟩
  · intro A b
    have hx := hfc (oldCoalition N A b)
    change coarseProfile (uncoarseProfile f) A b = c * coarseProfile S A b at hx
    simpa only [coarseProfile_uncoarse] using hx
  · intro A b
    have hx := hgc (oldCoalition N A b)
    change coarseProfile (uncoarseProfile g) A b = d * coarseProfile S A b at hx
    simpa only [coarseProfile_uncoarse] using hx

/-- The same rigidity statement in the original coalition coordinates. -/
theorem coarseRigid_fullRigid {N : ℕ} {S : Finset (Fin (N + 1)) → ℝ}
    (h : CoarseRigid (coarseProfile S)) : FullRigid S := by
  intro S₁ S₂ hf hg hsum
  obtain ⟨c, hc, d, hd, hfc, hgc⟩ := h _ _
    (coarseProfile_sac hf) (coarseProfile_sac hg)
    (fun A b => hsum (oldCoalition N A b))
  refine ⟨c, hc, d, hd, ?_, ?_⟩
  · intro X
    obtain ⟨A, b, rfl⟩ := oldCoalition_surjective X
    exact hfc A b
  · intro X
    obtain ⟨A, b, rfl⟩ := oldCoalition_surjective X
    exact hgc A b

theorem coarseRigid_iff_fullRigid {N : ℕ} (S : Finset (Fin (N + 1)) → ℝ) :
    CoarseRigid (coarseProfile S) ↔ FullRigid S :=
  ⟨coarseRigid_fullRigid, fullRigid_coarseRigid⟩

/-- SAC rigidity implies extremality against all finite graph entropy vectors. -/
theorem coarseRigid_extreme {N : ℕ} (G : GraphModel N)
    (h : CoarseRigid (coarseProfile (entropy G))) : IsExtremeRayHEC N (entropy G) := by
  refine ⟨⟨G, fun _ => rfl⟩, ?_⟩
  intro S₁ S₂ h₁ h₂ hsum
  obtain ⟨G₁, hG₁⟩ := h₁
  obtain ⟨G₂, hG₂⟩ := h₂
  have hf : FullSAC S₁ := by
    have he : entropy G₁ = S₁ := funext hG₁
    exact he ▸ entropy_fullSAC G₁
  have hg : FullSAC S₂ := by
    have he : entropy G₂ = S₂ := funext hG₂
    exact he ▸ entropy_fullSAC G₂
  exact coarseRigid_fullRigid h _ _ hf hg hsum

noncomputable abbrev six_seed : GraphModel 6 :=
  D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.rayGraph

noncomputable abbrev seven_seed : GraphModel 7 := SevenParty.rayGraph

private theorem six_ray_rigid : FullRigid
    D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray := by
  intro f g hf hg he
  exact D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray_SAC_decomposition
    f g ⟨hf.nonneg, hf.empty, hf.pure, hf.subadd⟩
    ⟨hg.nonneg, hg.empty, hg.pure, hg.subadd⟩ he

private theorem seven_ray_rigid : FullRigid SevenParty.ray := by
  intro f g hf hg he
  exact SevenParty.ray_SAC_decomposition f g
    ⟨hf.nonneg, hf.empty, hf.pure, hf.subadd⟩
    ⟨hg.nonneg, hg.empty, hg.pure, hg.subadd⟩ he

theorem six_seed_rigid : CoarseRigid (coarseProfile (entropy six_seed)) := by
  have he : entropy six_seed =
      D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray :=
    funext D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray_graph_entropy
  rw [he]
  exact fullRigid_coarseRigid six_ray_rigid

theorem seven_seed_rigid : CoarseRigid (coarseProfile (entropy seven_seed)) := by
  have he : entropy seven_seed = SevenParty.ray := funext SevenParty.ray_graph_entropy
  rw [he]
  exact fullRigid_coarseRigid seven_ray_rigid

theorem six_seed_positive : IsNowhereZero 6 (entropy six_seed) := by
  intro X hn hp
  rw [D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray_graph_entropy]
  exact D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray_nowhere_zero X hn hp

theorem seven_seed_positive : IsNowhereZero 7 (entropy seven_seed) := by
  intro X hn hp
  rw [SevenParty.ray_graph_entropy]
  exact SevenParty.ray_nowhere_zero X hn hp

theorem six_seed_unique (v : Fin six_seed.numVerts) :
    six_seed.label v = some (Fin.last 6) ↔ v = 10 := by
  have h : ∀ v : Fin 11, six_seed.label v = some (Fin.last 6) ↔ v = 10 :=
    by decide +kernel
  exact h v

theorem seven_seed_unique (v : Fin seven_seed.numVerts) :
    seven_seed.label v = some (Fin.last 7) ↔ v = 11 := by
  have h : ∀ v : Fin 12, seven_seed.label v = some (Fin.last 7) ↔ v = 11 :=
    by decide +kernel
  exact h v

theorem six_seed_no_tree :
    ¬ ∃ G : GraphModel 6, IsTreeModel G ∧ ∀ X, entropy G X = entropy six_seed X := by
  rintro ⟨G, ⟨T, ht, hs⟩, hG⟩
  apply D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray_no_forest
    (G := G) (fun X => (hG X).trans
      (D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray_graph_entropy X))
  exact ht.isAcyclic.anti hs

theorem seven_seed_no_tree :
    ¬ ∃ G : GraphModel 7, IsTreeModel G ∧ ∀ X, entropy G X = entropy seven_seed X := by
  apply no_tree_of_coarsening SevenParty.mergeE SevenParty.mergeE_surjective
    (entropy seven_seed)
    D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray
  · intro X
    rw [SevenParty.ray_graph_entropy, SevenParty.coarse_ray]
  · rintro ⟨G, ⟨T, ht, hs⟩, hG⟩
    exact D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation.ray_no_forest
      hG (ht.isAcyclic.anti hs)

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
