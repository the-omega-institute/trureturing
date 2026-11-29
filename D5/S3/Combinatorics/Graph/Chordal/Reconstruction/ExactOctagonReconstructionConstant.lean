/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/ExactOctagonReconstructionConstant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact regular octagon reconstruction and strict finite-graph unattainability. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.BinaryFlow
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Gap
import D5.S3.Combinatorics.Graph.Chordal.ChordalScalarFit
import D5.S3.Combinatorics.Graph.Chordal.ChordalResidualExtension

/-! # Exact chordal reconstruction in the regular octagon plane -/

compile_only_with_mathlib

namespace OctagonReconstruction

open SimpleGraph
open SimpleGraph.ChordalResidualExtension (Skew holonomy residual)

/-- Every finite chordal graph admits regular-octagon potentials with
edge residual at most the norm of the four-facet frame synthesis. -/
theorem octagon_chordal_reconstruction_le_lambda {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal)
    (g : V → V → OctagonPlane) (hg : Skew g)
    (ht : ∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → ‖holonomy g x y z‖ ≤ 1) :
    ∃ u : V → OctagonPlane, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ lambda := by
  classical
  have scalar (j : Fin 4) :
      ∃ f : V → ℝ, ∀ x y, G.Adj x y →
        |facet j (g x y) + f x - f y| ≤ 1 := by
    obtain ⟨f, hf⟩ := CirclePowerPath.exists_scalar_fit hG
      (fun x y => facet j (g x y)) (fun x y _ => by rw [hg x y, map_neg])
      zero_le_one (fun x y z hxy hyz hxz => by
        simpa only [holonomy, map_add, map_sub, facet_apply, dot_add, dot_sub] using
          (norm_le_iff.mp (ht x y z hxy hyz hxz) j))
    exact ⟨f, fun x y hxy => by
      convert hf x y hxy using 2; ring⟩
  choose f hf using scalar
  let u (v : V) := synthesize (fun j => f j v)
  refine ⟨u, fun x y hxy => ?_⟩
  let r (j : Fin 4) := facet j (g x y) + f j x - f j y
  have hrep : synthesize r = g x y + u x - u y := by
    rw [← synthesize_facets (g x y)]
    simp only [synthesize, r, u, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, smul_add, smul_sub]
  rw [← hrep]
  exact norm_synthesize_le (fun j => hf j x y hxy)

/-- A finite obstruction to a uniform octagon residual cap. -/
def OctagonObstruction (θ : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (g : V → V → OctagonPlane),
    G.IsChordal ∧ Skew g ∧
      (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → ‖holonomy g x y z‖ ≤ 1) ∧
      ∀ u : V → OctagonPlane, ∃ x y, G.Adj x y ∧ θ < ‖residual g u x y‖

/-- The supremum of strict finite obstruction thresholds, with zero included. -/
noncomputable def octagonReconstructionCoefficient : ℝ :=
  sSup {θ | θ = 0 ∨ OctagonObstruction θ}

private theorem obstruction_le_lambda {θ : ℝ} (h : OctagonObstruction θ) : θ ≤ lambda := by
  obtain ⟨V, fin, G, g, hG, hg, ht, hw⟩ := h
  let _ := fin
  obtain ⟨u, hu⟩ := octagon_chordal_reconstruction_le_lambda hG g hg ht
  obtain ⟨a, b, hab, he⟩ := hw u
  have h := hu a b hab
  rw [ChordalResidualExtension.residual, sub_sub_eq_add_sub] at he
  exact (he.trans_le h).le

/-- Every threshold strictly below the octagon constant has a finite
unit-curl chordal witness. -/
theorem octagon_chordal_reconstruction_gt_sub_eps {ε : ℝ} (hε : 0 < ε) :
    OctagonObstruction (lambda - ε) := by
  have hR : max 0 (lambda - ε) < lambda := max_lt_iff.mpr ⟨lambda_pos, sub_lt_self _ hε⟩
  obtain ⟨V, fin, G, g, hG, hg, ht, hw⟩ := BinaryTree.exists_chordal_above (le_max_left _ _) hR
  refine ⟨V, fin, G, g, hG, hg, ht, fun u => ?_⟩
  obtain ⟨a, b, hab, he⟩ := hw u
  exact ⟨a, b, hab, (le_max_right _ _).trans_lt he⟩

/-- The universal finite-chordal reconstruction coefficient of the
regular octagon is exactly (1 + √2)/2. -/
theorem octagon_chordal_reconstruction_sup_eq_lambda :
    octagonReconstructionCoefficient = lambda := by
  let T : Set ℝ := {θ | θ = 0 ∨ OctagonObstruction θ}
  have upper : ∀ θ ∈ T, θ ≤ lambda := by
    intro θ h
    rcases h with rfl | h
    · exact lambda_pos.le
    · exact obstruction_le_lambda h
  have bdd : BddAbove T := ⟨lambda, upper⟩
  change sSup T = lambda
  have hnon : T.Nonempty := ⟨0, Or.inl rfl⟩
  apply le_antisymm (csSup_le hnon upper)
  by_contra! h
  let ε := (lambda - sSup T) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hmem : lambda - ε ∈ T := Or.inr (octagon_chordal_reconstruction_gt_sub_eps hε)
  have hle := le_csSup bdd hmem
  dsimp [ε] at hle
  linarith

/-- Every positive-mass pinned octagon flow misses the universal bound by
the explicit Pell and Hadamard deficit for its number of fresh vertices. -/
theorem octagon_pinned_flow_ratio_le_sub_gap {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsChordal) (S : Finset V) (hS : G.IsClique (S : Set V))
    (g : V → V → OctagonPlane) (hg : Skew g)
    (ht : ∀ u v z, G.Adj u v → G.Adj v z → G.Adj u z → ‖holonomy g u v z‖ ≤ 1)
    (hold : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ‖g u v‖ ≤ 1)
    (φ : V → V → PinnedFlow.Dual OctagonPlane) (hφrev : Skew φ)
    (hφsupp : PinnedFlow.Supported G φ) (hφbal : ∀ v ∉ S, PinnedFlow.divergence φ v = 0)
    (hφmass : 0 < PinnedFlow.mass φ) :
    PinnedFlow.pairing φ g / PinnedFlow.mass φ ≤
      lambda - incidenceGap (2 * (Fintype.card V - S.card)) := by
  apply (div_le_iff₀ hφmass).2
  exact pinned_flow_pairing_le G hG S hS g (fun u v _ => hg u v) ht hold φ hφrev hφsupp hφbal

/-- An explicit residual cap below the universal constant applies to every
unit-curl skew gain on a fixed finite chordal graph. -/
theorem octagon_finite_chordal_strict_lt_lambda {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.IsChordal) :
    let η := lambda - incidenceGap (2 * Fintype.card V) / 2
    η < lambda ∧ ∀ g : V → V → OctagonPlane, Skew g →
      (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → ‖holonomy g x y z‖ ≤ 1) →
      ∃ u : V → OctagonPlane, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ η := by
  refine ⟨sub_lt_self _ (div_pos (incidenceGap_pos _) (by norm_num)), ?_⟩
  intro g hg ht
  obtain ⟨u, _, hu⟩ := exists_pinned_octagon_strict_fit G hG (∅ : Finset V)
    (by simp) g (fun x y _ => hg x y) ht (by simp)
  exact ⟨u, by simpa using hu⟩

end OctagonReconstruction
