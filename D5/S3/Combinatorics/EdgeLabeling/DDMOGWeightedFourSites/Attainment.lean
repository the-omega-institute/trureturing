/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/Attainment
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/Attainment
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: Thirteen arcs are necessary for four sites and suffice from ornament order thirty. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled

/-! Eventual attainment in the original unshifted join of Definition 1.5 and
Question 1.11 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.Attainment

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments (edgeless_ddm)
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)
open DDMOGWeightedThreeSites.Threshold.CoreData (label label_bijOn)
open private pad pad_attachment from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Threshold
open private coreLabel coreLabel_bounds coreNext from
  D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.Scaled

private def baseLabel (i : Fin 6) : ℤ := (i.val : ℤ) + 1

/-- The vertex with actual label twice the corresponding three-site label. -/
private def dilatedVertex (i : Fin 9) : Fin 30 :=
  ⟨(2 * coreLabel i - 7).toNat, by
    obtain ⟨_, _⟩ := coreLabel_bounds i
    omega⟩

/-- The dilated triangle and hexagon, and the directed square on labels
33, 35, 34, 36. The other vertices have no incident arcs. -/
private def arcs : Finset (Fin 30 × Fin 30) :=
  (univ.image fun i => (dilatedVertex i, dilatedVertex (coreNext i))) ∪
    {(26, 28), (28, 27), (27, 29), (29, 26)}

private def seed : Digraph (Fin 30) := ⟨fun u v => (u, v) ∈ arcs⟩

private def seedWeight (i : Fin 30) : ℤ :=
  (∑ j, if (j, i) ∈ arcs then label 6 j else 0) -
    (∑ j, if (i, j) ∈ arcs then label 6 j else 0)

private theorem seed_weight (i : Fin 30) : weight seed (label 6) i = seedWeight i := by
  unfold weight seedWeight
  simp only [Set.mem_ofPred_eq, seed]
  congr 1 <;> apply sum_congr rfl <;> intro j _ <;> exact ite_cond_congr rfl

private def weights : Fin 30 → ℤ :=
  ![0, 4, 0, -6, 0, 0, 0, 2, 0, 2, 0, 4, 0, 0, 0, -6, 0, 0, 0, -4, 0, 0, 0, -2,
    0, 6, 1, -1, -1, 1]

private theorem seed_weights : ∀ i, seedWeight i = weights i := by
  decide +kernel

private def siteLabelSum : Fin 6 → ℤ := ![69, 30, 0, 26, 0, 32]

private theorem seed_label_sums : ∀ v : Fin 6,
    (∑ i, if weights i = baseLabel v then label 6 i else 0) = siteLabelSum v ∧
    (∑ i, if weights i = -baseLabel v then label 6 i else 0) = siteLabelSum v := by
  decide +kernel

private theorem seed_attaches : UnshiftedAttachment 4 ⊥ baseLabel seed (label 6) := by
  refine (unshiftedAttachment_iff (edgeless_ddm 6)).mpr
    ⟨by simpa using label_bijOn 6 30, asymm_def.mpr (by simp), ⟨?_⟩, ?_, ?_, ?_⟩
  · change ∀ u v : Fin 30, (u, v) ∈ arcs → (v, u) ∈ arcs → False
    decide +kernel
  · simp only [seed_weight, seed_weights]
    decide +kernel
  · intro v
    simp only [seed_weight, seed_weights]
    convert (seed_label_sums v).1.trans (seed_label_sums v).2.symm using 1 <;>
      apply sum_congr rfl <;> intro i _ <;> exact ite_cond_congr rfl
  · simp only [seed_weight, seed_weights]
    decide +kernel

private theorem seed_count : edgeCount seed = 13 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  have harcs : (univ.filter fun p : Fin 30 × Fin 30 => seed.Adj p.1 p.2) = arcs := by
    ext p
    simp [seed]
  rw [harcs]
  decide +kernel

/-- Every four-site unshifted attachment has at least thirteen internal arcs.
At every order at least thirty, thirteen arcs suffice on the same edgeless
six-vertex base with consecutive base and ornament labels. -/
theorem four_sites_eventual_minimum :
    (∀ {V W : Type} [Fintype V] [Fintype W] {G : Digraph V} {g : V → ℤ}
      {H : Digraph W} {h : W → ℤ}, IsDDMLabeling G g →
      UnshiftedAttachment 4 G g H h → 13 ≤ edgeCount H) ∧
    (∀ k : ℕ, 30 ≤ k → ∃ H : Digraph (Fin k),
      IsDDMLabeling (⊥ : Digraph (Fin 6)) (fun i => (i.val : ℤ) + 1) ∧
      UnshiftedAttachment 4 (⊥ : Digraph (Fin 6)) (fun i => (i.val : ℤ) + 1)
        H (fun i => (i.val : ℤ) + 7) ∧ edgeCount H = 13) := by
  refine ⟨fun hg ha => four_sites_thirteen_le hg ha, ?_⟩
  intro k hk
  have hg : IsDDMLabeling (⊥ : Digraph (Fin 6)) baseLabel := edgeless_ddm 6
  obtain ⟨ha, hc⟩ := pad_attachment hg seed_attaches hk
  exact ⟨pad seed (Fin.castLEEmb hk), hg, ha, hc.trans seed_count⟩

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.Attainment
