/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9OppositePureTwoStep
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common midpoint of opposite-colour fibres loses the overlap of the transported banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

/-! Transport two chosen banks to the same opposite-parity fibre. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement

open Finset
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open Q9FibreTransverseDegree (parityBank)
open Q9InactiveContactFibre (restrictToFibre sameFibre)
open Q9IsotropicHuang (parity)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

open Classical in
/-- Vertices in the intersection of the transported banks are adjacent to
both components, and separation forbids either component there. -/
theorem opposite_midpoint_bank_capacity {C D : Finset (Q 9)} (e : Fin 5 ↪ Fin 9)
    (b : Bool) (z : Q 9) (i j : Fin 9)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y) :
    let A := univ.map e
    (parityBank C A (flip z i) b).card + (parityBank D A (flip z j) b).card +
      (parityBank (C ∪ D) A z (!b)).card ≤ 32 := by
  intro A
  let F := parityBank univ A z (!b)
  let L := parityBank C A (flip z i) b
  let R := parityBank D A (flip z j) b
  let O := parityBank (C ∪ D) A z (!b)
  let U := L.image (fun x => flip x i)
  let V := R.image (fun x => flip x j)
  have hF : F.card = 16 := five_axis_parity_fibre_card e z (!b)
  have hmove {S : Finset (Q 9)} (k : Fin 9) :
      (parityBank S A (flip z k) b).image (fun x => flip x k) ⊆ F := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨_, hf, hp⟩ := mem_parityBank.mp hx
    refine mem_parityBank.mpr ⟨mem_univ _, ?_, by rw [parity_flip, hp]⟩
    intro l hl
    have he := hf l hl
    by_cases h : l = k
    · subst l
      rw [BalancedCriticalSpectrum.flip_apply_same] at he ⊢
      rw [he, Bool.not_not]
    · simpa [BalancedCriticalSpectrum.flip, h] using he
  have hU : U ⊆ F := hmove i
  have hV : V ⊆ F := hmove j
  have hO : O ⊆ F := by
    intro x hx
    exact mem_parityBank.mpr ⟨mem_univ _, (mem_parityBank.mp hx).2⟩
  have hdis : Disjoint (U ∩ V) O := by
    apply disjoint_left.mpr
    intro x hx ho
    obtain ⟨u, hu, hui⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨v, hv, hvj⟩ := mem_image.mp (mem_inter.mp hx).2
    rcases mem_union.mp (mem_parityBank.mp ho).1 with hxC | hxD
    · have h := hsep x hxC v (mem_parityBank.mp hv).1
      rw [← hvj, hammingDist_comm, BalancedCriticalSpectrum.flip_adj] at h
      omega
    · have h := hsep u (mem_parityBank.mp hu).1 x hxD
      rw [← hui, BalancedCriticalSpectrum.flip_adj] at h
      omega
  have h₁ := card_le_card (union_subset hU hV)
  have h₂ : ((U ∩ V) ∪ O).card ≤ F.card :=
    card_le_card (union_subset (inter_subset_left.trans hU) hO)
  rw [card_union_of_disjoint hdis, hF] at h₂
  rw [hF] at h₁
  have hsum := card_union_add_card_inter U V
  have hcardU : U.card = L.card := card_image_of_injective _ (fun _ _ h => by
    simpa only [BalancedCriticalSpectrum.flip_flip] using congrArg (fun x => flip x i) h)
  have hcardV : V.card = R.card := card_image_of_injective _ (fun _ _ h => by
    simpa only [BalancedCriticalSpectrum.flip_flip] using congrArg (fun x => flip x j) h)
  change L.card + R.card + O.card ≤ 32
  omega

/-- An opposite-colour pure pair and one of its mixed midpoints
lose three units from their joint occupancy bounds. -/
theorem opposite_midpoint_joint_occupancy
    {a b m aTotal bTotal opp : ℕ}
    (ha : aTotal ≤ 17) (hb : bTotal ≤ 17)
    (haJoint : a + aTotal ≤ 29) (hbJoint : b + bTotal ≤ 29)
    (hMidJoint : 2 * m + opp ≤ 21)
    (hCapacity : a + b + opp ≤ 32)
    (hMixed : m ≤ 5 ∨ a ≤ 8 ∨ b ≤ 8) :
    (a + aTotal) + (b + bTotal) + (2 * m + opp) ≤ 76 := by
  rcases hMixed with h | h | h <;> omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
