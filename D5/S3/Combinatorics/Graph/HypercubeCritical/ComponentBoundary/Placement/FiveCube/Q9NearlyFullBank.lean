/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9NearlyFullBank
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fifteen occupied chosen slots in a subcubic five-axis fibre force the opposite bank empty. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9SaturatedPureFibre

/-! A five-axis parity bank of size at least fifteen excludes the opposite parity. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9NearlyFullBank

open Finset
open BalancedCriticalSpectrum (Q flip)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective)
open Q9FibreTransverseDegree (parityBank)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

open Classical in
/-- An opposite vertex in a subcubic five-axis fibre needs two chosen holes. -/
theorem opposite_eq_empty (S : Finset (Q 9)) (b : Bool) (z : Q 9) (e : Fin 5 ↪ Fin 9)
    (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3)
    (hlarge : 15 ≤ (parityBank S (univ.map e) z b).card) :
    parityBank S (univ.map e) z (!b) = ∅ := by
  let A := univ.map e
  let U := parityBank univ A z b
  let H := U.filter fun x => x ∉ S
  have hA : A.card = 5 := by simp [A]
  have hslots : U.card = 16 := five_axis_parity_fibre_card e z b
  have hchosen : U.filter (fun x => x ∈ S) = parityBank S A z b := by
    ext x
    simp only [U, mem_filter, mem_parityBank, mem_univ, true_and]
    tauto
  have hH := card_filter_add_card_filter_not (s := U) (fun x => x ∈ S)
  rw [hchosen, hslots] at hH
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hyS, hyf, hyp⟩ := mem_parityBank.mp hy
  let K := A.filter fun i => flip y i ∉ S
  let G := A.filter fun i => flip y i ∈ S
  have hG : G ⊆ directions S y := fun i hi =>
    (mem_directions S y i).mpr (mem_filter.mp hi).2
  have hcap := (card_le_card hG).trans (hdeg y hyS)
  have hpart : G.card + K.card = 5 := by
    rw [← hA]
    exact card_filter_add_card_filter_not _
  have hsub : K.image (flip y) ⊆ H := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hiA, hiS⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_parityBank.mpr ⟨mem_univ _, ?_, ?_⟩, hiS⟩
    · exact fun j hj => (flip_same_fibre hiA j hj).trans (hyf j hj)
    · rw [parity_flip, hyp, Bool.not_not]
  have hholes := card_le_card hsub
  rw [card_image_of_injective _ (flip_injective y)] at hholes
  change 15 ≤ (parityBank S A z b).card at hlarge
  change (parityBank S A z b).card + H.card = 16 at hH
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9NearlyFullBank
