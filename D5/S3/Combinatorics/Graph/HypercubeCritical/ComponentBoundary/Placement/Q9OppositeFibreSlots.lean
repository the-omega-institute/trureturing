/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9OppositeFibreSlots
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.Enumerative.DoubleCounting]
   utility: none
   digest: A chosen point rules out at least two occupied opposite slots in its fibre. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree

/-! An occupied point removes at least two slots from the occupied opposite bank. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositeFibreSlots

open Finset
open BalancedCriticalSpectrum (Q flip)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective)
open Q9IsotropicHuang (parity)
open Q9FibreTransverseDegree (parityBank)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

/-- At least two free directions from an occupied point of a subcubic component
reach vacant points in its five-axis fibre. The opposite bank has at most
fourteen occupied points. -/
theorem opposite_bank_card_le_fourteen (S : Finset (Q 9)) (e : Fin 5 ↪ Fin 9)
    (z : Q 9) (b : Bool) (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3)
    (hL : (parityBank S (univ.map e) z b).Nonempty) :
    (parityBank S (univ.map e) z (!b)).card ≤ 14 := by
  classical
  let A := univ.map e
  let R := parityBank S A z (!b)
  let F := parityBank univ A z (!b)
  obtain ⟨x, hx⟩ := hL
  obtain ⟨hxS, hxF, hxb⟩ := mem_parityBank.mp hx
  let J := A.filter (fun i => BalancedCriticalSpectrum.flip x i ∉ S)
  have hactive : (A.filter (fun i => BalancedCriticalSpectrum.flip x i ∈ S)).card ≤ 3 := by
    exact (card_le_card (s := A.filter _) (t := directions S x)
      (fun i hi => (mem_directions S x i).mpr (mem_filter.mp hi).2)).trans (hdeg x hxS)
  have hsplit := card_filter_add_card_filter_not (s := A)
    (fun i => BalancedCriticalSpectrum.flip x i ∈ S)
  have hA : A.card = 5 := by simp [A]
  change _ + J.card = A.card at hsplit
  have hJ : 2 ≤ J.card := by omega
  have himage : J.image (BalancedCriticalSpectrum.flip x) ⊆ F \ R := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨hiA, hiS⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨mem_parityBank.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · exact fun j hj => (flip_same_fibre (z := x) hiA j hj).trans (hxF j hj)
    · rw [parity_flip, hxb]
    · exact fun hv => hiS (mem_parityBank.mp hv).1
  have hholes := card_le_card himage
  rw [card_image_of_injective _ (flip_injective x)] at hholes
  have hsub : R ⊆ F := fun _ hy => mem_parityBank.mpr ⟨mem_univ _, (mem_parityBank.mp hy).2⟩
  rw [card_sdiff_of_subset hsub] at hholes
  have hF : F.card = 16 := five_axis_parity_fibre_card e z (!b)
  change R.card ≤ 14
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositeFibreSlots
