/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9OppositeReceiverCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Separation excludes opposite-parity slots by free stars and transverse matchings. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TransverseEdgeProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

/-! Chosen vertices on either endpoint exclude opposite slots of the other
component by the free and transverse coordinate actions. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositeReceiverCapacity

open Finset
open BalancedCriticalSpectrum (Q flip)
open BalancedCubeComponentBoundary (flip_injective)
open Q9FibreTransverseDegree (parityBank)
open Q9TransverseEdgeProfile (bank bank_eq_parityBank mem_bank flip_mem_bank)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

open Classical in
/-- Along a transverse matching, a chosen vertex of one component and its
opposite-parity neighbour in the other component cannot both be selected. -/
theorem transverse_disjoint_capacity (C D : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (e : Fin 5 ↪ Fin 9) (hcover : ∀ l, l ∉ univ.map e ↔ ∃ a, g a = l)
    (b : Bool) (p : Q 4) (i : Fin 4)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y) :
    (bank C g b p).card + (bank D g (!b) (flip p i)).card ≤ 16 := by
  let q := flip p i
  let H := bank univ g (!b) q
  let X := (bank C g b p).image (fun x => flip x (g i))
  let Y := bank D g (!b) q
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) q
  have hH : H.card = 16 := by
    change (bank univ g (!b) q).card = 16
    rw [bank_eq_parityBank univ g e hcover (!b) q hz]
    exact five_axis_parity_fibre_card e z (!b)
  have hX : X ⊆ H := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨_, hpar, hproj⟩ := mem_bank.mp hx
    exact flip_mem_bank (mem_bank.mpr ⟨mem_univ x, hpar, hproj⟩) (mem_univ _)
  have hY : Y ⊆ H := fun y hy =>
    mem_bank.mpr ⟨mem_univ y, (mem_bank.mp hy).2⟩
  have hDis : Disjoint X Y := disjoint_left.mpr fun y hy hy' => by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have h := hsep x (mem_bank.mp hx).1 _ (mem_bank.mp hy').1
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hFlip : Function.Involutive (fun x : Q 9 => flip x (g i)) :=
    fun x => BalancedCriticalSpectrum.flip_flip x (g i)
  have hsize := card_le_card (union_subset hX hY)
  rw [card_union_of_disjoint hDis, hH, card_image_of_injective _ hFlip.injective] at hsize
  exact hsize

open Classical in
/-- One chosen point excludes its five free neighbours from the opposite
parity bank of the other component in the same fibre. -/
theorem free_star_opposite_capacity (C D : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (e : Fin 5 ↪ Fin 9) (hcover : ∀ l, l ∉ univ.map e ↔ ∃ a, g a = l)
    (b : Bool) (q : Q 4) (hx : (bank C g b q).Nonempty)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y) :
    (bank D g (!b) q).card ≤ 11 := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) q
  rw [bank_eq_parityBank C g e hcover b q hz] at hx
  rw [bank_eq_parityBank D g e hcover (!b) q hz]
  obtain ⟨x, hxi⟩ := hx
  obtain ⟨hxc, hxf, hxp⟩ := mem_parityBank.mp hxi
  let A := univ.map e
  let H := parityBank univ A z (!b)
  let N := A.image (flip x)
  have hH : H.card = 16 := five_axis_parity_fibre_card e z (!b)
  have hN : N.card = 5 := by
    rw [show N = A.image (flip x) from rfl, card_image_of_injective _ (flip_injective x)]
    simp [A]
  have hNH : N ⊆ H := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact mem_parityBank.mpr ⟨mem_univ _, fun l hl =>
      (flip_same_fibre ha l hl).trans (hxf l hl), by rw [parity_flip, hxp]⟩
  have hsub : parityBank D A z (!b) ⊆ H \ N := by
    intro y hy
    obtain ⟨hyd, hyf, hyp⟩ := mem_parityBank.mp hy
    refine mem_sdiff.mpr ⟨mem_parityBank.mpr ⟨mem_univ _, hyf, hyp⟩, ?_⟩
    rintro hyN
    obtain ⟨a, _, rfl⟩ := mem_image.mp hyN
    have h := hsep x hxc _ hyd
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hcap := card_le_card hsub
  rw [card_sdiff_of_subset hNH, hH, hN] at hcap
  exact hcap

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositeReceiverCapacity
