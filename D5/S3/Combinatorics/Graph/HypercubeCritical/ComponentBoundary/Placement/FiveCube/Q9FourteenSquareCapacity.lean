/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9FourteenSquareCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Square exclusion bounds a transverse edge count and two parity banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeGirth
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TransverseEdgeProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

/-! A transverse coordinate square gives a joint capacity bound on edges and parity banks. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9FourteenSquareCapacity

open Finset
open BalancedCriticalSpectrum (Q IsBalanced flip)
open BalancedCubeGirth (no_selected_square)
open Q9TransverseEdgeProfile (bank mem_bank bank_eq_parityBank transverseEdgeCount
  transverseEdgeCount_eq_card_filter)
open private flipEquiv from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity
open private projected_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

/-- The endpoints of the counted edges and the intersection of the two pulled-back banks
are disjoint in the same sixteen ambient slots. -/
theorem transverse_edge_add_banks_le_thirty_two (S : Finset (Q 9)) (hbal : IsBalanced S)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (b : Bool) (p : Q 4) (i a : Fin 4) (hia : i ≠ a) :
    transverseEdgeCount S g b p a + (bank S g (!b) (flip p i)).card +
      (bank S g b (flip (flip p i) a)).card ≤ 32 := by
  classical
  let ambient := bank univ g b p
  let endpoints := (bank S g b p).filter fun x => flip x (g a) ∈ S
  let pullNear := flipEquiv (g i)
  let pullFar := (flipEquiv (g a)).trans pullNear
  let near := (bank S g (!b) (flip p i)).map pullNear.toEmbedding
  let far := (bank S g b (flip (flip p i) a)).map pullFar.toEmbedding
  have hAmbient : ambient.card = 16 := by
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    change (bank univ g b p).card = 16
    rw [bank_eq_parityBank univ g e hcover b p hz]
    exact five_axis_parity_fibre_card e z b
  have hEndpoints : endpoints ⊆ ambient := by
    intro x hx
    obtain ⟨_, hb, hp⟩ := mem_bank.mp (mem_filter.mp hx).1
    exact mem_bank.mpr ⟨mem_univ _, hb, hp⟩
  have hNear : near ⊆ ambient := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    obtain ⟨_, hb, hp⟩ := mem_bank.mp hy
    change flip y (g i) ∈ ambient
    exact mem_bank.mpr ⟨mem_univ _, by rw [parity_flip, hb, Bool.not_not],
      by simp only [projected_flip, hp, BalancedCriticalSpectrum.flip_flip]⟩
  have hFar : far ⊆ ambient := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    obtain ⟨_, hb, hp⟩ := mem_bank.mp hy
    change flip (flip y (g a)) (g i) ∈ ambient
    exact mem_bank.mpr ⟨mem_univ _, by rw [parity_flip, parity_flip, hb, Bool.not_not],
      by simp only [projected_flip, hp, BalancedCriticalSpectrum.flip_flip]⟩
  have hDisjoint : Disjoint endpoints (near ∩ far) := by
    rw [disjoint_left]
    intro x hx hBoth
    obtain ⟨hxBank, ha⟩ := mem_filter.mp hx
    obtain ⟨hNearMem, hFarMem⟩ := mem_inter.mp hBoth
    have hiBank : flip x (g i) ∈ bank S g (!b) (flip p i) :=
      (mem_map_equiv (f := pullNear)).mp hNearMem
    have hiaBank : flip (flip x (g i)) (g a) ∈ bank S g b (flip (flip p i) a) :=
      (mem_map_equiv (f := pullFar)).mp hFarMem
    exact no_selected_square hbal (g.injective.ne hia) (mem_bank.mp hxBank).1
      (mem_bank.mp hiBank).1 ha (mem_bank.mp hiaBank).1
  have hUnion : (near ∪ far).card ≤ 16 := by
    simpa only [hAmbient] using card_le_card (union_subset hNear hFar)
  have hIntersection : endpoints.card + (near ∩ far).card ≤ 16 := by
    have h : (endpoints ∪ (near ∩ far)).card ≤ ambient.card :=
      card_le_card (union_subset hEndpoints (inter_subset_left.trans hNear))
    rwa [card_union_of_disjoint hDisjoint, hAmbient] at h
  have hNearCard : near.card = (bank S g (!b) (flip p i)).card := card_map _
  have hFarCard : far.card = (bank S g b (flip (flip p i) a)).card := card_map _
  have hSum := card_union_add_card_inter near far
  rw [transverseEdgeCount_eq_card_filter, ← hNearCard, ← hFarCard]
  change endpoints.card + near.card + far.card ≤ 32
  omega

#print axioms transverse_edge_add_banks_le_thirty_two

end Q9FourteenSquareCapacity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
