/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9ThreeLeafReceiver
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three transverse leaves force each opposite vertex to see a free pair at the centre. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9OppositePairPacking
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9OppositeReceiverCapacity

/-! Three forbidden transverse directions make opposite-parity vertices at
the centre consume distinct pairs of chosen vertices. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeLeafReceiver

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
local notation "flip" => BalancedCriticalSpectrum.flip
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCubeComponentBoundary (directions mem_directions flip_injective)
open Q9TransverseEdgeProfile (bank bank_eq_parityBank mem_bank flip_mem_bank)
open Q9FibreTransverseDegree (parityBank)
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

open Classical in
/-- With three chosen banks of one component empty at transverse neighbours,
every selected opposite point at the centre sees two or more free neighbours. -/
theorem centre_opposite_le_pair_count (C : Finset (Q 9)) (g : Fin 4 ↪ Fin 9)
    (e : Fin 5 ↪ Fin 9) (hcover : ∀ j, j ∉ univ.map e ↔ ∃ a, g a = j)
    (b : Bool) (p : Q 4) (I : Finset (Fin 4)) (hI : I.card = 3)
    (hEmpty : ∀ a ∈ I, bank C g b (flip p a) = ∅)
    (hc : IsBalanced C) (hdeg : ∀ x ∈ C, (directions C x).card = 3) :
    (bank C g (!b) p).card ≤ (bank C g b p).card.choose 2 := by
  let A := univ.map e
  let N := univ \ I
  have hN : N.card = 1 := by rw [show N = univ \ I from rfl,
    card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hI]
  have hForbidden (x : Q 9) (hx : x ∈ bank C g (!b) p) :
      directions C x \ A ⊆ N.map g := by
    intro j hj
    obtain ⟨hjC, hjA⟩ := mem_sdiff.mp hj
    obtain ⟨a,rfl⟩ := (hcover j).mp hjA
    refine mem_map.mpr ⟨a, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    intro ha
    have hy := flip_mem_bank hx ((mem_directions _ _ _).mp hjC)
    rw [Bool.not_not, hEmpty a ha] at hy
    exact notMem_empty _ hy
  have hN2 (x : Q 9) (hx : x ∈ bank C g (!b) p) :
      2 ≤ ((bank C g b p).filter fun y => (hypercube 9).Adj x y).card := by
    let F := directions C x ∩ A
    have hout := card_le_card (hForbidden x hx)
    rw [card_map, hN] at hout
    have hsplit := card_sdiff_add_card_eq_card (inter_subset_left : F ⊆ directions C x)
    have heq : directions C x \ F = directions C x \ A := by
      ext j
      simp only [F, mem_sdiff, mem_inter]
      tauto
    rw [heq, hdeg x (mem_bank.mp hx).1] at hsplit
    change (directions C x \ A).card + F.card = 3 at hsplit
    have hF : 2 ≤ F.card := by omega
    obtain ⟨z,hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    have hx' := hx
    rw [bank_eq_parityBank C g e hcover (!b) p hz] at hx'
    obtain ⟨_, hxf, hxp⟩ := mem_parityBank.mp hx'
    have him : F.image (flip x) ⊆
        (bank C g b p).filter fun y => (hypercube 9).Adj x y := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      obtain ⟨hd,hA⟩ := mem_inter.mp ha
      apply mem_filter.mpr
      refine ⟨?_, BalancedCriticalSpectrum.flip_adj x a⟩
      rw [bank_eq_parityBank C g e hcover b p hz]
      exact mem_parityBank.mpr ⟨(mem_directions _ _ _).mp hd, fun j hj =>
        (flip_same_fibre hA j hj).trans (hxf j hj), by rw [parity_flip,hxp,Bool.not_not]⟩
    have hcard := card_le_card him
    rw [card_image_of_injective _ (flip_injective x)] at hcard
    exact hF.trans hcard
  exact Q9OppositePairPacking.card_le_choose_two hc (bank C g b p) (bank C g (!b) p)
    (fun _ h => (mem_bank.mp h).1) (fun _ h => (mem_bank.mp h).1) hN2

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeLeafReceiver
