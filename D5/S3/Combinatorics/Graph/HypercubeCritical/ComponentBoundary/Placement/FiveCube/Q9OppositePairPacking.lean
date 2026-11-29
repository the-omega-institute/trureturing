/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9OppositePairPacking
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two chosen neighbours encode each opposite vertex in a square-free restriction. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FourteenBridge
import Mathlib.Data.Finset.Powerset

/-! In a balanced cube support, chosen pairs cannot be shared by two
opposite vertices. This bounds the receiving bank of a transverse star. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositePairPacking

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open private no_square from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FourteenBridge

open Classical in
/-- The selected opposite vertices that see at least two chosen neighbours
inject into the two-element subsets of the chosen bank. -/
theorem card_le_choose_two {S : Finset (Q 9)} (hbal : IsBalanced S)
    (C D : Finset (Q 9)) (hC : C ⊆ S) (hD : D ⊆ S)
    (hN : ∀ v ∈ D, 2 ≤ (C.filter fun u => (hypercube 9).Adj v u).card) :
    D.card ≤ C.card.choose 2 := by
  let A (v : ↥D) := C.filter fun u => (hypercube 9).Adj v.val u
  have hpair (v : ↥D) : ∃ X ⊆ A v, X.card = 2 :=
    exists_subset_card_eq (hN v v.property)
  let f (v : ↥D) := Classical.choose (hpair v)
  have hf (v : ↥D) : f v ⊆ A v ∧ (f v).card = 2 := Classical.choose_spec (hpair v)
  let F (v : ↥D) : ↥(C.powersetCard 2) :=
    ⟨f v, mem_powersetCard.mpr ⟨(hf v).1.trans (filter_subset _ _), (hf v).2⟩⟩
  have hinj : Function.Injective F := by
    intro v w he
    by_contra hvw
    have hvw' : v.val ≠ w.val := fun h => hvw (Subtype.ext h)
    have hfw : f v = f w := congrArg Subtype.val he
    obtain ⟨x, y, hxy, heq⟩ := card_eq_two.mp (hf v).2
    have hxv : x ∈ f v := heq.symm ▸ mem_insert_self _ _
    have hyv : y ∈ f v := heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hx₁ := mem_filter.mp ((hf v).1 hxv)
    have hy₁ := mem_filter.mp ((hf v).1 hyv)
    have hx₂ := mem_filter.mp ((hf w).1 (hfw ▸ hxv))
    have hy₂ := mem_filter.mp ((hf w).1 (hfw ▸ hyv))
    exact no_square hbal hvw' hxy (hD v.property) (hD w.property) (hC hx₁.1) (hC hy₁.1)
      hx₁.2 hx₂.2.symm hy₁.2 hy₂.2.symm
  have h := Fintype.card_le_of_injective F hinj
  simpa only [Fintype.card_coe, card_powersetCard] using h

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositePairPacking
