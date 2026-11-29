/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9ThreeOppositeNeighbours
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three opposite pure neighbours contradict the transverse joint budget. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TripleStarBudget
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9ThreeLeafReceiver

/-! Distinct chosen pairs at the centre limit its opposite bank.
The closed stars of any two outside interiors would fill the pure support. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeOppositeNeighbours

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions flip_injective)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9EightPureOppositeEdges (interiors)
open private flipNeighbors from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity

open Classical in
/-- A nonempty chosen bank has at most two pure neighbours of the opposite
colour in the eight-pure branch with a thirteen-slot edge bound. -/
theorem no_three_opposite {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ a, g a = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hc : IsBalanced C) (hdeg : ∀ x ∈ C, (directions C x).card = 3)
    (P : Finset (Q 4)) (hP : P.card = 8) (p : Q 4) (hp : p ∈ P)
    (I : Finset (Fin 4)) (hI : I.card = 3) (hPure : ∀ a ∈ I, flip p a ∈ P)
    (hC : (bank C g b p).Nonempty) (hD : bank D g b p = ∅)
    (hEmpty : ∀ a ∈ I, bank C g b (flip p a) = ∅) :
    let U := C ∪ D
    let n := fun r => (bank U g b r).card
    let m := fun r => (bank U g (!b) r).card
    let J := fun r => 2 * n r + m r
    (∑ r, J r) = 387 →
    (∀ r ∉ P, J r ≤ 21) →
    (∀ r ∈ P, r ∉ interiors P → J r ≤ 29) →
    (∀ r ∈ interiors P, J r ≤ 30) →
    (∀ r, n r + m r ≤ 17) →
    (∀ a ∈ I, n p + n (flip p a) ≤ 13) → False := by
  intro U n m J hTotal hMixed hExposed hInterior hLocal hEdge
  let L := I.image (flip p)
  have hL : L.card = 3 := (card_image_of_injective I (flip_injective p)).trans hI
  have hLP : L ⊆ P := by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
    exact hPure a ha
  have hN : L ⊆ flipNeighbors p := image_subset_image (subset_univ I)
  have hn (t : Bool) : bank U g t p = bank C g t p ∪ bank D g t p := by
    ext x
    simp only [mem_bank, U, mem_union]
    constructor
    · rintro ⟨hC | hD, hpar, hproj⟩
      · exact Or.inl ⟨hC,hpar,hproj⟩
      · exact Or.inr ⟨hD,hpar,hproj⟩
    · rintro (⟨hC,hpar,hproj⟩ | ⟨hD,hpar,hproj⟩)
      · exact ⟨Or.inl hC,hpar,hproj⟩
      · exact ⟨Or.inr hD,hpar,hproj⟩
  have hnp : n p = (bank C g b p).card := by
    change (bank U g b p).card = _
    rw [hn, hD, union_empty]
  have hpos : 0 < n p := by rw [hnp]; exact card_pos.mpr hC
  have hcapC := Q9ThreeLeafReceiver.centre_opposite_le_pair_count C g e hcover b p I hI hEmpty hc hdeg
  have hcapD := Q9OppositeReceiverCapacity.free_star_opposite_capacity C D g e hcover b p hC hsep
  have hcenter : m p ≤ 11 + (n p).choose 2 := by
    change (bank U g (!b) p).card ≤ _
    rw [hn, hnp]
    exact (card_union_le _ _).trans (by omega)
  exact Q9TripleStarBudget.no_three_opposite_leaves P L p hP hp hLP hL hN n m
    hTotal hMixed hExposed hInterior hLocal (fun q hq => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
      exact hEdge a ha) hpos hcenter

#print axioms no_three_opposite

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeOppositeNeighbours
