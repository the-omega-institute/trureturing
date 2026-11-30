/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9EvenTransverseReadout
   generality: G
   mirror-B: none(waiver:lean-only-research-delivery)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Even transverse incidence recovers the opposite parity bank from free directions. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates

/-! Unsigned parity reconstruction when the chosen banks depend only on transverse parity. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9EvenTransverseReadout

open Finset
open BalancedCriticalSpectrum (Q flip_adj IsBalanced)
open BalancedCubeComponentBoundary (directions mem_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open private cubeParity cubeParity_ne_of_adj from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private opposite_mem_iff_odd from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates

local notation "flip" => BalancedCriticalSpectrum.flip

variable {C : Finset (Q 9)} {b : Bool} {g : Fin 4 ↪ Fin 9} {e : Fin 5 ↪ Fin 9}
  {hcover : ∀ k, k ∉ univ.map e ↔ ∃ i, g i = k} {T : Finset (Q 4)} {A : Bool → Finset (Q 5)}

open Classical in
/-- The transverse contribution is even at every pattern. On the occupied
patterns the opposite bank is therefore determined by the odd free degrees. -/
theorem opposite_mem_iff_of_even_transverse
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : IsBalanced C)
    (hbank : ∀ p, coordinateBank C b (fibreCoordinates g e hcover) p =
      if p ∈ T then A (cubeParity p) else ∅)
    (heven : ∀ p, Even (directions T p).card) (p : Q 4) (u : Q 5) :
    u ∈ coordinateBank C (!b) (fibreCoordinates g e hcover) p ↔
      p ∈ T ∧ Odd (directions (A (cubeParity p)) u).card := by
  have hneighbour (i : Fin 4) :
      u ∈ coordinateBank C b (fibreCoordinates g e hcover) (flip p i) ↔
        flip p i ∈ T ∧ u ∈ A (!cubeParity p) := by
    have hflip : cubeParity (flip p i) = !cubeParity p :=
      Bool.eq_not_iff.mpr (cubeParity_ne_of_adj (flip_adj p i)).symm
    rw [hbank (flip p i), hflip]
    by_cases hi : flip p i ∈ T <;> simp [hi]
  have hfilter :
      (univ.filter fun i => u ∈ coordinateBank C b (fibreCoordinates g e hcover) (flip p i)) =
        if u ∈ A (!cubeParity p) then directions T p else ∅ := by
    ext i
    by_cases hu : u ∈ A (!cubeParity p) <;> simp [hneighbour i, hu]
  have htrans :
      Even (univ.filter fun i =>
        u ∈ coordinateBank C b (fibreCoordinates g e hcover) (flip p i)).card := by
    rw [hfilter]
    split
    · exact heven p
    · simp
  have hrecover := opposite_mem_iff_odd C b hr hbal g e hcover p u
  dsimp only at hrecover
  rw [hrecover]
  simp only [Nat.odd_add, htrans, iff_true]
  by_cases hp : p ∈ T
  · simp [hbank p, hp]
  · simp [hbank p, hp, directions]

open Classical in
/-- The chosen bank and the opposite bank together recover component membership
at every pair of transverse and free coordinates. -/
theorem split_symm_mem_iff_of_even_transverse
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : IsBalanced C)
    (hbank : ∀ p, coordinateBank C b (fibreCoordinates g e hcover) p =
      if p ∈ T then A (cubeParity p) else ∅)
    (heven : ∀ p, Even (directions T p).card) (p : Q 4) (u : Q 5) :
    let x := (fibreCoordinates g e hcover).symm (p, u)
    x ∈ C ↔ p ∈ T ∧
      (if cubeParity x = b then u ∈ A (cubeParity p)
       else Odd (directions (A (cubeParity p)) u).card) := by
  dsimp only
  by_cases hside : cubeParity ((fibreCoordinates g e hcover).symm (p, u)) = b
  · have hchosen : u ∈ coordinateBank C b (fibreCoordinates g e hcover) p ↔
        p ∈ T ∧ u ∈ A (cubeParity p) := by
      rw [hbank p]
      by_cases hp : p ∈ T <;> simp [hp]
    rw [ite_eq_left hside]
    simpa [coordinateBank, hside] using hchosen
  · rw [ite_eq_right hside]
    simpa [coordinateBank, Bool.eq_not_iff.mpr hside] using
      opposite_mem_iff_of_even_transverse hr hbal hbank heven p u

#print axioms opposite_mem_iff_of_even_transverse
#print axioms split_symm_mem_iff_of_even_transverse

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9EvenTransverseReadout
