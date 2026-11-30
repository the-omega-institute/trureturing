import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorTripleTransport
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureExterior

/-! When the transverse support is a three-leaf star crossed with an edge,
the two exterior square corners in each layer synchronize the leaf banks.
This gives a permutation symmetry of the actual component. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPrismSymmetry

open Finset
open BalancedCriticalSpectrum (Q IsBalanced flip)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (chosenSupport incoming lift mem_incoming
  lift_mem_iff_of_two_incoming_without_receivers)
open private incoming_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureExterior

/-- The transverse prism with centres 1 and 9. -/
def prism : Finset Mask := {0, 1, 3, 5, 8, 9, 11, 13}

private theorem small : ∀ p : Mask, p ∉ prism →
    (Q9FourteenPureIncidenceRows.incoming prism p).card < 3 := by
  decide +kernel

open Classical in
/-- In each layer of the prism the three leaf banks carry identical full free masks.
The same coordinate permutation acts on both parity layers of the component. -/
theorem synchronize_prism_leaves {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C b = prism.map cubeMask.toEmbedding) (u : Q 5) :
    (lift u (cubeMask 0) ∈ C ↔ lift u (cubeMask 3) ∈ C) ∧
    (lift u (cubeMask 0) ∈ C ↔ lift u (cubeMask 5) ∈ C) ∧
    (lift u (cubeMask 8) ∈ C ↔ lift u (cubeMask 11) ∈ C) ∧
    (lift u (cubeMask 8) ∈ C ↔ lift u (cubeMask 13) ∈ C) := by
  have hsmall (p : Q 4) (hp : p ∉ chosenSupport C b) :
      (incoming (chosenSupport C b) p).card < 3 := by
    obtain ⟨m, rfl⟩ := cubeMask.surjective p
    rw [hS, incoming_card]
    exact small m (by simpa [hS] using hp)
  have transport (p a d : Mask) (i j : Fin 4)
      (hp : p ∉ prism) (hij : i ≠ j)
      (hpair : ∀ k : Fin 4, flip (cubeMask p) k ∈ prism.map cubeMask.toEmbedding ↔
        k ∈ ({i, j} : Finset (Fin 4)))
      (hi : flip (cubeMask p) i = cubeMask a) (hj : flip (cubeMask p) j = cubeMask d) :
      lift u (cubeMask a) ∈ C ↔ lift u (cubeMask d) ∈ C := by
    have he : incoming (chosenSupport C b) (cubeMask p) = {i, j} := by
      ext k
      rw [mem_incoming, hS]
      exact hpair k
    have hp' : cubeMask p ∉ chosenSupport C b := by simpa [hS] using hp
    simpa only [hi, hj] using
      lift_mem_iff_of_two_incoming_without_receivers hr hb hsmall hp' hij he u
  exact ⟨transport 2 0 3 1 0 (by decide) (by decide) (by decide +kernel) (by decide) (by decide),
    transport 4 0 5 2 0 (by decide) (by decide) (by decide +kernel) (by decide) (by decide),
    transport 10 8 11 1 0 (by decide) (by decide) (by decide +kernel) (by decide) (by decide),
    transport 12 8 13 2 0 (by decide) (by decide) (by decide +kernel) (by decide) (by decide)⟩

#print axioms synchronize_prism_leaves

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPrismSymmetry
