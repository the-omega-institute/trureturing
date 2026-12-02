/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9OppositeMixedShell
   generality: G
   mirror-B: none(waiver:covered-by-q9-opposite-mixed-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two opposite mixed banks force complementary singleton and shell sizes. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FreeTwistSingleton
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedTwist

/-! The free twist forces complementary singleton and shell occupations
in two mixed banks of opposite transverse parity. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9OppositeMixedShell

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport transverse lift)
open Q9TransverseEdgeProfile (bank)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9ModThreeTransverseCompression (freeTwist freeTwist_support_card_of_singleton)
open Q9OppositeMixedParity (opposite_mixed_has_singleton)
open Q9OppositeMixedTwist (opposite_bank_twist)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private bankMod bankMod_ne_zero from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private bank_card_eq_free_words bankVector_ne_zero_iff_mem_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence
open private free mixed_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity

open Classical in
private theorem card_five_of_card_one {C D : Finset (Q 9)} {b : Bool} {p q : Q 4}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hpar : cubeParity p ≠ cubeParity q)
    (hST : chosenSupport C b ∩ chosenSupport D b = {p, q})
    (h1 : (bank C transverse b p).card = 1) :
    (bank C transverse b q).card = 5 := by
  obtain ⟨σ, hs⟩ := hbC
  have hST' : chosenSupport C b ∩ chosenSupport D b = {q, p} := by
    simpa only [pair_comm] using hST
  obtain ⟨a, ha, he⟩ := opposite_bank_twist hrC hrD hs hbD hpar.symm hST'
  let f := bankMod C σ b
  have hmem (r : Q 4) (u : Q 5) : f r u ≠ 0 ↔ lift u r ∈ bank C transverse b r :=
    (bankMod_ne_zero hs b r u).trans (bankVector_ne_zero_iff_mem_bank hs b r u)
  have hcard (r : Q 4) : (univ.filter fun u => f r u ≠ 0).card = (bank C transverse b r).card := by
    rw [bank_card_eq_free_words]
    simp only [hmem]
  obtain ⟨x, hx⟩ := card_eq_one.mp ((hcard p).trans h1)
  have hq : (univ.filter fun u => f q u ≠ 0) =
      univ.filter fun u => freeTwist (f p) u ≠ 0 := by
    ext u
    have hu : f q u = a * freeTwist (f p) u := congrFun he u
    simp only [mem_filter, mem_univ, true_and, hu, mul_ne_zero_iff, and_iff_right ha]
  rw [← hcard q, hq]
  exact freeTwist_support_card_of_singleton hx

open Classical in
/-- The two mixed chosen banks of opposite parity have colour counts
`(1,5)` and `(5,1)` in some order. -/
theorem opposite_mixed_counts {C D : Finset (Q 9)} {b : Bool} {p q : Q 4}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (hpar : cubeParity p ≠ cubeParity q)
    (hST : chosenSupport C b ∩ chosenSupport D b = {p, q}) :
    let cp := (bank C transverse b p).card
    let dp := (bank D transverse b p).card
    let cq := (bank C transverse b q).card
    let dq := (bank D transverse b q).card
    (cp = 1 ∧ dp = 5 ∧ cq = 5 ∧ dq = 1) ∨
      (cp = 5 ∧ dp = 1 ∧ cq = 1 ∧ dq = 5) := by
  dsimp only
  have hp : p ∈ chosenSupport C b ∩ chosenSupport D b := hST.symm ▸ mem_insert_self p {q}
  have hq : q ∈ chosenSupport C b ∩ chosenSupport D b :=
    hST.symm ▸ mem_insert_of_mem (mem_singleton_self q)
  obtain ⟨hpC, hpD, hpS, _⟩ := mixed_shape hsep hmask hp
  obtain ⟨hqC, hqD, hqS, _⟩ := mixed_shape hsep hmask hq
  have hST' : chosenSupport C b ∩ chosenSupport D b = {q, p} := by
    simpa only [pair_comm] using hST
  have hCP := card_five_of_card_one hrC hrD hbC hbD hpar hST
  have hCQ := card_five_of_card_one hrC hrD hbC hbD hpar.symm hST'
  have hDP := card_five_of_card_one hrD hrC hbD hbC hpar ((inter_comm _ _).trans hST)
  have hDQ := card_five_of_card_one hrD hrC hbD hbC hpar.symm ((inter_comm _ _).trans hST')
  have hs : (bank C transverse b p).card = 1 ∨ (bank D transverse b p).card = 1 := by
    rcases opposite_mixed_has_singleton hrC hrD hbC hbD hsep hmask hpar hST with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have h5 := hCQ h
      exact Or.inr (by omega)
    · have h5 := hDQ h
      exact Or.inl (by omega)
  rcases hs with h | h
  · have h5 := hCP h
    have hd : (bank D transverse b q).card = 1 := by omega
    exact Or.inl ⟨h, hDQ hd, h5, hd⟩
  · have h5 := hDP h
    have hc : (bank C transverse b q).card = 1 := by omega
    exact Or.inr ⟨hCQ hc, h, hc, h5⟩

end Q9OppositeMixedShell
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
