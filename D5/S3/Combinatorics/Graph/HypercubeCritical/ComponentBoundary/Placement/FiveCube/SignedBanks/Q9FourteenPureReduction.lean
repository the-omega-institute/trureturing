/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureReduction
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ambient parity-compensating transverse actions reduce the fourteen-pure branch to six layouts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureSectorNormalization
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitCover
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureNamedArithmetic

/-! Transverse affine actions preserve the geometry of two inactive free axes.
Exterior cancellation reduces the fourteen-pure branch to named incidence and
vertex-level contradictions. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureReduction

open Finset
open scoped Classical symmDiff
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9GeometricNumericalBridge (pureWords)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ChosenBankTransport (chosenSupport transverse)
open Q9TransverseEdgeProfile (bank)
open Q9FourteenPureAmbient (Geometry standardFreeAxes)
open Q9FourteenPureOrbitCover
open Q9FourteenPureNamedArithmetic
open Q9FourteenPureCandidate (Candidate)
open Q9ModThreeRowCovariance (rowSupported_chosenSupport)
open private exterior_of_geometry from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureExclusion
open private liftMaskAction liftMaskAction_flip transport_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureExclusion

abbrev Standard (R B : Finset (Q 9)) :=
  Geometry R B standardFreeAxes transverse false 0 1

private theorem candidate {R B : Finset (Q 9)} (h : Standard R B) : Candidate R B :=
  ⟨h.regular_left, h.regular_right, h.balanced_left, h.balanced_right, h.large_left,
    h.large_right, h.total, h.separated, h.no_inside, h.inactive⟩

private noncomputable def maskSupport (R : Finset (Q 9)) : Finset Mask :=
  (chosenSupport R false).map cubeMask.symm.toEmbedding

private theorem chosen_eq (R : Finset (Q 9)) :
    chosenSupport R false = (maskSupport R).map cubeMask.toEmbedding := by
  ext p
  simp [maskSupport]

private theorem pure_card {R B : Finset (Q 9)} (h : Standard R B) :
    ((maskSupport R) ∆ (maskSupport B)).card = 14 := by
  have he : ((maskSupport R) ∆ (maskSupport B)).map cubeMask.toEmbedding =
      pureWords R B false transverse := by
    ext p
    obtain ⟨q, rfl⟩ := cubeMask.surjective p
    simp only [mem_map_equiv, Equiv.symm_apply_apply, mem_symmDiff, maskSupport,
      Equiv.symm_symm, chosenSupport, mem_filter, mem_univ, true_and, pureWords]
    simp only [nonempty_iff_ne_empty]
    tauto
  rw [← card_map cubeMask.toEmbedding, he]
  exact h.pure

private theorem transported {R B : Finset (Q 9)} (h : Standard R B)
    {P T : Finset Mask} (hR : chosenSupport R false = P.map cubeMask.toEmbedding)
    (hB : chosenSupport B false = T.map cubeMask.toEmbedding)
    {E : Mask ≃ Mask} {π : Equiv.Perm (Fin 4)}
    (he : ∀ p i, E (maskFlip p i) = maskFlip (E p) (π i)) :
    ∃ R' B' : Finset (Q 9), Standard R' B' ∧
      chosenSupport R' false = (P.map E.toEmbedding).map cubeMask.toEmbedding ∧
      chosenSupport B' false = (T.map E.toEmbedding).map cubeMask.toEmbedding := by
  obtain ⟨o, _, _, hR', hB', _, hg⟩ := Q9FourteenPureAmbient.exists_transverse_transport h
    (liftMaskAction_flip E π he)
  rw [hR, transport_support] at hR'
  rw [hB, transport_support] at hB'
  exact ⟨_, _, hg, hR', hB'⟩

/-- A fourteen-pure candidate can be relabeled to a named support pair while
preserving the two inactive axes and all cubic constraints. -/
theorem exists_named_geometry {R B : Finset (Q 9)} (h : Standard R B) :
    ∃ (R' B' : Finset (Q 9)) (k : Case), Candidate R' B' ∧
      chosenSupport R' false = (namedRed k).map cubeMask.toEmbedding ∧
      chosenSupport B' false = (namedBlue k).map cubeMask.toEmbedding := by
  obtain ⟨s, red, E, π, hsub, he, hE₀, hE₁⟩ :=
    normalize_supports (maskSupport R) (maskSupport B) (pure_card h)
  obtain ⟨R', B', h', hR', hB'⟩ := transported h (chosen_eq R) (chosen_eq B) he
  rw [hE₀] at hR'
  rw [hE₁] at hB'
  have hminR := Q9FiveChosenSupportExclusion.six_le_chosenSupport_card false
    h'.regular_left h'.balanced_left h'.large_left
  have hminB := Q9FiveChosenSupportExclusion.six_le_chosenSupport_card false
    h'.regular_right h'.balanced_right h'.large_right
  rw [hR', card_map] at hminR
  rw [hB', card_map] at hminB
  have hrowR := rowSupported_chosenSupport (b := false) h'.regular_left h'.balanced_left
  have hrowB := rowSupported_chosenSupport (b := false) h'.regular_right h'.balanced_right
  rw [hR'] at hrowR
  rw [hB'] at hrowB
  obtain ⟨k, W, ρ, swap, hk, hw, _, _, hRL, hBL⟩ :=
    exists_named_orbit_either_colour s red hsub hminR hminB
      (exterior_of_geometry h'.regular_left h'.balanced_left hR')
      (exterior_of_geometry h'.regular_right h'.balanced_right hB') hrowR hrowB
  have hinv : ∀ p i, W.symm (maskFlip p i) = maskFlip (W.symm p) (ρ.symm i) := by
    intro p i
    apply W.injective
    rw [Equiv.apply_symm_apply, hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨R'', B'', h'', hR'', hB''⟩ := transported h' hR' hB' hinv
  have hcancel (S : Finset Mask) : (S.map W.toEmbedding).map W.symm.toEmbedding = S := by
    ext p
    simp
  rw [hRL, hcancel, ← hk] at hR''
  rw [hBL, hcancel, ← hk] at hB''
  cases swap
  · exact ⟨R'', B'', k, candidate h'', hR'', hB''⟩
  · exact ⟨B'', R'', k, (candidate h'').swap, hB'', hR''⟩

/-- The exact incidence equations leave only the six vertex-level layouts. -/
theorem exists_residual_geometry {R B : Finset (Q 9)} (h : Standard R B) :
    ∃ (R' B' : Finset (Q 9)) (k : Case),
      k ∈ Q9FourteenPureArithmetic.unsignedCases ∧ Candidate R' B' ∧
      chosenSupport R' false = (namedRed k).map cubeMask.toEmbedding ∧
      chosenSupport B' false = (namedBlue k).map cubeMask.toEmbedding := by
  obtain ⟨R', B', k, hc, hR, hB⟩ := exists_named_geometry h
  by_cases hk : k ∈ Q9FourteenPureArithmetic.unsignedCases
  · exact ⟨R', B', k, hk, hc, hR, hB⟩
  · exact (no_named_arithmetic hc hk hR hB).elim

#print axioms exists_residual_geometry

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureReduction
