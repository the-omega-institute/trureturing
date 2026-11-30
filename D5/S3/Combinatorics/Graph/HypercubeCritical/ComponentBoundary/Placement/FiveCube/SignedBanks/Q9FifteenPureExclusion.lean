/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FifteenPureExclusion
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Modular exterior rows and orbit capacity exclude one exceptional chosen-parity bank. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FifteenPureOrbitCover
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeLayoutReceiverCapacity

/-! The one exceptional bank may be empty or mixed. Its stabilizer and the
signed exterior rows reduce both possibilities to two capacity obstructions. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FifteenPureExclusion

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ChosenBankTransport (chosenSupport incoming incoming_card_ne_one maskWord)
open Q9ChosenSquareOrbitCapacity (NoChosenContact)
open Q9ModThreeRowCovariance (rowSupported_chosenSupport)
open Q9FifteenPureOrbitCover (ExteriorCondition exists_representative)
open Q9FifteenPureModularRepresentatives (remaining mem_remaining)
open Q9TransverseActionGeometry (extend transport)
open private liftMaskAction liftMaskAction_flip transport_support from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureExclusion
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private parity_filter_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

open Classical in
private theorem exterior_of_geometry {C : Finset (Q 9)} {b : Bool} {S : Finset Mask}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hS : chosenSupport C b = S.map cubeMask.toEmbedding) :
    ExteriorCondition S := by
  intro p hp
  have hs : cubeMask p ∉ chosenSupport C b := by
    simpa [hS] using hp
  have he : ((univ : Finset (Fin 4)).filter fun i => maskFlip p i ∈ S) =
      incoming (chosenSupport C b) (cubeMask p) := by
    ext i
    simp [hS, incoming, ← decode_flip]
  rw [he]
  exact incoming_card_ne_one hr hb hs

private theorem maskWord_eq : ∀ p : Mask, maskWord p = cubeMask p := by decide

open Classical in
private theorem no_remaining {R B : Finset (Q 9)} {b : Bool} {P T : Finset Mask}
    (hP : (P, T) ∈ remaining)
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced R)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3) (hd : IsBalanced B)
    (hR : chosenSupport R b = P.map cubeMask.toEmbedding)
    (hB : chosenSupport B b = T.map cubeMask.toEmbedding)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, ¬(hypercube 9).Adj x y)
    (hContact : NoChosenContact R B b) (hsize : R.card + B.card = 258) : False := by
  have htest (L : Q9ThreeLayoutReceiverCapacity.Layout) (hL : L.red.toFinset = P)
      (hM : L.blue.toFinset = T) : False := by
    have hLeft (p : Mask) (hp : maskWord p ∈ chosenSupport R b) : p ∈ L.red := by
      simpa [maskWord_eq, hR, ← hL] using hp
    have hRight (p : Mask) (hp : maskWord p ∈ chosenSupport B b) : p ∈ L.blue := by
      simpa [maskWord_eq, hB, ← hM] using hp
    have hu := Q9ThreeLayoutReceiverCapacity.chosen_total_le L hr hs hb hd
      hLeft hRight hContact hsep
    have hcardR := parity_filter_card R b hr
    have hcardB := parity_filter_card B b hs
    omega
  simp only [remaining, mem_insert, mem_singleton] at hP
  rcases hP with h | h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact htest .emptyFirst (by decide) (by decide)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact htest .emptySecond (by decide) (by decide)

open Classical in
/-- In the standard free coordinates, a single exceptional bank at zero
cannot occur with fifteen other pure chosen-parity banks. -/
theorem no_fifteen_pure {R B : Finset (Q 9)} {b : Bool} {P T : Finset Mask}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced R)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3) (hd : IsBalanced B)
    (hR : chosenSupport R b = P.map cubeMask.toEmbedding)
    (hB : chosenSupport B b = T.map cubeMask.toEmbedding)
    (hzero : ((0 : Mask) ∈ P) ↔ (0 : Mask) ∈ T)
    (hrest : ∀ p : Mask, p ≠ 0 → (p ∈ P ↔ p ∉ T))
    (hsmall : P.card ≤ (if (0 : Mask) ∈ P then 8 else 7))
    (hlarge : 66 ≤ R.card)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, ¬ (hypercube 9).Adj x y)
    (hContact : NoChosenContact R B b) (hsize : R.card + B.card = 258) : False := by
  have hlo := Q9FiveChosenSupportExclusion.six_le_chosenSupport_card b hr hb hlarge
  rw [hR, card_map] at hlo
  obtain ⟨S, U, E, π, hSU, hE, hP, hT⟩ := exists_representative hzero hrest hlo hsmall
    (exterior_of_geometry hr hb hR) (exterior_of_geometry hs hd hB)
  have hE' : ∀ p i, E.symm (maskFlip p i) = maskFlip (E.symm p) (π.symm i) := by
    intro p i
    apply E.injective
    rw [Equiv.apply_symm_apply, hE, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨hR', hB', hcR, hcB, _, _, ⟨hrR, hbR⟩, ⟨hrB, hbB⟩, hsep', hContact'⟩ :=
    transport (liftMaskAction_flip E.symm π.symm hE') b hr hs hb hd hsep hContact
  have hcancel (W : Finset Mask) : (W.map E.toEmbedding).map E.symm.toEmbedding = W := by
    ext q
    simp
  rw [hR, transport_support, hP, hcancel] at hR'
  rw [hB, transport_support, hT, hcancel] at hB'
  have hRowR := rowSupported_chosenSupport hrR hbR (b := Q9TransverseActionGeometry.shiftParity
    (liftMaskAction E.symm) b)
  have hRowB := rowSupported_chosenSupport hrB hbB (b := Q9TransverseActionGeometry.shiftParity
    (liftMaskAction E.symm) b)
  rw [hR'] at hRowR
  rw [hB'] at hRowB
  exact no_remaining (mem_remaining hSU hRowR hRowB) hrR hbR hrB hbB hR' hB' hsep' hContact'
    (by omega)

#print axioms no_fifteen_pure

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FifteenPureExclusion
