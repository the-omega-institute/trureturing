/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SixteenPureCases
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Capacity, synchronized leaves and a divisor condition exclude the six residual layouts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureModularRepresentatives
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ForcedReceiverCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FiveChosenSupportExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeLeafStar
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

/-! The six fully pure colour profiles left by modular elimination. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureCases

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9ChosenBankTransport (chosenSupport maskWord)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ChosenSquareOrbitCapacity (Layout NoChosenContact)
open private masks from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenSquareOrbitCapacity
open private actionAt actionAt_flip axesAt from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits

def excluded : Fin 6 → Finset Mask
  | 0 => Layout.first.red.toFinset
  | 1 => {1, 2, 3, 7, 11}
  | 2 => Layout.second.red.toFinset
  | 3 => Q9ForcedReceiverCapacity.red.toFinset
  | 4 => {1, 2, 3, 5, 6, 7, 11, 15}
  | 5 => Layout.third.red.toFinset

private def representative (i : Fin 6) : Finset Mask :=
  match i.val with
  | 0 => {2, 3, 4, 5, 8, 9}
  | 1 => {1, 2, 3, 7, 11}
  | 2 => {3, 4, 6, 7, 8, 9, 11, 12}
  | 3 => {1, 2, 3, 4, 5, 7, 11, 13}
  | 4 => {1, 2, 3, 5, 6, 7, 11, 15}
  | _ => {1, 2, 4, 7, 9, 10, 12, 15}

private def actionIndex (i : Fin 6) : Fin 384 := if i = 0 then 288 else if i = 2 then 19 else 0

private theorem images (i : Fin 6) :
    (if i = 2 then univ \ representative i else representative i).map
      (actionAt (actionIndex i)).toEmbedding = excluded i := by
  fin_cases i <;> decide

private theorem remaining_eq : Q9SixteenPureModularRepresentatives.remaining = univ.image representative :=
  by decide

/-- Each residual profile can be moved to one of the six excluded layouts. -/
theorem relabel_remaining {P : Finset Mask} (hP : P ∈ Q9SixteenPureModularRepresentatives.remaining) :
    ∃ (i : Fin 6) (E : Mask ≃ Mask) (π : Equiv.Perm (Fin 4)) (swap : Bool),
      (∀ p j, E (maskFlip p j) = maskFlip (E p) (π j)) ∧
      (if swap then univ \ P else P).map E.toEmbedding = excluded i := by
  rw [remaining_eq] at hP
  obtain ⟨i, _, rfl⟩ := mem_image.mp hP
  exact ⟨i, actionAt (actionIndex i), axesAt (actionIndex i), decide (i = 2),
    actionAt_flip _, by simpa using images i⟩

private theorem masks_eq : ∀ p : Mask, maskWord p = cubeMask p := by decide

private theorem red_support {P : Finset Mask} {R : Finset (Q 9)} {top : Bool}
    (hR : chosenSupport R top = P.map cubeMask.toEmbedding) :
    ∀ p, maskWord p ∈ chosenSupport R top → p ∈ P := by
  intro p h
  simpa [hR, masks_eq] using h

private theorem blue_support {P : Finset Mask} {B : Finset (Q 9)} {top : Bool}
    (hB : chosenSupport B top = (univ \ P).map cubeMask.toEmbedding) :
    ∀ p, maskWord p ∈ chosenSupport B top → p ∉ P := by
  intro p h
  simpa [hB, masks_eq] using h

open private parity_filter_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

open Classical in
/-- The six residual fully pure colour layouts are geometrically impossible. -/
theorem no_excluded {R B : Finset (Q 9)} {top : Bool} (i : Fin 6)
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced R)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3) (hd : IsBalanced B)
    (hR : chosenSupport R top = (excluded i).map cubeMask.toEmbedding)
    (hB : chosenSupport B top = (univ \ excluded i).map cubeMask.toEmbedding)
    (hcontact : NoChosenContact R B top)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, ¬ (hypercube 9).Adj x y)
    (hlarge : 66 ≤ R.card) (hcard : R.card + B.card = 258) : False := by
  have hpcR := parity_filter_card R top hr
  have hpcB := parity_filter_card B top hs
  have htotal : (R.filter (fun x => parity x = top)).card +
      (B.filter (fun x => parity x = top)).card = 129 := by omega
  have hcap (L : Layout) (hL : excluded i = L.red.toFinset) : False := by
    have hleft (p : Mask) (hp : maskWord p ∈ chosenSupport R top) : p ∈ L.red := by
      simpa [hL] using red_support hR p hp
    have hright (p : Mask) (hp : maskWord p ∈ chosenSupport B top) : p ∈ L.blue := by
      have hn := blue_support hB p hp
      simpa [Layout.blue, masks] using (show p ∉ L.red by simpa [hL] using hn)
    exact Q9ChosenSquareOrbitCapacity.no_129_component_chosen hr hs hb hd
      hleft hright hcontact htotal
  fin_cases i
  · exact hcap .first rfl
  · have h6 := Q9FiveChosenSupportExclusion.six_le_chosenSupport_card top hr hb hlarge
    rw [hR, card_map] at h6
    change 6 ≤ (excluded 1).card at h6
    have h5 : (excluded 1).card = 5 := by decide
    rw [h5] at h6
    omega
  · exact hcap .second rfl
  · have hc := Q9ForcedReceiverCapacity.chosen_total_le hr hs hb hd
      (fun p hp => by simpa [excluded] using red_support hR p hp)
      (fun p hp => by
        have hn := blue_support hB p hp
        simpa [excluded, Q9ForcedReceiverCapacity.blue, masks] using hn)
      hcontact hsep
    omega
  · apply Q9ThreeLeafStar.no_fully_pure_three_leaf_star hr hs hb hd hcard
    · exact hR.trans (by decide)
    · exact hB.trans (by decide)
  · exact hcap .third rfl

#print axioms relabel_remaining
#print axioms no_excluded

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureCases
