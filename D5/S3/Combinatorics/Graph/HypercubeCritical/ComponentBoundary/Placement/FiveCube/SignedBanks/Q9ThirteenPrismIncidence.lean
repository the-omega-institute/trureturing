import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureIncidenceRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCandidate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenPrismCentres

/-! The two saturated red centres have neither free edges nor edges in the
transverse direction joining the centres. With those four zero rows, the
existing population and incidence bounds contradict the Case 38 layout. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPrismIncidence

open Finset
open Q9MonochromaticProfiles (Mask)
open Q9OneEmptyColourProfile (ColourProfile Admissible)
open Q9OneEmptyColourRows (Variable value)
open Q9FourteenPureIncidenceRows (Exterior)
open Q9IntegerProfileReplay (Row lhs Refutation)
open BalancedCriticalSpectrum (Q flip)
open Q9MonochromaticProfiles (cubeMask)
open Q9ChosenBankTransport (chosenSupport transverse)
open Q9TransverseEdgeProfile (bank mem_bank transverseEdgeCount transverseEdgeCount_eq_card_filter)
open Q9InactiveContactFibre (freeEdges)
open Q9FourteenPureIncidenceRows (support)
open Q9FourteenPureCandidate (Candidate)
open BalancedCubeComponentBoundary (mem_directions)
open Q9ThirteenPrismSymmetry (prism directions_of_prism_centre)
open private freeAxis from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9AnyTransverseStar
open private linearRow lhs_linear calcValue from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourRows

/-- The Case 38 assignment of colours to the thirteen pure banks. -/
def pure : Bool → Finset Mask
  | false => {2, 4, 6, 7, 10, 12, 14, 15}
  | true => {1, 8, 9, 11, 13}

private inductive Rule where
  | base (r : Q9FourteenPureIncidenceRows.Rule)
  | centerFree (p : Mask)
  | centerAxial (p : Mask)

private def Rule.row : Rule → Row 225
  | .base r => r.row
  | .centerFree p => linearRow [(.side true (.free p), 1)] 0
  | .centerAxial p => linearRow [(.side true (.edge p 3), 1)] 0

private def Rule.allowed : Rule → Bool
  | .base r => r.allowed pure ∅
  | .centerFree p | .centerAxial p => decide (p ∈ ({1, 9} : Finset Mask))

private def certificate : List (Rule × ℕ) := [
    (.base (.base (.union (.mixedJoint 0))), 15),
    (.base (.base (.union (.occupancy 2))), 18),
    (.base (.base (.union (.mixedJoint 3))), 15),
    (.base (.base (.union (.occupancy 4))), 18),
    (.base (.base (.union (.mixedJoint 5))), 15),
    (.base (.base (.union (.occupancy 6))), 18),
    (.base (.base (.union (.occupancy 7))), 18),
    (.base (.base (.union (.occupancy 8))), 15),
    (.base (.base (.union (.overlap 8 1))), 3),
    (.base (.base (.union (.overlap 8 2))), 6),
    (.base (.base (.union (.occupancy 10))), 9),
    (.base (.base (.union (.occupancy 11))), 15),
    (.base (.base (.union (.overlap 11 0))), 6),
    (.base (.base (.union (.overlap 11 2))), 3),
    (.base (.base (.union (.occupancy 12))), 9),
    (.base (.base (.union (.occupancy 13))), 15),
    (.base (.base (.union (.overlap 13 0))), 3),
    (.base (.base (.union (.overlap 13 1))), 3),
    (.base (.base (.union (.occupancy 14))), 18),
    (.base (.base (.union (.occupancy 15))), 12),
    (.base (.base (.union (.degree 0 false true))), 3),
    (.base (.base (.union (.degree 2 true true))), 3),
    (.base (.base (.union (.degree 3 false true))), 3),
    (.base (.base (.union (.degree 4 true true))), 3),
    (.base (.base (.union (.degree 5 false true))), 3),
    (.base (.base (.union (.degree 6 true true))), 3),
    (.base (.base (.union (.degree 7 true true))), 3),
    (.base (.base (.union (.degree 8 false true))), 3),
    (.base (.base (.union (.degree 10 true true))), 3),
    (.base (.base (.union (.degree 11 false true))), 3),
    (.base (.base (.union (.degree 12 true true))), 3),
    (.base (.base (.union (.degree 13 false true))), 3),
    (.base (.base (.union (.degree 14 true true))), 3),
    (.base (.base (.union (.degree 15 true true))), 3),
    (.base (.base (.mixedForeign false 0)), 1),
    (.base (.base (.edgeSource false 0 0)), 3),
    (.base (.base (.zero false 1)), 36),
    (.base (.base (.degree false 1 false true)), 6),
    (.base (.base (.edgeTarget false 2 0)), 3),
    (.base (.base (.edgeTarget false 2 1)), 3),
    (.base (.base (.mixedForeign false 3)), 1),
    (.base (.base (.edgeSource false 3 1)), 3),
    (.base (.base (.edgeTarget false 4 0)), 3),
    (.base (.base (.edgeTarget false 4 2)), 3),
    (.base (.base (.mixedForeign false 5)), 1),
    (.base (.base (.edgeSource false 5 2)), 3),
    (.base (.base (.edgeTarget false 7 1)), 3),
    (.base (.base (.edgeTarget false 7 2)), 3),
    (.base (.base (.zero false 8)), 6),
    (.base (.base (.edgeSource false 8 2)), 3),
    (.base (.base (.zero false 9)), 30),
    (.base (.base (.degree false 9 false true)), 3),
    (.base (.base (.edgeSource false 9 3)), 3),
    (.base (.base (.edgeTarget false 10 0)), 3),
    (.base (.base (.crossChosen false 10 0)), 3),
    (.base (.base (.edgeTarget false 10 1)), 3),
    (.base (.base (.crossChosen false 10 1)), 6),
    (.base (.base (.zero false 11)), 6),
    (.base (.base (.edgeSource false 11 0)), 3),
    (.base (.base (.edgeTarget false 12 0)), 3),
    (.base (.base (.crossChosen false 12 0)), 8),
    (.base (.base (.edgeTarget false 12 2)), 3),
    (.base (.base (.crossOpposite false 12 2)), 1),
    (.base (.base (.zero false 13)), 6),
    (.base (.base (.edgeTarget false 15 1)), 3),
    (.base (.base (.crossChosen false 15 1)), 1),
    (.base (.base (.crossOpposite false 15 1)), 1),
    (.base (.base (.edgeTarget false 15 2)), 3),
    (.base (.base (.crossChosen false 15 2)), 3),
    (.base (.base (.crossOpposite false 15 2)), 1),
    (.base (.base (.edgeTarget true 1 0)), 7),
    (.base (.base (.edgeTarget true 1 1)), 7),
    (.base (.base (.edgeTarget true 1 2)), 7),
    (.base (.base (.zero true 2)), 3),
    (.base (.base (.zero true 4)), 3),
    (.base (.base (.zero true 6)), 3),
    (.base (.base (.zero true 7)), 3),
    (.base (.base (.edgeTarget true 9 0)), 7),
    (.base (.base (.edgeTarget true 9 1)), 7),
    (.base (.base (.edgeTarget true 9 2)), 7),
    (.base (.base (.zero true 10)), 12),
    (.base (.base (.zero true 12)), 12),
    (.base (.base (.zero true 14)), 3),
    (.base (.base (.zero true 15)), 9),
    (.base (.outside false 9), 9),
    (.centerFree 1, 13),
    (.centerFree 9, 13),
    (.centerAxial 1, 13),
    (.centerAxial 9, 13),
    (.base (.base (.union (.chosenTotal false))), 18),
    (.base (.base (.union (.oppositeTotal false))), 9),
    (.base (.base (.union (.freeTotal false))), 3),
    (.base (.base (.union (.directionTotal 3 false))), 3),
    (.base (.base (.union (.degree 1 true false))), 3),
    (.base (.base (.union (.nonnegative (.edge 0 1)))), 3),
    (.base (.base (.union (.nonnegative (.edge 0 2)))), 3),
    (.base (.base (.union (.nonnegative (.edge 3 0)))), 3),
    (.base (.base (.union (.nonnegative (.edge 3 2)))), 3),
    (.base (.base (.union (.nonnegative (.edge 5 0)))), 3),
    (.base (.base (.union (.nonnegative (.edge 5 1)))), 3),
    (.base (.base (.total false (.direction 0) false)), 3),
    (.base (.base (.total false (.direction 1) false)), 3),
    (.base (.base (.total false (.direction 2) false)), 3),
    (.base (.base (.total true .chosen false)), 3),
    (.base (.base (.degree true 1 false false)), 7),
    (.base (.base (.degree true 9 false false)), 7),
    (.base (.base (.degree true 9 true false)), 3),
    (.base (.base (.nonnegative (.side false (.edge 1 0)))), 3),
    (.base (.base (.nonnegative (.side false (.edge 1 1)))), 3),
    (.base (.base (.nonnegative (.side false (.edge 1 2)))), 3),
    (.base (.base (.nonnegative (.side false (.edge 1 3)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 0 1)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 0 2)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 2 2)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 3 0)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 3 2)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 4 1)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 5 0)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 5 1)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 6 0)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 6 1)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 6 2)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 7 0)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 8 1)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 10 2)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 11 2)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 12 1)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 13 0)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 13 1)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 14 0)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 14 1)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 14 2)))), 3),
    (.base (.base (.nonnegative (.side true (.edge 15 0)))), 3)
  ]

private def rows : List (Row 225) := certificate.map fun entry => entry.1.row

private def combination : Refutation 225 :=
  .combination (certificate.zipIdx.map fun (entry, index) => (index, entry.2))

private theorem valid {K : ColourProfile} (h : Admissible K pure ∅)
    (hex : Exterior K pure ∅)
    (hfree : ∀ p ∈ ({1, 9} : Finset Mask), (K.side true).free p = 0)
    (haxial : ∀ p ∈ ({1, 9} : Finset Mask), (K.side true).edge p 3 = 0)
    (r : Rule) (hok : r.allowed = true) : lhs (value K) r.row ≤ r.row.rhs := by
  cases r with
  | base r => exact r.valid h hex hok
  | centerFree p =>
    have hz := hfree p (of_decide_eq_true hok)
    rw [Rule.row, lhs_linear]
    simp [calcValue, Variable.mass, Q9OneEmptyUnionRows.Atom.mass,
      linearRow, hz]
  | centerAxial p =>
    have hz := haxial p (of_decide_eq_true hok)
    rw [Rule.row, lhs_linear]
    simp [calcValue, Variable.mass, Q9OneEmptyUnionRows.Atom.mass,
      linearRow, hz]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem checked :
    certificate.all (fun entry => entry.1.allowed) &&
      Q9IntegerProfileReplay.check rows combination = true := by
  decide +kernel

set_option maxRecDepth 5000 in
/-- The synchronized prism layout is impossible once the two red centres
carry no free or centre-to-centre edges. -/
theorem no_profile {K : ColourProfile} (h : Admissible K pure ∅)
    (hex : Exterior K pure ∅)
    (hfree : ∀ p ∈ ({1, 9} : Finset Mask), (K.side true).free p = 0)
    (haxial : ∀ p ∈ ({1, 9} : Finset Mask), (K.side true).edge p 3 = 0) : False := by
  have hcert := checked
  rw [Bool.and_eq_true] at hcert
  obtain ⟨hvalid, hcheck⟩ := hcert
  apply Q9IntegerProfileReplay.false_of_checked (value K) rows combination hcheck
  intro row hr
  obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hr
  exact valid h hex hfree haxial entry.1 (List.all_eq_true.mp hvalid entry hm)

#print axioms no_profile

open Classical in
private theorem profile_obstruction {B R : Finset (Q 9)} (h : Candidate B R)
    (hB : chosenSupport B false = (support pure ∅ false).map cubeMask.toEmbedding)
    (hR : chosenSupport R false = (support pure ∅ true).map cubeMask.toEmbedding)
    (hsaturated : ∀ p ∈ ({1, 9} : Finset Mask), ∀ x ∈ R, x ∘ transverse = cubeMask p →
      ∀ i ∉ ({5, 6, 7} : Finset (Fin 9)), flip x i ∉ R) : False := by
  have hPure : ∀ c p, p ∈ pure c ↔ p ∈ support pure ∅ c ∧ p ∉ support pure ∅ (!c) := by
    decide +kernel
  have hEmpty : ∀ p, p ∈ (∅ : Finset Mask) ↔ p ∉ support pure ∅ false ∧ p ∉ support pure ∅ true := by
    decide +kernel
  obtain ⟨hprof, hex⟩ := h.profile hPure hEmpty hB hR
  refine no_profile hprof hex (fun p hp => ?_) (fun p hp => ?_)
  · change (freeEdges R (bank R transverse false (cubeMask p)) (univ.map freeAxis)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, i⟩ hi
    obtain ⟨hpair, hflip⟩ := mem_filter.mp hi
    obtain ⟨hx, hii⟩ := mem_product.mp hpair
    obtain ⟨hxR, _, hxp⟩ := mem_bank.mp hx
    have hfree : (univ.map freeAxis : Finset (Fin 9)) = {0, 1, 2, 3, 4} := by decide
    have hdisj : Disjoint ({0, 1, 2, 3, 4} : Finset (Fin 9)) {5, 6, 7} := by decide
    exact hsaturated p hp x hxR hxp i (disjoint_left.mp hdisj (hfree ▸ hii)) hflip
  · change transverseEdgeCount R transverse false (cubeMask p) 3 = 0
    rw [transverseEdgeCount_eq_card_filter, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxB, hflip⟩ := mem_filter.mp hx
    obtain ⟨hxR, _, hxp⟩ := mem_bank.mp hxB
    exact hsaturated p hp x hxR hxp (transverse 3) (by decide) hflip

open Classical in
/-- The Case 38 transverse orbit cannot occur in the normalized 258-vertex branch. -/
theorem no_prism {B R : Finset (Q 9)} (h : Candidate B R)
    (hB : chosenSupport B false = (support pure ∅ false).map cubeMask.toEmbedding)
    (hR : chosenSupport R false = prism.map cubeMask.toEmbedding) : False := by
  have hp : support pure ∅ true = prism := by decide +kernel
  apply profile_obstruction h hB (by simpa only [hp] using hR)
  intro p hp x hx hxword i hi hfi
  have hm : x ∘ transverse ∈ ({1, 9} : Finset Mask).map cubeMask.toEmbedding := by
    rw [hxword]
    exact mem_map.mpr ⟨p, hp, rfl⟩
  have hd := directions_of_prism_centre h.regularB h.balancedB hR hx hm
  have hi' := (mem_directions R x i).mpr hfi
  rw [hd] at hi'
  have haxes : ({transverse 0, transverse 1, transverse 2} : Finset (Fin 9)) =
      {5, 6, 7} := by decide
  exact hi (haxes ▸ hi')

#print axioms no_prism

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenPrismIncidence
