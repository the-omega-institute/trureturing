import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureIncidenceRows

/-! Exact direction-resolved incidence contradictions for normalized
thirteen-pure layouts in the five-free-axis branch of the Q9 problem. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9ThirteenIncidencePilot

open Finset
open Q9MonochromaticProfiles (Mask)
open Q9OneEmptyColourProfile (ColourProfile Admissible)
open Q9FourteenPureIncidenceRows (Rule Exterior checked false_of_checked)

structure Layout where
  pure : Bool → Finset Mask
  empty : Finset Mask

private def cases : List (Layout × List (Rule × ℕ)) := [
  -- Representative 147
  (⟨(fun c => if c then ∅ else {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}),
     {0, 1, 2}⟩, [
    (.base (.zero true 0), 1),
    (.base (.zero true 1), 1),
    (.base (.zero true 2), 1),
    (.base (.zero true 3), 1),
    (.base (.zero true 4), 1),
    (.base (.zero true 5), 1),
    (.base (.zero true 6), 1),
    (.base (.zero true 7), 1),
    (.base (.zero true 8), 1),
    (.base (.zero true 9), 1),
    (.base (.zero true 10), 1),
    (.base (.zero true 11), 1),
    (.base (.zero true 12), 1),
    (.base (.zero true 13), 1),
    (.base (.zero true 14), 1),
    (.base (.zero true 15), 1),
    (.base (.total true .chosen false), 1),
    (.base (.directionBound true), 3),
  ]),
  -- Representative 148
  (⟨(fun c => if c then ∅ else {2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15}),
     {0, 1, 6}⟩, [
    (.base (.zero true 0), 1),
    (.base (.zero true 1), 1),
    (.base (.zero true 2), 1),
    (.base (.zero true 3), 1),
    (.base (.zero true 4), 1),
    (.base (.zero true 5), 1),
    (.base (.zero true 6), 1),
    (.base (.zero true 7), 1),
    (.base (.zero true 8), 1),
    (.base (.zero true 9), 1),
    (.base (.zero true 10), 1),
    (.base (.zero true 11), 1),
    (.base (.zero true 12), 1),
    (.base (.zero true 13), 1),
    (.base (.zero true 14), 1),
    (.base (.zero true 15), 1),
    (.base (.total true .chosen false), 1),
    (.base (.directionBound true), 3),
  ]),
  -- Representative 149
  (⟨(fun c => if c then ∅ else {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15}),
     {0, 1, 14}⟩, [
    (.base (.zero true 0), 1),
    (.base (.zero true 1), 1),
    (.base (.zero true 2), 1),
    (.base (.zero true 3), 1),
    (.base (.zero true 4), 1),
    (.base (.zero true 5), 1),
    (.base (.zero true 6), 1),
    (.base (.zero true 7), 1),
    (.base (.zero true 8), 1),
    (.base (.zero true 9), 1),
    (.base (.zero true 10), 1),
    (.base (.zero true 11), 1),
    (.base (.zero true 12), 1),
    (.base (.zero true 13), 1),
    (.base (.zero true 14), 1),
    (.base (.zero true 15), 1),
    (.base (.total true .chosen false), 1),
    (.base (.directionBound true), 3),
  ]),
  -- Representative 150
  (⟨(fun c => if c then ∅ else {1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}),
     {0, 3, 5}⟩, [
    (.base (.zero true 0), 1),
    (.base (.zero true 1), 1),
    (.base (.zero true 2), 1),
    (.base (.zero true 3), 1),
    (.base (.zero true 4), 1),
    (.base (.zero true 5), 1),
    (.base (.zero true 6), 1),
    (.base (.zero true 7), 1),
    (.base (.zero true 8), 1),
    (.base (.zero true 9), 1),
    (.base (.zero true 10), 1),
    (.base (.zero true 11), 1),
    (.base (.zero true 12), 1),
    (.base (.zero true 13), 1),
    (.base (.zero true 14), 1),
    (.base (.zero true 15), 1),
    (.base (.total true .chosen false), 1),
    (.base (.directionBound true), 3),
  ]),
  -- Representative 151
  (⟨(fun c => if c then {1, 8, 9, 11, 13} else {2, 4, 6, 7, 10, 12, 14, 15}),
     {0, 3, 5}⟩, [
    (.base (.union (.occupancy 1)), 1),
    (.base (.union (.occupancy 2)), 1),
    (.base (.union (.occupancy 4)), 1),
    (.base (.union (.occupancy 6)), 1),
    (.base (.union (.occupancy 7)), 1),
    (.base (.union (.occupancy 8)), 1),
    (.base (.union (.occupancy 9)), 1),
    (.base (.union (.occupancy 10)), 1),
    (.base (.union (.occupancy 11)), 1),
    (.base (.union (.occupancy 12)), 1),
    (.base (.union (.occupancy 13)), 1),
    (.base (.union (.occupancy 14)), 1),
    (.base (.union (.occupancy 15)), 1),
    (.base (.union (.emptyUpper 0)), 1),
    (.base (.union (.emptyUpper 3)), 1),
    (.base (.union (.emptyUpper 5)), 1),
    (.outside false 0, 1),
    (.outside false 3, 1),
    (.outside false 5, 1),
    (.outside true 0, 1),
    (.outside true 3, 1),
    (.outside true 5, 1),
    (.base (.union (.chosenTotal false)), 1),
    (.base (.union (.oppositeTotal false)), 1),
  ]),
  -- Representative 152
  (⟨(fun c => if c then ∅ else {1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15}),
     {0, 3, 12}⟩, [
    (.base (.zero true 0), 1),
    (.base (.zero true 1), 1),
    (.base (.zero true 2), 1),
    (.base (.zero true 3), 1),
    (.base (.zero true 4), 1),
    (.base (.zero true 5), 1),
    (.base (.zero true 6), 1),
    (.base (.zero true 7), 1),
    (.base (.zero true 8), 1),
    (.base (.zero true 9), 1),
    (.base (.zero true 10), 1),
    (.base (.zero true 11), 1),
    (.base (.zero true 12), 1),
    (.base (.zero true 13), 1),
    (.base (.zero true 14), 1),
    (.base (.zero true 15), 1),
    (.base (.total true .chosen false), 1),
    (.base (.directionBound true), 3),
  ]),
  -- Representative 153
  (⟨(fun c => if c then {7, 11, 13, 14, 15} else {1, 2, 4, 5, 6, 8, 9, 10}),
     {0, 3, 12}⟩, [
    (.base (.union (.occupancy 1)), 5),
    (.base (.union (.occupancy 2)), 5),
    (.base (.union (.occupancy 4)), 5),
    (.base (.union (.occupancy 5)), 5),
    (.base (.union (.occupancy 6)), 5),
    (.base (.union (.occupancy 7)), 5),
    (.base (.union (.occupancy 8)), 5),
    (.base (.union (.occupancy 9)), 5),
    (.base (.union (.occupancy 10)), 5),
    (.base (.union (.occupancy 11)), 5),
    (.base (.union (.occupancy 13)), 5),
    (.base (.union (.occupancy 14)), 5),
    (.base (.union (.occupancy 15)), 5),
    (.base (.union (.emptyUpper 0)), 5),
    (.base (.union (.emptyUpper 3)), 5),
    (.base (.union (.emptyUpper 12)), 5),
    (.base (.freeOpposite 0), 1),
    (.outside false 3, 5),
    (.outside false 12, 5),
    (.outside true 3, 5),
    (.outside true 12, 5),
    (.base (.union (.chosenTotal false)), 5),
    (.base (.union (.oppositeTotal false)), 5),
    (.base (.union (.nonnegative (.free 0))), 1),
  ]),
  -- Representative 154
  (⟨(fun c => if c then ∅ else {1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15}),
     {0, 3, 13}⟩, [
    (.base (.zero true 0), 1),
    (.base (.zero true 1), 1),
    (.base (.zero true 2), 1),
    (.base (.zero true 3), 1),
    (.base (.zero true 4), 1),
    (.base (.zero true 5), 1),
    (.base (.zero true 6), 1),
    (.base (.zero true 7), 1),
    (.base (.zero true 8), 1),
    (.base (.zero true 9), 1),
    (.base (.zero true 10), 1),
    (.base (.zero true 11), 1),
    (.base (.zero true 12), 1),
    (.base (.zero true 13), 1),
    (.base (.zero true 14), 1),
    (.base (.zero true 15), 1),
    (.base (.total true .chosen false), 1),
    (.base (.directionBound true), 3),
  ]),
  -- Representative 20
  (⟨(fun c => if c then {5, 8, 11} else {1, 2, 4, 6, 7, 9, 10, 12, 14, 15}),
     ∅⟩, [
    (.base (.mixedSkew true 0), 2),
    (.base (.zero true 1), 2),
    (.base (.zero true 2), 2),
    (.base (.mixedSkew true 3), 1),
    (.base (.zero true 4), 2),
    (.base (.zero true 6), 2),
    (.base (.zero true 7), 2),
    (.base (.zero true 9), 2),
    (.base (.zero true 10), 2),
    (.base (.zero true 12), 2),
    (.base (.chosenMixed true 13 true), 6),
    (.base (.zero true 14), 2),
    (.base (.zero true 15), 2),
    (.transport true 5 0 true, 2),
    (.base (.chosenMixed false 0 false), 2),
    (.base (.chosenMixed false 3 false), 1),
    (.base (.total true .chosen false), 2),
    (.transport true 13 8 false, 2),
    (.transport true 13 11 false, 2),
    (.base (.directionBound true), 6),
  ]),
  -- Representative 166
  (⟨(fun c => if c then {3, 6, 10} else {4, 5, 7, 8, 9, 11, 12, 13, 14, 15}),
     {1}⟩, [
    (.base (.chosenMixed true 0 true), 8),
    (.base (.zero true 1), 2),
    (.base (.mixedSkew true 2), 1),
    (.base (.zero true 4), 2),
    (.base (.zero true 5), 2),
    (.base (.zero true 7), 2),
    (.base (.zero true 8), 2),
    (.base (.zero true 9), 2),
    (.base (.zero true 11), 2),
    (.base (.zero true 12), 2),
    (.base (.zero true 13), 2),
    (.base (.zero true 14), 2),
    (.base (.zero true 15), 2),
    (.transport true 6 0 true, 2),
    (.transport true 10 0 true, 2),
    (.base (.chosenMixed false 2 false), 1),
    (.base (.total true .chosen false), 2),
    (.transport true 0 3 false, 2),
    (.base (.directionBound true), 6),
  ]),
]

def layouts : List Layout := cases.map Prod.fst

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
private theorem checks : cases.all (fun e => checked e.1.pure e.1.empty e.2) = true := by
  decide +kernel

/-- The degree, edge-capacity, and transport rows contradict the required total
for each layout in this batch. The particular linear combination is checked in Lean. -/
theorem excludes {P : Layout} (hp : P ∈ layouts) {K : ColourProfile}
    (h : Admissible K P.pure P.empty) (he : Exterior K P.pure P.empty) : False := by
  obtain ⟨⟨Q, cert⟩, hcase, rfl⟩ := List.mem_map.mp hp
  exact false_of_checked h he cert (List.all_eq_true.mp checks (Q, cert) hcase)

#print axioms excludes

end Q9ThirteenIncidencePilot
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
