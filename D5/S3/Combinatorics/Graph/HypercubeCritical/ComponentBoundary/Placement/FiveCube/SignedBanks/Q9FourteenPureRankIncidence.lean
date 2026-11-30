/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureRankIncidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three incidence equalities from a rank-one transverse support contradict cubic capacity. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureIncidenceRows

/-! The red centre and leaves of the rank-one support have equal chosen counts.
Both three-direction exterior receivers have the same opposite count. The
existing direction-resolved incidence constraints then give an exact contradiction. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureRankIncidence

open Finset
open Q9MonochromaticProfiles (Mask)
open Q9OneEmptyColourProfile (ColourProfile Admissible)
open Q9FourteenPureIncidenceRows (Exterior)
open Q9OneEmptyColourRows (Variable value)
open Q9IntegerProfileReplay (Row lhs Refutation)
open private linearRow lhs_linear calcValue from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourRows

def pureColours : Bool → Finset Mask
  | false => {2, 5, 6, 9, 10, 12, 13, 14, 15}
  | true => {1, 4, 7, 8, 11}

structure RankCounts (K : ColourProfile) : Prop where
  centre : (K.side true).chosen 1 = (K.side true).chosen 4
  receiver5 : (K.side true).opposite 5 = (K.side true).chosen 1
  receiver9 : (K.side true).opposite 9 = (K.side true).chosen 1

private inductive Rule where
  | base (row : Q9FourteenPureIncidenceRows.Rule)
  | rank_centre (upper : Bool)
  | rank_receiver5 (upper : Bool)
  | rank_receiver9 (upper : Bool)

private def equalityRow (a b : Variable) (upper : Bool) : Row 225 :=
  if upper then linearRow [(a, 1), (b, -1)] 0 else linearRow [(a, -1), (b, 1)] 0

private theorem equality_valid (K : ColourProfile) (a b : Variable) (u : Bool)
    (h : a.mass K = b.mass K) : lhs (value K) (equalityRow a b u) ≤ 0 := by
  cases u <;> simp only [equalityRow, Bool.false_eq_true, if_false, if_true, lhs_linear,
      calcValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h] <;> omega

private def Rule.row : Rule → Row 225
  | .base r => r.row
  | .rank_centre u => equalityRow (.side true (.chosen 1)) (.side true (.chosen 4)) u
  | .rank_receiver5 u => equalityRow (.side true (.opposite 5)) (.side true (.chosen 1)) u
  | .rank_receiver9 u => equalityRow (.side true (.opposite 9)) (.side true (.chosen 1)) u

private def Rule.allowed : Rule → Bool
  | .base r => r.allowed pureColours ∅
  | _ => true

private theorem Rule.valid {K : ColourProfile} (h : Admissible K pureColours ∅)
    (he : Exterior K pureColours ∅) (hRank : RankCounts K) (r : Rule)
    (hok : r.allowed = true) : lhs (value K) r.row ≤ r.row.rhs := by
  cases r with
  | base r => exact r.valid h he hok
  | rank_centre u =>
    cases u <;> exact equality_valid K _ _ _ hRank.centre
  | rank_receiver5 u =>
    cases u <;> exact equality_valid K _ _ _ hRank.receiver5
  | rank_receiver9 u =>
    cases u <;> exact equality_valid K _ _ _ hRank.receiver9

private def certificate : List (Rule × ℕ) := [
  (.base (.base (.union (.occupancy 2))), 2916),
  (.base (.base (.union (.exposedScore 2))), 72),
  (.base (.base (.union (.overlap 2 2))), 144),
  (.base (.base (.union (.overlap 2 3))), 144),
  (.base (.base (.union (.occupancy 6))), 2988),
  (.base (.base (.union (.overlap 8 1))), 223),
  (.base (.base (.union (.occupancy 10))), 581),
  (.base (.base (.union (.overlap 11 0))), 2184),
  (.base (.base (.union (.overlap 12 0))), 552),
  (.base (.base (.union (.overlap 13 0))), 396),
  (.base (.base (.union (.overlap 13 1))), 396),
  (.base (.base (.union (.overlap 13 2))), 216),
  (.base (.base (.union (.overlap 13 3))), 216),
  (.base (.base (.union (.occupancy 14))), 3240),
  (.base (.base (.union (.overlap 14 2))), 108),
  (.base (.base (.union (.overlap 14 3))), 108),
  (.base (.base (.union (.overlap 15 1))), 1500),
  (.base (.base (.union (.directionTotal 0 true))), 816),
  (.base (.base (.union (.directionTotal 1 true))), 816),
  (.base (.base (.union (.degree 0 false true))), 132),
  (.base (.base (.union (.degree 1 false true))), 70),
  (.base (.base (.union (.degree 2 true true))), 972),
  (.base (.base (.union (.degree 3 false true))), 132),
  (.base (.base (.union (.degree 4 false true))), 132),
  (.base (.base (.union (.degree 6 true true))), 1080),
  (.base (.base (.union (.degree 7 false true))), 132),
  (.base (.base (.union (.degree 8 false true))), 132),
  (.base (.base (.union (.degree 10 true true))), 1080),
  (.base (.base (.union (.degree 11 false true))), 132),
  (.base (.base (.union (.degree 12 true true))), 132),
  (.base (.base (.union (.degree 13 true true))), 684),
  (.base (.base (.union (.degree 14 true true))), 1080),
  (.base (.base (.union (.degree 15 true true))), 132),
  (.base (.base (.union (.mixedUpper 0))), 6616),
  (.base (.base (.union (.mixedUpper 3))), 6616),
  (.base (.base (.mixedSkew false 0)), 112),
  (.base (.base (.degree false 0 false true)), 48),
  (.base (.base (.zero false 1)), 9684),
  (.base (.base (.degree false 1 false true)), 1058),
  (.base (.base (.edgeTarget false 2 0)), 144),
  (.base (.base (.edgeTarget false 2 1)), 144),
  (.base (.base (.mixedSkew false 3)), 112),
  (.base (.base (.degree false 3 false true)), 48),
  (.base (.base (.zero false 4)), 7164),
  (.base (.base (.degree false 4 false true)), 156),
  (.base (.base (.exposedForeign false 5)), 2160),
  (.base (.base (.degree false 5 true true)), 792),
  (.base (.base (.edgeTarget false 5 2)), 1680),
  (.base (.base (.edgeTarget false 6 0)), 288),
  (.base (.base (.crossChosen false 6 0)), 468),
  (.base (.base (.edgeTarget false 6 1)), 288),
  (.base (.base (.zero false 7)), 7164),
  (.base (.base (.degree false 7 false true)), 156),
  (.base (.base (.zero false 8)), 6941),
  (.base (.base (.degree false 8 false true)), 156),
  (.base (.base (.exposedForeign false 9)), 2160),
  (.base (.base (.degree false 9 true true)), 792),
  (.base (.base (.edgeTarget false 9 3)), 1680),
  (.base (.base (.edgeTarget false 10 0)), 288),
  (.base (.base (.crossChosen false 10 0)), 2875),
  (.base (.base (.edgeTarget false 10 1)), 288),
  (.base (.base (.zero false 11)), 4980),
  (.base (.base (.degree false 11 false true)), 156),
  (.base (.base (.edgeTarget false 12 2)), 180),
  (.base (.base (.crossChosen false 12 2)), 5748),
  (.base (.base (.edgeTarget false 12 3)), 180),
  (.base (.base (.crossOpposite false 13 2)), 3420),
  (.base (.base (.edgeTarget false 15 2)), 180),
  (.base (.base (.crossChosen false 15 2)), 1669),
  (.base (.base (.edgeTarget false 15 3)), 180),
  (.base (.base (.crossChosen false 15 3)), 3131),
  (.base (.base (.total true (.direction 0) true)), 156),
  (.base (.base (.total true (.direction 1) true)), 156),
  (.base (.base (.exposedForeign true 1)), 186),
  (.base (.base (.degree true 1 true true)), 62),
  (.base (.base (.edgeTarget true 1 2)), 1166),
  (.base (.base (.edgeTarget true 1 3)), 1166),
  (.base (.base (.zero true 2)), 248),
  (.base (.base (.edgeSource true 2 2)), 108),
  (.base (.base (.edgeSource true 2 3)), 108),
  (.base (.base (.zero true 5)), 10040),
  (.base (.base (.degree true 5 false true)), 1236),
  (.base (.base (.zero true 6)), 608),
  (.base (.base (.edgeSource true 6 2)), 108),
  (.base (.base (.zero true 9)), 10040),
  (.base (.base (.degree true 9 false true)), 1236),
  (.base (.base (.zero true 10)), 3015),
  (.base (.base (.edgeSource true 10 3)), 108),
  (.base (.base (.zero true 12)), 6044),
  (.base (.base (.edgeSource true 12 2)), 132),
  (.base (.base (.edgeSource true 12 3)), 132),
  (.base (.base (.zero true 13)), 7460),
  (.base (.base (.edgeSource true 13 2)), 2004),
  (.base (.base (.edgeSource true 13 3)), 2004),
  (.base (.base (.zero true 14)), 248),
  (.base (.base (.edgeSource true 14 2)), 108),
  (.base (.base (.edgeSource true 14 3)), 108),
  (.base (.base (.zero true 15)), 5096),
  (.base (.base (.edgeSource true 15 2)), 132),
  (.base (.base (.edgeSource true 15 3)), 132),
  (.base (.transport true 7 4 true), 3129),
  (.base (.transport true 8 4 true), 757),
  (.base (.base (.union (.chosenTotal false))), 6300),
  (.base (.base (.union (.freeTotal false))), 132),
  (.base (.base (.union (.directionTotal 2 false))), 24),
  (.base (.base (.union (.directionTotal 3 false))), 24),
  (.base (.base (.union (.degree 2 false false))), 912),
  (.base (.base (.union (.degree 6 false false))), 948),
  (.base (.base (.union (.degree 10 false false))), 948),
  (.base (.base (.union (.degree 13 false false))), 552),
  (.base (.base (.union (.degree 14 false false))), 948),
  (.base (.base (.union (.nonnegative (.edge 0 1)))), 1968),
  (.base (.base (.union (.nonnegative (.edge 1 0)))), 1042),
  (.base (.base (.union (.nonnegative (.edge 1 1)))), 1042),
  (.base (.base (.union (.nonnegative (.edge 3 0)))), 1968),
  (.base (.base (.union (.nonnegative (.edge 4 1)))), 2184),
  (.base (.base (.union (.nonnegative (.edge 4 3)))), 132),
  (.base (.base (.union (.nonnegative (.edge 7 0)))), 2184),
  (.base (.base (.union (.nonnegative (.edge 7 3)))), 132),
  (.base (.base (.union (.nonnegative (.edge 8 1)))), 1961),
  (.base (.base (.union (.nonnegative (.edge 8 2)))), 132),
  (.base (.base (.union (.nonnegative (.edge 11 2)))), 132),
  (.base (.base (.union (.nonnegative (.edge 12 0)))), 948),
  (.base (.base (.union (.nonnegative (.edge 12 1)))), 1896),
  (.base (.base (.union (.nonnegative (.edge 15 0)))), 1896),
  (.base (.base (.degree false 0 true false)), 48),
  (.base (.base (.degree false 1 true false)), 996),
  (.base (.base (.degree false 3 true false)), 48),
  (.base (.base (.degree false 4 true false)), 156),
  (.base (.base (.degree false 5 false false)), 660),
  (.base (.base (.degree false 7 true false)), 156),
  (.base (.base (.degree false 8 true false)), 156),
  (.base (.base (.degree false 9 false false)), 660),
  (.base (.base (.degree false 11 true false)), 156),
  (.base (.base (.total true .chosen false)), 32),
  (.base (.base (.total true (.direction 2) false)), 108),
  (.base (.base (.total true (.direction 3) false)), 108),
  (.base (.base (.degree true 5 true false)), 1104),
  (.base (.base (.degree true 9 true false)), 1104),
  (.rank_centre false, 10614),
  (.rank_receiver5 false, 6682),
  (.rank_receiver9 false, 10102),
  (.base (.base (.nonnegative (.side false (.edge 1 0)))), 854),
  (.base (.base (.nonnegative (.side false (.edge 1 1)))), 854),
  (.base (.base (.nonnegative (.side false (.edge 1 2)))), 1896),
  (.base (.base (.nonnegative (.side false (.edge 1 3)))), 1896),
  (.base (.base (.nonnegative (.side false (.edge 4 0)))), 1896),
  (.base (.base (.nonnegative (.side false (.edge 4 2)))), 216),
  (.base (.base (.nonnegative (.side false (.edge 4 3)))), 264),
  (.base (.base (.nonnegative (.side false (.edge 6 3)))), 108),
  (.base (.base (.nonnegative (.side false (.edge 7 1)))), 1896),
  (.base (.base (.nonnegative (.side false (.edge 7 2)))), 216),
  (.base (.base (.nonnegative (.side false (.edge 7 3)))), 264),
  (.base (.base (.nonnegative (.side false (.edge 8 0)))), 1896),
  (.base (.base (.nonnegative (.side false (.edge 8 2)))), 264),
  (.base (.base (.nonnegative (.side false (.edge 8 3)))), 216),
  (.base (.base (.nonnegative (.side false (.edge 10 2)))), 108),
  (.base (.base (.nonnegative (.side false (.edge 11 1)))), 1896),
  (.base (.base (.nonnegative (.side false (.edge 11 2)))), 264),
  (.base (.base (.nonnegative (.side false (.edge 11 3)))), 216),
  (.base (.base (.nonnegative (.side true (.edge 0 0)))), 1166),
  (.base (.base (.nonnegative (.side true (.edge 0 1)))), 108),
  (.base (.base (.nonnegative (.side true (.edge 2 0)))), 60),
  (.base (.base (.nonnegative (.side true (.edge 2 1)))), 60),
  (.base (.base (.nonnegative (.side true (.edge 3 0)))), 108),
  (.base (.base (.nonnegative (.side true (.edge 3 1)))), 1166),
  (.base (.base (.nonnegative (.side true (.edge 5 0)))), 2208),
  (.base (.base (.nonnegative (.side true (.edge 5 1)))), 2208),
  (.base (.base (.nonnegative (.side true (.edge 5 2)))), 1166),
  (.base (.base (.nonnegative (.side true (.edge 5 3)))), 1788),
  (.base (.base (.nonnegative (.side true (.edge 6 0)))), 24),
  (.base (.base (.nonnegative (.side true (.edge 6 1)))), 24),
  (.base (.base (.nonnegative (.side true (.edge 9 0)))), 2208),
  (.base (.base (.nonnegative (.side true (.edge 9 1)))), 2208),
  (.base (.base (.nonnegative (.side true (.edge 9 2)))), 1788),
  (.base (.base (.nonnegative (.side true (.edge 9 3)))), 1166),
  (.base (.base (.nonnegative (.side true (.edge 10 0)))), 24),
  (.base (.base (.nonnegative (.side true (.edge 10 1)))), 24),
  (.base (.base (.nonnegative (.side true (.edge 12 0)))), 156),
  (.base (.base (.nonnegative (.side true (.edge 12 1)))), 156),
  (.base (.base (.nonnegative (.side true (.edge 13 0)))), 156),
  (.base (.base (.nonnegative (.side true (.edge 13 1)))), 156),
  (.base (.base (.nonnegative (.side true (.edge 14 0)))), 156),
  (.base (.base (.nonnegative (.side true (.edge 14 1)))), 156),
  (.base (.base (.nonnegative (.side true (.edge 15 0)))), 156),
  (.base (.base (.nonnegative (.side true (.edge 15 1)))), 156),
]

private def rows : List (Row 225) := certificate.map fun entry => entry.1.row

private def combination : Refutation 225 :=
  .combination (certificate.zipIdx.map fun (entry, i) => (i, entry.2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checked :
    certificate.all (fun entry => entry.1.allowed) &&
      (Q9IntegerProfileReplay.check rows combination) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
/-- The rank-one red layout violates the exact incidence and capacity constraints. -/
theorem excludes {K : ColourProfile} (h : Admissible K pureColours ∅)
    (he : Exterior K pureColours ∅) (hRank : RankCounts K) : False := by
  obtain ⟨hv, hc⟩ := Bool.and_eq_true_iff.mp checked
  apply Q9IntegerProfileReplay.false_of_checked (value K) rows combination hc
  intro row hrow
  obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hrow
  exact entry.1.valid h he hRank (List.all_eq_true.mp hv entry hm)

#print axioms excludes

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureRankIncidence
