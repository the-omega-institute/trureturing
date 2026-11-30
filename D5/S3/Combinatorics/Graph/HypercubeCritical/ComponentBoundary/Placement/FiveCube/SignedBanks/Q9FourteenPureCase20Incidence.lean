/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureCase20Incidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The shared chosen slots at three sources force incompatible cubic incidence totals. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureIncidenceRows

/-! On the blue support of case twenty, three chosen banks have the same
free words. The opposite column of their common exterior bank is their
intersection. These count equalities contradict exact incidence bounds. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase20Incidence

open Finset
open Q9MonochromaticProfiles (Mask)
open Q9OneEmptyColourProfile (ColourProfile Admissible)
open Q9FourteenPureIncidenceRows (Exterior)
open Q9OneEmptyColourRows (Variable value)
open Q9IntegerProfileReplay (Row lhs Refutation)
open private linearRow lhs_linear calcValue from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourRows

def pureColours : Bool → Finset Mask
  | false => {2, 6, 8, 9, 11, 12, 15}
  | true => {1, 4, 5, 7, 10, 13, 14}

structure RankCounts (K : ColourProfile) : Prop where
  centre : (K.side false).chosen 9 = (K.side false).chosen 0
  receiver5 : (K.side false).opposite 1 = (K.side false).chosen 0

private inductive Rule where
  | base (row : Q9FourteenPureIncidenceRows.Rule)
  | rank_centre (upper : Bool)
  | rank_receiver5 (upper : Bool)

private def equalityRow (a b : Variable) (upper : Bool) : Row 225 :=
  if upper then linearRow [(a, 1), (b, -1)] 0 else linearRow [(a, -1), (b, 1)] 0

private theorem equality_valid (K : ColourProfile) (a b : Variable) (u : Bool)
    (h : a.mass K = b.mass K) : lhs (value K) (equalityRow a b u) ≤ 0 := by
  cases u <;> simp only [equalityRow, Bool.false_eq_true, if_false, if_true, lhs_linear,
      calcValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h] <;> omega

private def Rule.row : Rule → Row 225
  | .base r => r.row
  | .rank_centre u => equalityRow (.side false (.chosen 9)) (.side false (.chosen 0)) u
  | .rank_receiver5 u => equalityRow (.side false (.opposite 1)) (.side false (.chosen 0)) u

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

private def certificate : List (Rule × ℕ) := [
  (.base (.base (.union (.mixedJoint 0))), 1788),
  (.base (.base (.union (.occupancy 1))), 4932),
  (.base (.base (.union (.occupancy 2))), 3132),
  (.base (.base (.union (.overlap 2 0))), 1932),
  (.base (.base (.union (.overlap 2 1))), 1932),
  (.base (.base (.union (.overlap 2 2))), 288),
  (.base (.base (.union (.mixedJoint 3))), 1788),
  (.base (.base (.union (.occupancy 4))), 3861),
  (.base (.base (.union (.occupancy 5))), 4932),
  (.base (.base (.union (.occupancy 6))), 3444),
  (.base (.base (.union (.overlap 6 0))), 1071),
  (.base (.base (.union (.overlap 6 1))), 1071),
  (.base (.base (.union (.occupancy 7))), 3861),
  (.base (.base (.union (.occupancy 8))), 4728),
  (.base (.base (.union (.overlap 8 1))), 288),
  (.base (.base (.union (.overlap 8 2))), 288),
  (.base (.base (.union (.overlap 8 3))), 780),
  (.base (.base (.union (.occupancy 11))), 4728),
  (.base (.base (.union (.overlap 11 0))), 288),
  (.base (.base (.union (.overlap 11 2))), 288),
  (.base (.base (.union (.overlap 11 3))), 780),
  (.base (.base (.union (.occupancy 12))), 3240),
  (.base (.base (.union (.occupancy 13))), 4728),
  (.base (.base (.union (.overlap 13 0))), 216),
  (.base (.base (.union (.overlap 13 1))), 216),
  (.base (.base (.union (.occupancy 14))), 720),
  (.base (.base (.union (.overlap 14 0))), 1416),
  (.base (.base (.union (.overlap 14 1))), 1416),
  (.base (.base (.union (.overlap 14 2))), 288),
  (.base (.base (.union (.overlap 14 3))), 132),
  (.base (.base (.union (.occupancy 15))), 3240),
  (.base (.base (.union (.degree 0 true true))), 60),
  (.base (.base (.union (.degree 2 false true))), 440),
  (.base (.base (.union (.degree 3 true true))), 60),
  (.base (.base (.union (.degree 4 true true))), 204),
  (.base (.base (.union (.degree 5 true true))), 204),
  (.base (.base (.union (.degree 6 false true))), 296),
  (.base (.base (.union (.degree 7 true true))), 204),
  (.base (.base (.union (.degree 8 false true))), 8),
  (.base (.base (.union (.degree 10 false true))), 1200),
  (.base (.base (.union (.degree 11 false true))), 8),
  (.base (.base (.union (.degree 12 true true))), 216),
  (.base (.base (.union (.degree 14 false true))), 1200),
  (.base (.base (.union (.degree 15 true true))), 216),
  (.base (.base (.union (.mixedUpper 0))), 8616),
  (.base (.base (.union (.mixedUpper 3))), 3240),
  (.base (.base (.total false (.direction 0) true)), 1432),
  (.base (.base (.total false (.direction 1) true)), 1432),
  (.base (.base (.total false (.direction 3) true)), 712),
  (.base (.base (.degree false 0 false true)), 84),
  (.base (.base (.edgeTarget false 0 0)), 780),
  (.base (.base (.zero false 1)), 8952),
  (.base (.base (.degree false 1 false true)), 2440),
  (.base (.base (.exposedForeign false 2)), 300),
  (.base (.base (.degree false 3 false true)), 84),
  (.base (.base (.edgeTarget false 3 1)), 780),
  (.base (.base (.zero false 4)), 2523),
  (.base (.base (.zero false 5)), 3808),
  (.base (.base (.edgeSource false 5 2)), 2356),
  (.base (.base (.edgeTarget false 6 3)), 288),
  (.base (.base (.crossChosen false 6 3)), 1866),
  (.base (.base (.zero false 7)), 2523),
  (.base (.base (.degree false 8 true true)), 136),
  (.base (.base (.crossOpposite false 8 1)), 72),
  (.base (.base (.crossOpposite false 8 3)), 432),
  (.base (.base (.degree false 9 false true)), 1584),
  (.base (.base (.zero false 10)), 10452),
  (.base (.base (.degree false 10 false true)), 96),
  (.base (.base (.degree false 11 true true)), 136),
  (.base (.base (.crossOpposite false 11 0)), 72),
  (.base (.base (.crossOpposite false 11 3)), 432),
  (.base (.base (.degree false 12 true true)), 64),
  (.base (.base (.crossChosen false 12 0)), 384),
  (.base (.base (.crossChosen false 12 1)), 1461),
  (.base (.base (.crossChosen false 12 3)), 1071),
  (.base (.base (.zero false 13)), 2860),
  (.base (.base (.degree false 13 false true)), 8),
  (.base (.base (.degree false 13 true true)), 136),
  (.base (.base (.edgeSource false 13 2)), 1432),
  (.base (.base (.zero false 14)), 6912),
  (.base (.base (.degree false 14 false true)), 240),
  (.base (.base (.degree false 15 true true)), 64),
  (.base (.base (.crossChosen false 15 0)), 1845),
  (.base (.base (.crossChosen false 15 3)), 1071),
  (.base (.base (.degree true 0 true true)), 144),
  (.base (.base (.edgeTarget true 0 1)), 1200),
  (.base (.base (.edgeTarget true 0 3)), 408),
  (.base (.base (.degree true 1 true true)), 204),
  (.base (.base (.edgeTarget true 1 3)), 408),
  (.base (.base (.zero true 2)), 3120),
  (.base (.base (.degree true 2 false true)), 712),
  (.base (.base (.edgeSource true 2 0)), 576),
  (.base (.base (.edgeSource true 2 1)), 576),
  (.base (.base (.edgeSource true 2 3)), 252),
  (.base (.base (.degree true 3 true true)), 144),
  (.base (.base (.edgeTarget true 3 0)), 1200),
  (.base (.base (.edgeTarget true 3 3)), 408),
  (.base (.base (.edgeTarget true 4 1)), 1068),
  (.base (.base (.edgeTarget true 4 3)), 192),
  (.base (.base (.edgeTarget true 5 3)), 408),
  (.base (.base (.zero true 6)), 3225),
  (.base (.base (.degree true 6 false true)), 571),
  (.base (.base (.edgeSource true 6 2)), 129),
  (.base (.base (.edgeSource true 6 3)), 537),
  (.base (.base (.edgeTarget true 7 0)), 1068),
  (.base (.base (.edgeTarget true 7 3)), 192),
  (.base (.base (.zero true 8)), 1800),
  (.base (.base (.edgeSource true 8 1)), 1480),
  (.base (.base (.edgeSource true 8 2)), 64),
  (.base (.base (.edgeSource true 8 3)), 772),
  (.base (.base (.zero true 9)), 5544),
  (.base (.base (.zero true 11)), 1800),
  (.base (.base (.edgeSource true 11 0)), 1480),
  (.base (.base (.edgeSource true 11 2)), 64),
  (.base (.base (.edgeSource true 11 3)), 772),
  (.base (.base (.zero true 12)), 3504),
  (.base (.base (.edgeSource true 12 1)), 1200),
  (.base (.base (.edgeTarget true 14 2)), 288),
  (.base (.base (.zero true 15)), 3504),
  (.base (.base (.edgeSource true 15 0)), 1200),
  (.base (.transport true 10 0 true), 7260),
  (.base (.transport true 10 3 true), 1884),
  (.base (.outside true 9), 4728),
  (.rank_centre true, 11316),
  (.base (.base (.union (.chosenTotal false))), 5544),
  (.base (.base (.union (.oppositeTotal false))), 4320),
  (.base (.base (.union (.degree 2 true false))), 296),
  (.base (.base (.union (.degree 4 false false))), 60),
  (.base (.base (.union (.degree 5 false false))), 60),
  (.base (.base (.union (.degree 6 true false))), 152),
  (.base (.base (.union (.degree 7 false false))), 60),
  (.base (.base (.union (.degree 10 true false))), 1152),
  (.base (.base (.union (.degree 14 true false))), 1200),
  (.base (.base (.union (.nonnegative (.edge 10 0)))), 1200),
  (.base (.base (.union (.nonnegative (.edge 10 1)))), 1200),
  (.base (.base (.total false .chosen false)), 1020),
  (.base (.base (.total false .free false)), 144),
  (.base (.base (.degree false 1 true false)), 2296),
  (.base (.base (.degree false 9 true false)), 1440),
  (.base (.base (.degree false 12 false false)), 136),
  (.base (.base (.degree false 14 true false)), 96),
  (.base (.base (.degree false 15 false false)), 136),
  (.base (.base (.total true (.direction 3) false)), 204),
  (.base (.base (.degree true 0 false false)), 204),
  (.base (.base (.degree true 1 false false)), 204),
  (.base (.base (.degree true 2 true false)), 700),
  (.base (.base (.degree true 3 false false)), 204),
  (.base (.base (.degree true 4 false false)), 144),
  (.base (.base (.degree true 5 false false)), 144),
  (.base (.base (.degree true 6 true false)), 712),
  (.base (.base (.degree true 7 false false)), 144),
  (.base (.base (.degree true 10 true false)), 48),
  (.rank_receiver5 false, 5940),
  (.base (.base (.nonnegative (.side false (.edge 0 1)))), 1220),
  (.base (.base (.nonnegative (.side false (.edge 0 2)))), 288),
  (.base (.base (.nonnegative (.side false (.edge 0 3)))), 932),
  (.base (.base (.nonnegative (.side false (.edge 1 0)))), 3932),
  (.base (.base (.nonnegative (.side false (.edge 1 1)))), 3932),
  (.base (.base (.nonnegative (.side false (.edge 1 2)))), 2644),
  (.base (.base (.nonnegative (.side false (.edge 1 3)))), 1712),
  (.base (.base (.nonnegative (.side false (.edge 3 0)))), 1220),
  (.base (.base (.nonnegative (.side false (.edge 3 2)))), 288),
  (.base (.base (.nonnegative (.side false (.edge 3 3)))), 932),
  (.base (.base (.nonnegative (.side false (.edge 4 0)))), 1576),
  (.base (.base (.nonnegative (.side false (.edge 4 1)))), 1220),
  (.base (.base (.nonnegative (.side false (.edge 4 3)))), 932),
  (.base (.base (.nonnegative (.side false (.edge 5 0)))), 1576),
  (.base (.base (.nonnegative (.side false (.edge 5 1)))), 1576),
  (.base (.base (.nonnegative (.side false (.edge 5 3)))), 788),
  (.base (.base (.nonnegative (.side false (.edge 6 0)))), 861),
  (.base (.base (.nonnegative (.side false (.edge 6 1)))), 861),
  (.base (.base (.nonnegative (.side false (.edge 7 0)))), 1220),
  (.base (.base (.nonnegative (.side false (.edge 7 1)))), 1576),
  (.base (.base (.nonnegative (.side false (.edge 7 3)))), 932),
  (.base (.base (.nonnegative (.side false (.edge 9 0)))), 3152),
  (.base (.base (.nonnegative (.side false (.edge 9 1)))), 3152),
  (.base (.base (.nonnegative (.side false (.edge 9 2)))), 1720),
  (.base (.base (.nonnegative (.side false (.edge 10 0)))), 1664),
  (.base (.base (.nonnegative (.side false (.edge 10 1)))), 1664),
  (.base (.base (.nonnegative (.side false (.edge 10 3)))), 1712),
  (.base (.base (.nonnegative (.side false (.edge 12 0)))), 1432),
  (.base (.base (.nonnegative (.side false (.edge 12 3)))), 780),
  (.base (.base (.nonnegative (.side false (.edge 13 0)))), 1504),
  (.base (.base (.nonnegative (.side false (.edge 13 1)))), 1504),
  (.base (.base (.nonnegative (.side false (.edge 13 3)))), 924),
  (.base (.base (.nonnegative (.side false (.edge 14 0)))), 1736),
  (.base (.base (.nonnegative (.side false (.edge 14 1)))), 1736),
  (.base (.base (.nonnegative (.side false (.edge 14 3)))), 1868),
  (.base (.base (.nonnegative (.side false (.edge 15 1)))), 1432),
  (.base (.base (.nonnegative (.side false (.edge 15 3)))), 780),
  (.base (.base (.nonnegative (.side true (.free 2)))), 156),
  (.base (.base (.nonnegative (.side true (.free 6)))), 3),
  (.base (.base (.nonnegative (.side true (.free 8)))), 8),
  (.base (.base (.nonnegative (.side true (.free 11)))), 8),
  (.base (.base (.nonnegative (.side true (.free 12)))), 216),
  (.base (.base (.nonnegative (.side true (.free 15)))), 216),
  (.base (.base (.nonnegative (.side true (.edge 8 0)))), 8),
  (.base (.base (.nonnegative (.side true (.edge 11 1)))), 8),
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
/-- The common blue receiver violates the exact incidence and capacity constraints. -/
theorem excludes {K : ColourProfile} (h : Admissible K pureColours ∅)
    (he : Exterior K pureColours ∅) (hRank : RankCounts K) : False := by
  obtain ⟨hv, hc⟩ := Bool.and_eq_true_iff.mp checked
  apply Q9IntegerProfileReplay.false_of_checked (value K) rows combination hc
  intro row hrow
  obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp hrow
  exact entry.1.valid h he hRank (List.all_eq_true.mp hv entry hm)

#print axioms excludes

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureCase20Incidence
