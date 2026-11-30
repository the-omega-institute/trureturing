/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureRays5
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact nonnegative linear combinations refute the indicated support layouts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureIncidenceRows

/-! Exact nonnegative linear combinations refute the indicated support layouts. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureRays5

open Finset
open Q9MonochromaticProfiles (Mask)
open Q9FourteenPureIncidenceRows

private def layout24 (c : Bool) : Finset Mask :=
  if c then {1, 5, 7, 9, 11, 12, 14} else {2, 4, 6, 8, 10, 13, 15}
private def empty24 : Finset Mask := ∅

private def certificate24 : List (Rule × ℕ) := [
  (.base (.union (.occupancy 1)), 18),
  (.base (.union (.target 1 1)), 9),
  (.base (.union (.occupancy 2)), 18),
  (.base (.union (.target 2 1)), 9),
  (.base (.union (.directionTotal 2 true)), 6),
  (.base (.union (.directionTotal 3 true)), 6),
  (.base (.union (.degree 0 false true)), 3),
  (.base (.union (.degree 3 false true)), 3),
  (.base (.union (.mixedUpper 0)), 110),
  (.base (.union (.mixedUpper 3)), 45),
  (.base (.edgeTarget false 0 0), 29),
  (.base (.zero false 1), 67),
  (.base (.edgeSource false 1 0), 35),
  (.base (.edgeSource false 1 1), 14),
  (.base (.edgeTarget false 1 1), 1),
  (.base (.degree false 2 true true), 6),
  (.base (.edgeTarget false 2 0), 62),
  (.base (.degree false 3 false true), 21),
  (.base (.edgeSource false 3 0), 2),
  (.base (.edgeTarget false 4 0), 34),
  (.base (.crossChosen false 4 0), 36),
  (.base (.zero false 5), 100),
  (.base (.degree false 5 false true), 2),
  (.base (.edgeSource false 5 0), 30),
  (.base (.edgeSource false 5 1), 28),
  (.base (.edgeTarget false 6 0), 62),
  (.base (.crossChosen false 6 0), 36),
  (.base (.zero false 7), 128),
  (.base (.degree false 7 false true), 30),
  (.base (.edgeSource false 7 0), 2),
  (.base (.edgeTarget false 8 0), 34),
  (.base (.crossChosen false 8 0), 36),
  (.base (.zero false 9), 100),
  (.base (.degree false 9 false true), 2),
  (.base (.edgeSource false 9 0), 30),
  (.base (.edgeSource false 9 1), 28),
  (.base (.edgeTarget false 10 0), 62),
  (.base (.crossChosen false 10 0), 36),
  (.base (.zero false 11), 128),
  (.base (.degree false 11 false true), 30),
  (.base (.edgeSource false 11 0), 2),
  (.base (.zero false 12), 76),
  (.base (.degree false 12 false true), 6),
  (.base (.edgeSource false 12 0), 22),
  (.base (.exposedForeign false 13), 12),
  (.base (.degree false 13 true true), 4),
  (.base (.edgeTarget false 13 0), 42),
  (.base (.zero false 14), 76),
  (.base (.degree false 14 false true), 6),
  (.base (.edgeSource false 14 0), 22),
  (.base (.exposedForeign false 15), 12),
  (.base (.degree false 15 true true), 4),
  (.base (.edgeTarget false 15 0), 42),
  (.base (.edgeTarget false 15 2), 28),
  (.base (.edgeTarget false 15 3), 28),
  (.base (.degree true 0 false true), 21),
  (.base (.edgeSource true 0 0), 2),
  (.base (.degree true 1 true true), 6),
  (.base (.edgeTarget true 1 0), 62),
  (.base (.zero true 2), 67),
  (.base (.edgeSource true 2 0), 35),
  (.base (.edgeSource true 2 1), 14),
  (.base (.edgeTarget true 2 1), 1),
  (.base (.edgeTarget true 3 0), 29),
  (.base (.zero true 4), 128),
  (.base (.degree true 4 false true), 30),
  (.base (.edgeSource true 4 0), 2),
  (.base (.edgeTarget true 5 0), 62),
  (.base (.zero true 6), 100),
  (.base (.degree true 6 false true), 2),
  (.base (.edgeSource true 6 0), 30),
  (.base (.edgeSource true 6 1), 28),
  (.base (.edgeTarget true 7 0), 34),
  (.base (.zero true 8), 128),
  (.base (.degree true 8 false true), 30),
  (.base (.edgeSource true 8 0), 2),
  (.base (.edgeTarget true 9 0), 62),
  (.base (.zero true 10), 100),
  (.base (.degree true 10 false true), 2),
  (.base (.edgeSource true 10 0), 30),
  (.base (.edgeSource true 10 1), 28),
  (.base (.edgeTarget true 11 0), 34),
  (.base (.exposedForeign true 12), 12),
  (.base (.degree true 12 true true), 4),
  (.base (.edgeTarget true 12 0), 42),
  (.base (.edgeTarget true 12 2), 28),
  (.base (.edgeTarget true 12 3), 28),
  (.base (.zero true 13), 76),
  (.base (.degree true 13 false true), 6),
  (.base (.edgeSource true 13 0), 22),
  (.base (.exposedForeign true 14), 12),
  (.base (.degree true 14 true true), 4),
  (.base (.edgeTarget true 14 0), 42),
  (.base (.zero true 15), 76),
  (.base (.degree true 15 false true), 6),
  (.base (.edgeSource true 15 0), 22),
  (.outside false 1, 11),
  (.outside false 5, 28),
  (.outside false 9, 28),
  (.outside true 2, 11),
  (.outside true 6, 28),
  (.outside true 10, 28),
  (.base (.union (.chosenTotal false)), 36),
  (.base (.union (.directionTotal 0 false)), 32),
  (.base (.union (.degree 0 true false)), 3),
  (.base (.union (.degree 3 true false)), 3),
  (.base (.union (.nonnegative (.edge 0 1))), 9),
  (.base (.union (.nonnegative (.edge 3 1))), 9),
  (.base (.union (.nonnegative (.edge 4 2))), 3),
  (.base (.union (.nonnegative (.edge 5 2))), 8),
  (.base (.union (.nonnegative (.edge 6 2))), 8),
  (.base (.union (.nonnegative (.edge 7 2))), 3),
  (.base (.union (.nonnegative (.edge 8 3))), 3),
  (.base (.union (.nonnegative (.edge 9 3))), 8),
  (.base (.union (.nonnegative (.edge 10 3))), 8),
  (.base (.union (.nonnegative (.edge 11 3))), 3),
  (.base (.degree false 2 false false), 6),
  (.base (.degree false 3 true false), 21),
  (.base (.degree false 5 true false), 2),
  (.base (.degree false 7 true false), 30),
  (.base (.degree false 9 true false), 2),
  (.base (.degree false 11 true false), 30),
  (.base (.degree false 12 true false), 6),
  (.base (.degree false 13 false false), 4),
  (.base (.degree false 14 true false), 6),
  (.base (.degree false 15 false false), 4),
  (.base (.degree true 0 true false), 21),
  (.base (.degree true 1 false false), 6),
  (.base (.degree true 4 true false), 30),
  (.base (.degree true 6 true false), 2),
  (.base (.degree true 8 true false), 30),
  (.base (.degree true 10 true false), 2),
  (.base (.degree true 12 false false), 4),
  (.base (.degree true 13 true false), 6),
  (.base (.degree true 14 false false), 4),
  (.base (.degree true 15 true false), 6),
  (.transport false 0 3 false, 65),
  (.base (.nonnegative (.side false (.edge 0 2))), 9),
  (.base (.nonnegative (.side false (.edge 0 3))), 9),
  (.base (.nonnegative (.side false (.edge 1 2))), 4),
  (.base (.nonnegative (.side false (.edge 1 3))), 4),
  (.base (.nonnegative (.side false (.edge 3 1))), 15),
  (.base (.nonnegative (.side false (.edge 5 3))), 12),
  (.base (.nonnegative (.side false (.edge 6 2))), 4),
  (.base (.nonnegative (.side false (.edge 7 1))), 28),
  (.base (.nonnegative (.side false (.edge 7 2))), 9),
  (.base (.nonnegative (.side false (.edge 7 3))), 40),
  (.base (.nonnegative (.side false (.edge 9 2))), 12),
  (.base (.nonnegative (.side false (.edge 10 3))), 4),
  (.base (.nonnegative (.side false (.edge 11 1))), 28),
  (.base (.nonnegative (.side false (.edge 11 2))), 40),
  (.base (.nonnegative (.side false (.edge 11 3))), 9),
  (.base (.nonnegative (.side false (.edge 12 2))), 12),
  (.base (.nonnegative (.side false (.edge 12 3))), 12),
  (.base (.nonnegative (.side false (.edge 14 2))), 12),
  (.base (.nonnegative (.side false (.edge 14 3))), 12),
  (.base (.nonnegative (.side true (.edge 0 1))), 15),
  (.base (.nonnegative (.side true (.edge 2 2))), 4),
  (.base (.nonnegative (.side true (.edge 2 3))), 4),
  (.base (.nonnegative (.side true (.edge 3 2))), 9),
  (.base (.nonnegative (.side true (.edge 3 3))), 9),
  (.base (.nonnegative (.side true (.edge 4 1))), 28),
  (.base (.nonnegative (.side true (.edge 4 2))), 9),
  (.base (.nonnegative (.side true (.edge 4 3))), 40),
  (.base (.nonnegative (.side true (.edge 5 2))), 4),
  (.base (.nonnegative (.side true (.edge 6 3))), 12),
  (.base (.nonnegative (.side true (.edge 8 1))), 28),
  (.base (.nonnegative (.side true (.edge 8 2))), 40),
  (.base (.nonnegative (.side true (.edge 8 3))), 9),
  (.base (.nonnegative (.side true (.edge 9 3))), 4),
  (.base (.nonnegative (.side true (.edge 10 2))), 12),
  (.base (.nonnegative (.side true (.edge 13 2))), 12),
  (.base (.nonnegative (.side true (.edge 13 3))), 12),
  (.base (.nonnegative (.side true (.edge 15 2))), 12),
  (.base (.nonnegative (.side true (.edge 15 3))), 12),
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem no_case24 (K : Q9OneEmptyColourProfile.ColourProfile)
    (h : Q9OneEmptyColourProfile.Admissible K layout24 empty24)
    (he : Exterior K layout24 empty24) : False :=
  false_of_checked h he certificate24 (by decide +kernel)

private def layout25 (c : Bool) : Finset Mask :=
  if c then {4, 5, 8, 9, 14, 15} else {1, 2, 3, 6, 10, 11, 12, 13}
private def empty25 : Finset Mask := {0, 7}

private def certificate25 : List (Rule × ℕ) := [
  (.base (.union (.occupancy 1)), 1),
  (.base (.union (.occupancy 2)), 1),
  (.base (.union (.occupancy 3)), 1),
  (.base (.union (.occupancy 4)), 1),
  (.base (.union (.occupancy 5)), 1),
  (.base (.union (.occupancy 6)), 1),
  (.base (.union (.occupancy 8)), 1),
  (.base (.union (.occupancy 9)), 1),
  (.base (.union (.occupancy 10)), 1),
  (.base (.union (.occupancy 11)), 1),
  (.base (.union (.occupancy 12)), 1),
  (.base (.union (.occupancy 13)), 1),
  (.base (.union (.occupancy 14)), 1),
  (.base (.union (.occupancy 15)), 1),
  (.base (.union (.emptyUpper 0)), 1),
  (.base (.union (.emptyUpper 7)), 1),
  (.outside false 0, 1),
  (.outside false 7, 1),
  (.outside true 0, 1),
  (.outside true 7, 1),
  (.base (.union (.chosenTotal false)), 1),
  (.base (.union (.oppositeTotal false)), 1),
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem no_case25 (K : Q9OneEmptyColourProfile.ColourProfile)
    (h : Q9OneEmptyColourProfile.Admissible K layout25 empty25)
    (he : Exterior K layout25 empty25) : False :=
  false_of_checked h he certificate25 (by decide +kernel)

private def layout26 (c : Bool) : Finset Mask :=
  if c then {2, 4, 6, 11, 13, 14, 15} else {1, 3, 5, 8, 9, 10, 12}
private def empty26 : Finset Mask := {0, 7}

private def certificate26 : List (Rule × ℕ) := [
  (.base (.union (.occupancy 1)), 1),
  (.base (.union (.occupancy 2)), 1),
  (.base (.union (.occupancy 3)), 1),
  (.base (.union (.occupancy 4)), 1),
  (.base (.union (.occupancy 5)), 1),
  (.base (.union (.occupancy 6)), 1),
  (.base (.union (.occupancy 8)), 1),
  (.base (.union (.occupancy 9)), 1),
  (.base (.union (.occupancy 10)), 1),
  (.base (.union (.occupancy 11)), 1),
  (.base (.union (.occupancy 12)), 1),
  (.base (.union (.occupancy 13)), 1),
  (.base (.union (.occupancy 14)), 1),
  (.base (.union (.occupancy 15)), 1),
  (.base (.union (.emptyUpper 0)), 1),
  (.base (.union (.emptyUpper 7)), 1),
  (.outside false 0, 1),
  (.outside false 7, 1),
  (.outside true 0, 1),
  (.outside true 7, 1),
  (.base (.union (.chosenTotal false)), 1),
  (.base (.union (.oppositeTotal false)), 1),
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem no_case26 (K : Q9OneEmptyColourProfile.ColourProfile)
    (h : Q9OneEmptyColourProfile.Admissible K layout26 empty26)
    (he : Exterior K layout26 empty26) : False :=
  false_of_checked h he certificate26 (by decide +kernel)

private def layout27 (c : Bool) : Finset Mask :=
  if c then {1, 6, 12, 13} else {2, 3, 4, 5, 8, 9, 10, 11, 14, 15}
private def empty27 : Finset Mask := ∅

private def certificate27 : List (Rule × ℕ) := [
  (.base (.mixedSkew true 0), 3),
  (.base (.zero true 2), 2),
  (.base (.zero true 3), 2),
  (.base (.zero true 4), 2),
  (.base (.zero true 5), 2),
  (.base (.chosenMixed true 7 true), 6),
  (.base (.zero true 8), 2),
  (.base (.zero true 9), 2),
  (.base (.zero true 10), 2),
  (.base (.zero true 11), 2),
  (.base (.zero true 14), 2),
  (.base (.zero true 15), 2),
  (.transport true 1 7 true, 2),
  (.transport true 12 0 true, 2),
  (.transport true 13 7 true, 2),
  (.base (.chosenMixed false 0 false), 3),
  (.base (.total true .chosen false), 2),
  (.transport true 0 6 false, 2),
  (.base (.directionBound true), 6),
]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem no_case27 (K : Q9OneEmptyColourProfile.ColourProfile)
    (h : Q9OneEmptyColourProfile.Admissible K layout27 empty27)
    (he : Exterior K layout27 empty27) : False :=
  false_of_checked h he certificate27 (by decide +kernel)

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureRays5
