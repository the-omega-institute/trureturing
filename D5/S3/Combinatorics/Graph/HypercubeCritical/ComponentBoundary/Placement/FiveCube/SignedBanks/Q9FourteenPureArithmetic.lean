/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureArithmetic
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Incidence certificates exclude thirty-three named layouts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitChecks
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays1
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays2
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays3
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays4
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays5
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays6
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays7
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays8
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureSplit

/-! Exact incidence contradictions for thirty-three named fourteen-pure layouts. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureArithmetic

open Finset Q9FourteenPureOrbitCover
open Q9MonochromaticProfiles (Mask)
open Q9OneEmptyColourProfile (ColourProfile Admissible)
open Q9FourteenPureIncidenceRows (Exterior)

open private layout1 empty1 layout2 empty2 layout3 empty3 layout4 empty4 from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays1
open private layout5 empty5 layout6 empty6 layout8 empty8 layout9 empty9 from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays2
open private layout11 empty11 layout12 empty12 layout15 empty15 layout17 empty17 from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays3
open private layout18 empty18 layout21 empty21 layout22 empty22 layout23 empty23 from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays4
open private layout24 empty24 layout25 empty25 layout26 empty26 layout27 empty27 from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays5
open private layout28 empty28 layout29 empty29 layout30 empty30 layout31 empty31 from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays6
open private layout32 empty32 layout33 empty33 layout34 empty34 layout35 empty35 from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays7
open private layout36 empty36 layout37 empty37 layout38 empty38 layout39 empty39 from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureRays8
open private layout empty from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureSplit

/-- In the incidence rows, the smaller pure class is the second colour. -/
def pureColours (k : Case) (c : Bool) : Finset Mask :=
  let (s, red) := namedCase k
  if c then red else pure s \ red

def emptyBanks (k : Case) : Finset Mask :=
  let s := (namedCase k).1
  Finset.univ \ (pure s ∪ mixed s)

def unsignedCases : Finset Case := {6, 9, 12, 13, 15, 19}

set_option maxHeartbeats 1000000 in
/-- The six remaining cases require information about the individual vertices. -/
theorem excludes {k : Case} (hk : k ∉ unsignedCases) (K : ColourProfile)
    (h : Admissible K (pureColours k) (emptyBanks k))
    (he : Exterior K (pureColours k) (emptyBanks k)) : False := by
  fin_cases k
  · have hp : pureColours (0 : Case) = layout1 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (0 : Case) = empty1 := by decide +kernel
    change Admissible K (pureColours (0 : Case)) (emptyBanks (0 : Case)) at h
    change Exterior K (pureColours (0 : Case)) (emptyBanks (0 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays1.no_case1 K h he
  · have hp : pureColours (1 : Case) = layout2 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (1 : Case) = empty2 := by decide +kernel
    change Admissible K (pureColours (1 : Case)) (emptyBanks (1 : Case)) at h
    change Exterior K (pureColours (1 : Case)) (emptyBanks (1 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays1.no_case2 K h he
  · have hp : pureColours (2 : Case) = layout3 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (2 : Case) = empty3 := by decide +kernel
    change Admissible K (pureColours (2 : Case)) (emptyBanks (2 : Case)) at h
    change Exterior K (pureColours (2 : Case)) (emptyBanks (2 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays1.no_case3 K h he
  · have hp : pureColours (3 : Case) = layout4 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (3 : Case) = empty4 := by decide +kernel
    change Admissible K (pureColours (3 : Case)) (emptyBanks (3 : Case)) at h
    change Exterior K (pureColours (3 : Case)) (emptyBanks (3 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays1.no_case4 K h he
  · have hp : pureColours (4 : Case) = layout5 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (4 : Case) = empty5 := by decide +kernel
    change Admissible K (pureColours (4 : Case)) (emptyBanks (4 : Case)) at h
    change Exterior K (pureColours (4 : Case)) (emptyBanks (4 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays2.no_case5 K h he
  · have hp : pureColours (5 : Case) = layout6 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (5 : Case) = empty6 := by decide +kernel
    change Admissible K (pureColours (5 : Case)) (emptyBanks (5 : Case)) at h
    change Exterior K (pureColours (5 : Case)) (emptyBanks (5 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays2.no_case6 K h he
  · exact hk (by decide +kernel)
  · have hp : pureColours (7 : Case) = layout8 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (7 : Case) = empty8 := by decide +kernel
    change Admissible K (pureColours (7 : Case)) (emptyBanks (7 : Case)) at h
    change Exterior K (pureColours (7 : Case)) (emptyBanks (7 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays2.no_case8 K h he
  · have hp : pureColours (8 : Case) = layout9 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (8 : Case) = empty9 := by decide +kernel
    change Admissible K (pureColours (8 : Case)) (emptyBanks (8 : Case)) at h
    change Exterior K (pureColours (8 : Case)) (emptyBanks (8 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays2.no_case9 K h he
  · exact hk (by decide +kernel)
  · have hp : pureColours (10 : Case) = layout11 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (10 : Case) = empty11 := by decide +kernel
    change Admissible K (pureColours (10 : Case)) (emptyBanks (10 : Case)) at h
    change Exterior K (pureColours (10 : Case)) (emptyBanks (10 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays3.no_case11 K h he
  · have hp : pureColours (11 : Case) = layout12 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (11 : Case) = empty12 := by decide +kernel
    change Admissible K (pureColours (11 : Case)) (emptyBanks (11 : Case)) at h
    change Exterior K (pureColours (11 : Case)) (emptyBanks (11 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays3.no_case12 K h he
  · exact hk (by decide +kernel)
  · exact hk (by decide +kernel)
  · have hp : pureColours (14 : Case) = layout15 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (14 : Case) = empty15 := by decide +kernel
    change Admissible K (pureColours (14 : Case)) (emptyBanks (14 : Case)) at h
    change Exterior K (pureColours (14 : Case)) (emptyBanks (14 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays3.no_case15 K h he
  · exact hk (by decide +kernel)
  · have hp : pureColours (16 : Case) = layout17 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (16 : Case) = empty17 := by decide +kernel
    change Admissible K (pureColours (16 : Case)) (emptyBanks (16 : Case)) at h
    change Exterior K (pureColours (16 : Case)) (emptyBanks (16 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays3.no_case17 K h he
  · have hp : pureColours (17 : Case) = layout18 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (17 : Case) = empty18 := by decide +kernel
    change Admissible K (pureColours (17 : Case)) (emptyBanks (17 : Case)) at h
    change Exterior K (pureColours (17 : Case)) (emptyBanks (17 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays4.no_case18 K h he
  · have hp : pureColours (18 : Case) = layout := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (18 : Case) = empty := by decide +kernel
    change Admissible K (pureColours (18 : Case)) (emptyBanks (18 : Case)) at h
    change Exterior K (pureColours (18 : Case)) (emptyBanks (18 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureSplit.no_case19 K h he
  · exact hk (by decide +kernel)
  · have hp : pureColours (20 : Case) = layout21 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (20 : Case) = empty21 := by decide +kernel
    change Admissible K (pureColours (20 : Case)) (emptyBanks (20 : Case)) at h
    change Exterior K (pureColours (20 : Case)) (emptyBanks (20 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays4.no_case21 K h he
  · have hp : pureColours (21 : Case) = layout22 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (21 : Case) = empty22 := by decide +kernel
    change Admissible K (pureColours (21 : Case)) (emptyBanks (21 : Case)) at h
    change Exterior K (pureColours (21 : Case)) (emptyBanks (21 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays4.no_case22 K h he
  · have hp : pureColours (22 : Case) = layout23 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (22 : Case) = empty23 := by decide +kernel
    change Admissible K (pureColours (22 : Case)) (emptyBanks (22 : Case)) at h
    change Exterior K (pureColours (22 : Case)) (emptyBanks (22 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays4.no_case23 K h he
  · have hp : pureColours (23 : Case) = layout24 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (23 : Case) = empty24 := by decide +kernel
    change Admissible K (pureColours (23 : Case)) (emptyBanks (23 : Case)) at h
    change Exterior K (pureColours (23 : Case)) (emptyBanks (23 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays5.no_case24 K h he
  · have hp : pureColours (24 : Case) = layout25 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (24 : Case) = empty25 := by decide +kernel
    change Admissible K (pureColours (24 : Case)) (emptyBanks (24 : Case)) at h
    change Exterior K (pureColours (24 : Case)) (emptyBanks (24 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays5.no_case25 K h he
  · have hp : pureColours (25 : Case) = layout26 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (25 : Case) = empty26 := by decide +kernel
    change Admissible K (pureColours (25 : Case)) (emptyBanks (25 : Case)) at h
    change Exterior K (pureColours (25 : Case)) (emptyBanks (25 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays5.no_case26 K h he
  · have hp : pureColours (26 : Case) = layout27 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (26 : Case) = empty27 := by decide +kernel
    change Admissible K (pureColours (26 : Case)) (emptyBanks (26 : Case)) at h
    change Exterior K (pureColours (26 : Case)) (emptyBanks (26 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays5.no_case27 K h he
  · have hp : pureColours (27 : Case) = layout28 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (27 : Case) = empty28 := by decide +kernel
    change Admissible K (pureColours (27 : Case)) (emptyBanks (27 : Case)) at h
    change Exterior K (pureColours (27 : Case)) (emptyBanks (27 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays6.no_case28 K h he
  · have hp : pureColours (28 : Case) = layout29 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (28 : Case) = empty29 := by decide +kernel
    change Admissible K (pureColours (28 : Case)) (emptyBanks (28 : Case)) at h
    change Exterior K (pureColours (28 : Case)) (emptyBanks (28 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays6.no_case29 K h he
  · have hp : pureColours (29 : Case) = layout30 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (29 : Case) = empty30 := by decide +kernel
    change Admissible K (pureColours (29 : Case)) (emptyBanks (29 : Case)) at h
    change Exterior K (pureColours (29 : Case)) (emptyBanks (29 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays6.no_case30 K h he
  · have hp : pureColours (30 : Case) = layout31 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (30 : Case) = empty31 := by decide +kernel
    change Admissible K (pureColours (30 : Case)) (emptyBanks (30 : Case)) at h
    change Exterior K (pureColours (30 : Case)) (emptyBanks (30 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays6.no_case31 K h he
  · have hp : pureColours (31 : Case) = layout32 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (31 : Case) = empty32 := by decide +kernel
    change Admissible K (pureColours (31 : Case)) (emptyBanks (31 : Case)) at h
    change Exterior K (pureColours (31 : Case)) (emptyBanks (31 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays7.no_case32 K h he
  · have hp : pureColours (32 : Case) = layout33 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (32 : Case) = empty33 := by decide +kernel
    change Admissible K (pureColours (32 : Case)) (emptyBanks (32 : Case)) at h
    change Exterior K (pureColours (32 : Case)) (emptyBanks (32 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays7.no_case33 K h he
  · have hp : pureColours (33 : Case) = layout34 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (33 : Case) = empty34 := by decide +kernel
    change Admissible K (pureColours (33 : Case)) (emptyBanks (33 : Case)) at h
    change Exterior K (pureColours (33 : Case)) (emptyBanks (33 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays7.no_case34 K h he
  · have hp : pureColours (34 : Case) = layout35 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (34 : Case) = empty35 := by decide +kernel
    change Admissible K (pureColours (34 : Case)) (emptyBanks (34 : Case)) at h
    change Exterior K (pureColours (34 : Case)) (emptyBanks (34 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays7.no_case35 K h he
  · have hp : pureColours (35 : Case) = layout36 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (35 : Case) = empty36 := by decide +kernel
    change Admissible K (pureColours (35 : Case)) (emptyBanks (35 : Case)) at h
    change Exterior K (pureColours (35 : Case)) (emptyBanks (35 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays8.no_case36 K h he
  · have hp : pureColours (36 : Case) = layout37 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (36 : Case) = empty37 := by decide +kernel
    change Admissible K (pureColours (36 : Case)) (emptyBanks (36 : Case)) at h
    change Exterior K (pureColours (36 : Case)) (emptyBanks (36 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays8.no_case37 K h he
  · have hp : pureColours (37 : Case) = layout38 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (37 : Case) = empty38 := by decide +kernel
    change Admissible K (pureColours (37 : Case)) (emptyBanks (37 : Case)) at h
    change Exterior K (pureColours (37 : Case)) (emptyBanks (37 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays8.no_case38 K h he
  · have hp : pureColours (38 : Case) = layout39 := by
      funext c
      cases c <;> decide +kernel
    have hz : emptyBanks (38 : Case) = empty39 := by decide +kernel
    change Admissible K (pureColours (38 : Case)) (emptyBanks (38 : Case)) at h
    change Exterior K (pureColours (38 : Case)) (emptyBanks (38 : Case)) at he
    rw [hp, hz] at h he
    exact Q9FourteenPureRays8.no_case39 K h he

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureArithmetic
