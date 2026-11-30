/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyColourBatch42
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourRows
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourBatch42.Part1
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourBatch42.Part2
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourBatch42.Part3

/-! Kernel-checked contradictions for bichromatic transverse profiles. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyColourBatch42

open Finset
open Q9MonochromaticProfiles (Mask)
open Q9OneEmptyColourProfile Q9OneEmptyColourRows

open private casesPart1 from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourBatch42.Part1
open private casesPart2 from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourBatch42.Part2
open private casesPart3 from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyColourBatch42.Part3

def cases : List (Layout × List (Rule × ℕ)) :=
  casesPart1 ++ casesPart2 ++ casesPart3

def layouts : Finset Layout := layoutKeys cases

set_option maxRecDepth 24000 in
set_option maxHeartbeats 25000000 in
private theorem checked_cases :
    cases.all checkEntry = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem impossible (K : ColourProfile) (L R : Finset Mask) (p : Mask)
    (hp : (L,R,p) ∈ layouts)
    (h : Admissible K (fun c => if c then R else L) {p}) : False :=
  impossible_in_list cases checked_cases K L R p hp h

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyColourBatch42
