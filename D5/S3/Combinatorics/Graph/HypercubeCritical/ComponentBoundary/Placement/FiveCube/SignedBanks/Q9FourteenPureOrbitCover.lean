/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureOrbitCover
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cover the fourteen-pure support pairs by thirty-nine named orbits. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitDistance1
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitDistance2
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitDistance3
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitDistance4

/-! The complete normalized fourteen-pure cover, by exceptional distance. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover

open Finset Q9FourteenPureOrbitData
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9FifteenPureOrbitCover (ExteriorCondition)
open Q9ModThreeRowCovariance (RowSupported)

private theorem checkedCover (s : Sector) (g : Fin 16) : slice coverBlock s g = true := by
  fin_cases s
  · exact cover_0 g
  · exact cover_1 g
  · exact cover_2 g
  · exact cover_3 g
  · exact cover_4 g
  · exact cover_5 g
  · exact cover_6 g
  · exact cover_7 g
  · exact cover_8 g
  · exact cover_9 g
  · exact cover_10 g
  · exact cover_11 g

private theorem checkedWitnesses (s : Sector) (g : Fin 16) : slice witnessBlock s g = true := by
  fin_cases s
  · exact witnesses_0 g
  · exact witnesses_1 g
  · exact witnesses_2 g
  · exact witnesses_3 g
  · exact witnesses_4 g
  · exact witnesses_5 g
  · exact witnesses_6 g
  · exact witnesses_7 g
  · exact witnesses_8 g
  · exact witnesses_9 g
  · exact witnesses_10 g
  · exact witnesses_11 g

private theorem checkedReferences (s : Sector) :
    ((references s).toList.all (refCode s)) = true := by
  fin_cases s
  · exact references_0
  · exact references_1
  · exact references_2
  · exact references_3
  · exact references_4
  · exact references_5
  · exact references_6
  · exact references_7
  · exact references_8
  · exact references_9
  · exact references_10
  · exact references_11

/-- Every normalized fourteen-pure layout satisfying the exterior degree and mod-three
row conditions comes from one of the 39 named layouts. The red pure banks have been
chosen to be the smaller pure colour class, with at least six red chosen banks. -/
theorem exists_named_orbit (s : Sector) (red : Finset Mask) (hsub : red ⊆ pure s)
    (hlo : 6 ≤ (redSupport s red).card) (hhi : red.card ≤ 7)
    (hR : ExteriorCondition (redSupport s red)) (hB : ExteriorCondition (blueSupport s red))
    (hmR : RowSupported ((redSupport s red).map cubeMask.toEmbedding))
    (hmB : RowSupported ((blueSupport s red).map cubeMask.toEmbedding)) :
    NamedOrbit s (redSupport s red) (blueSupport s red) :=
  cover_of_checks s (block_of_slices coverBlock s (checkedCover s))
    (block_of_slices witnessBlock s (checkedWitnesses s)) (checkedReferences s)
    red hsub hlo hhi hR hB hmR hmB

/-- The complete source table has one witness per admissible code, grouped by sector. -/
theorem table_counts :
    ((List.finRange 12).map fun s => ((blocks s).toList.map List.length).sum) =
      [30, 222, 824, 30, 153, 965, 34, 135, 1034, 69, 128, 1142] ∧
    (((List.finRange 12).map fun s => (references s).size).sum = 508) ∧
    namedCases.size = 39 := by
  decide +kernel

/-- Each upstream case occurs once in the reference table, and every supplied exterior
row certificate is included in the replay. -/
theorem reference_counts :
    let refs := (List.finRange 12).flatMap fun s => (references s).toList
    let names := refs.filterMap fun
      | .named k => some k
      | .modular _ _ => none
    (names.Nodup ∧ names.toFinset = univ) ∧
      (refs.map (fun
        | .named _ => 0
        | .modular _ certs => certs.length)).sum = 751 := by
  decide +kernel

private theorem NamedOrbit.exchange {s : Sector} {R B : Finset Mask}
    (h : NamedOrbit s B R) : NamedOrbit s R B := by
  obtain ⟨k, E, π, swap, hk, hE, hpure, hmix, hB, hR⟩ := h
  refine ⟨k, E, π, !swap, hk, hE, hpure, hmix, ?_, ?_⟩
  · cases swap <;> simpa [orientedRed, orientedBlue] using hR
  · cases swap <;> simpa [orientedRed, orientedBlue] using hB

/-- Choose the smaller pure colour class from the two normalized chosen supports. -/
theorem exists_named_orbit_either_colour (s : Sector) (red : Finset Mask)
    (hsub : red ⊆ pure s)
    (hloR : 6 ≤ (redSupport s red).card) (hloB : 6 ≤ (blueSupport s red).card)
    (hR : ExteriorCondition (redSupport s red)) (hB : ExteriorCondition (blueSupport s red))
    (hmR : RowSupported ((redSupport s red).map cubeMask.toEmbedding))
    (hmB : RowSupported ((blueSupport s red).map cubeMask.toEmbedding)) :
    NamedOrbit s (redSupport s red) (blueSupport s red) := by
  by_cases hsmall : red.card ≤ 7
  · exact exists_named_orbit s red hsub hloR hsmall hR hB hmR hmB
  · have hcard : (pure s).card = 14 := by fin_cases s <;> decide
    have hsmall' : (pure s \ red).card ≤ 7 := by
      rw [card_sdiff_of_subset hsub, hcard]
      omega
    have hback : blueSupport s (pure s \ red) = redSupport s red := by
      simp only [blueSupport, redSupport, Finset.sdiff_sdiff_eq_self hsub]
    have h := exists_named_orbit s (pure s \ red) sdiff_subset hloB hsmall' hB
      (hback ▸ hR) hmB (hback ▸ hmR)
    rw [hback] at h
    exact h.exchange

#print axioms exists_named_orbit
#print axioms exists_named_orbit_either_colour

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover
