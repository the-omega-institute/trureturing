/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionCover
   generality: G
   mirror-B: Blueprint/D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionCover.md
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One empty fibre reduces the uncoloured incidence geometry to fifteen layouts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch00
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch01
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch02
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch03
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch04
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch05
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch06
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch07
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch08
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch09
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch10
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch11
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch12
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch13
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch14
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch15
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch16
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch17
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch18
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch19
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch20
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.OneEmpty.Q9OneEmptyUnionBatch21

/-! The uncoloured incidence constraints for the one-empty branch leave
fifteen pure-mask and empty-mask configurations up to transverse isometry. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyUnionCover

open Finset
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9OneEmptyUnionProfile (Profile Admissible)
open private supportAt support_covered actionAt axesAt actionAt_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits

abbrev Layout := Finset Mask × Mask
def unionLayouts (b : Fin 22) : Finset Layout :=
  match b.val with
  | 0 => Q9OneEmptyUnionBatch00.layouts
  | 1 => Q9OneEmptyUnionBatch01.layouts
  | 2 => Q9OneEmptyUnionBatch02.layouts
  | 3 => Q9OneEmptyUnionBatch03.layouts
  | 4 => Q9OneEmptyUnionBatch04.layouts
  | 5 => Q9OneEmptyUnionBatch05.layouts
  | 6 => Q9OneEmptyUnionBatch06.layouts
  | 7 => Q9OneEmptyUnionBatch07.layouts
  | 8 => Q9OneEmptyUnionBatch08.layouts
  | 9 => Q9OneEmptyUnionBatch09.layouts
  | 10 => Q9OneEmptyUnionBatch10.layouts
  | 11 => Q9OneEmptyUnionBatch11.layouts
  | 12 => Q9OneEmptyUnionBatch12.layouts
  | 13 => Q9OneEmptyUnionBatch13.layouts
  | 14 => Q9OneEmptyUnionBatch14.layouts
  | 15 => Q9OneEmptyUnionBatch15.layouts
  | 16 => Q9OneEmptyUnionBatch16.layouts
  | 17 => Q9OneEmptyUnionBatch17.layouts
  | 18 => Q9OneEmptyUnionBatch18.layouts
  | 19 => Q9OneEmptyUnionBatch19.layouts
  | 20 => Q9OneEmptyUnionBatch20.layouts
  | 21 => Q9OneEmptyUnionBatch21.layouts
  | _ => ∅

def remaining (s : Fin 15) : Layout :=
  match s.val with
  | 0 => ({0, 1, 2, 3, 4, 7, 12, 13}, 5)
  | 1 => ({0, 1, 2, 4, 7, 8, 11, 15}, 3)
  | 2 => ({0, 1, 2, 4, 7, 9, 10, 12}, 8)
  | 3 => ({0, 1, 2, 4, 7, 9, 10, 13}, 5)
  | 4 => ({0, 1, 2, 4, 7, 9, 11, 14}, 3)
  | 5 => ({0, 1, 2, 4, 7, 9, 11, 15}, 3)
  | 6 => ({0, 1, 2, 4, 7, 9, 14, 15}, 6)
  | 7 => ({0, 1, 2, 4, 7, 11, 13, 15}, 3)
  | 8 => ({0, 1, 2, 4, 9, 10, 11, 12}, 8)
  | 9 => ({0, 1, 2, 4, 9, 10, 12, 15}, 8)
  | 10 => ({0, 1, 2, 4, 9, 10, 13, 15}, 8)
  | 11 => ({0, 1, 2, 5, 6, 11, 12, 13}, 4)
  | 12 => ({0, 1, 2, 5, 6, 11, 12, 15}, 4)
  | 13 => ({0, 1, 2, 5, 6, 12, 13, 14}, 4)
  | 14 => ({0, 1, 2, 5, 6, 13, 14, 15}, 4)
  | _ => (∅, 0)

theorem union_impossible (b : Fin 22) (K : Q9OneEmptyUnionProfile.Profile)
    (P : Finset Mask) (z : Mask) (hp : (P, z) ∈ unionLayouts b)
    (h : Q9OneEmptyUnionProfile.Admissible K P {z}) : False := by
  fin_cases b
  · exact Q9OneEmptyUnionBatch00.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch01.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch02.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch03.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch04.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch05.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch06.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch07.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch08.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch09.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch10.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch11.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch12.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch13.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch14.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch15.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch16.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch17.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch18.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch19.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch20.impossible K P z hp h
  · exact Q9OneEmptyUnionBatch21.impossible K P z hp h

def layoutWitnesses (s : Fin 74) : List (Mask × Fin 384 × Fin 37) :=
  match s.val with
  | 0 => [(8, 0, 0), (9, 1, 0), (10, 2, 0), (11, 3, 0),
    (12, 4, 0), (13, 5, 0), (14, 6, 0), (15, 7, 0)]
  | 1 => [(7, 0, 0), (9, 0, 0), (10, 96, 0), (11, 0, 0),
    (12, 128, 0), (13, 32, 0), (14, 192, 0), (15, 0, 0)]
  | 2 => [(7, 0, 0), (8, 0, 0), (10, 0, 0), (11, 0, 0),
    (12, 32, 0), (13, 32, 0), (14, 0, 0), (15, 0, 0)]
  | 3 => [(7, 0, 0), (8, 0, 0), (9, 0, 0), (10, 96, 0),
    (12, 0, 0), (13, 0, 0), (14, 96, 0), (15, 0, 1)]
  | 4 => [(7, 0, 1), (8, 0, 1), (9, 0, 1), (10, 96, 1),
    (11, 0, 1), (12, 128, 1), (13, 32, 1), (14, 192, 1)]
  | 5 => [(6, 0, 1), (7, 1, 1), (10, 16, 1), (11, 17, 1),
    (12, 64, 1), (13, 65, 1), (14, 0, 1), (15, 1, 1)]
  | 6 => [(6, 0, 1), (7, 0, 1), (9, 112, 1), (11, 112, 1),
    (12, 0, 1), (13, 0, 1), (14, 112, 1), (15, 0, 1)]
  | 7 => [(6, 0, 1), (7, 0, 1), (9, 0, 1), (10, 0, 1),
    (12, 0, 2), (13, 0, 2), (14, 0, 2), (15, 0, 2)]
  | 8 => [(6, 0, 2), (7, 0, 2), (9, 0, 2), (10, 0, 2),
    (11, 0, 2), (12, 32, 2), (13, 32, 2), (15, 0, 2)]
  | 9 => [(6, 0, 2), (7, 0, 2), (9, 0, 2), (10, 0, 2),
    (11, 0, 2), (12, 32, 2), (13, 32, 2), (14, 0, 2)]
  | 10 => [(6, 0, 3), (7, 1, 3), (8, 18, 3), (9, 19, 3),
    (12, 0, 3), (13, 1, 3), (14, 18, 3), (15, 19, 3)]
  | 11 => [(6, 0, 3), (7, 0, 3), (8, 0, 3), (9, 0, 3),
    (11, 0, 3), (13, 32, 3), (14, 0, 3), (15, 0, 3)]
  | 12 => [(6, 0, 3), (7, 33, 3), (8, 0, 3), (9, 33, 3),
    (11, 0, 3), (12, 33, 3), (14, 0, 3), (15, 33, 3)]
  | 13 => [(6, 0, 3), (7, 0, 3), (8, 0, 3), (9, 0, 4),
    (11, 0, 4), (12, 0, 4), (13, 0, 4), (15, 0, 4)]
  | 14 => [(6, 0, 4), (7, 0, 4), (8, 0, 4), (9, 0, 4),
    (11, 0, 4), (12, 0, 4), (13, 0, 4), (14, 0, 4)]
  | 15 => [(6, 0, 4), (7, 1, 4), (8, 0, 4), (9, 1, 4),
    (10, 0, 4), (11, 1, 4), (12, 32, 4), (13, 33, 4)]
  | 16 => [(5, 0, 5), (6, 3, 5), (9, 16, 5), (10, 19, 5),
    (12, 0, 5), (13, 0, 5), (14, 3, 5), (15, 3, 5)]
  | 17 => [(5, 0, 5), (6, 96, 5), (9, 0, 5), (10, 96, 5),
    (11, 0, 5), (13, 0, 5), (14, 96, 5), (15, 0, 5)]
  | 18 => [(5, 0, 5), (6, 0, 5), (9, 0, 5), (10, 0, 5),
    (11, 0, 5), (12, 0, 5), (14, 0, 5), (15, 0, 5)]
  | 19 => [(5, 0, 6), (6, 96, 6), (9, 0, 6), (10, 96, 6),
    (11, 0, 6), (12, 0, 6), (13, 0, 6), (14, 96, 6)]
  | 20 => [(5, 0, 6), (6, 3, 6), (8, 17, 6), (11, 18, 6),
    (12, 0, 6), (13, 17, 6), (14, 18, 6), (15, 3, 6)]
  | 21 => [(5, 0, 6), (6, 0, 6), (8, 0, 6), (10, 0, 6),
    (11, 0, 6), (13, 0, 6), (14, 0, 6), (15, 0, 6)]
  | 22 => [(5, 0, 6), (6, 0, 7), (8, 0, 7), (10, 0, 7),
    (11, 99, 7), (12, 0, 7), (14, 0, 7), (15, 99, 7)]
  | 23 => [(5, 0, 7), (6, 0, 7), (8, 0, 7), (10, 0, 7),
    (11, 99, 7), (12, 0, 7), (13, 0, 7), (15, 99, 7)]
  | 24 => [(5, 0, 22), (6, 0, 7), (8, 0, 7), (9, 0, 7),
    (10, 0, 7), (11, 0, 7), (14, 0, 8), (15, 0, 8)]
  | 25 => [(5, 0, 8), (6, 3, 8), (8, 0, 8), (9, 0, 8),
    (10, 3, 8), (11, 3, 8), (13, 0, 8), (14, 3, 8)]
  | 26 => [(5, 0, 8), (6, 3, 8), (8, 0, 8), (9, 0, 8),
    (10, 3, 8), (11, 3, 8), (12, 0, 8), (15, 3, 8)]
  | 27 => [(5, 0, 8), (6, 96, 8), (7, 0, 8), (9, 16, 8),
    (10, 112, 8), (11, 16, 8), (13, 256, 8), (14, 320, 8)]
  | 28 => [(5, 0, 8), (6, 96, 8), (7, 0, 8), (9, 16, 8),
    (10, 112, 8), (11, 16, 8), (12, 0, 8), (15, 0, 8)]
  | 29 => [(5, 0, 9), (6, 0, 9), (7, 0, 9), (9, 16, 9),
    (10, 16, 9), (11, 16, 9), (12, 0, 9), (14, 0, 9)]
  | 30 => [(5, 0, 9), (6, 0, 9), (7, 0, 9), (8, 17, 9),
    (10, 17, 9), (11, 17, 9), (14, 0, 9), (15, 17, 9)]
  | 31 => [(5, 0, 9), (6, 0, 9), (7, 0, 9), (8, 0, 9),
    (10, 0, 9), (11, 0, 9), (13, 0, 9), (15, 0, 10)]
  | 32 => [(5, 0, 10), (6, 0, 10), (7, 0, 10), (8, 0, 10),
    (10, 0, 10), (11, 0, 10), (13, 0, 10), (14, 0, 10)]
  | 33 => [(5, 0, 10), (6, 0, 10), (7, 0, 10), (8, 17, 10),
    (10, 17, 10), (11, 17, 10), (12, 0, 10), (13, 17, 10)]
  | 34 => [(5, 0, 10), (6, 0, 10), (7, 0, 10), (8, 0, 11),
    (9, 0, 11), (10, 0, 11), (14, 0, 11), (15, 0, 11)]
  | 35 => [(5, 0, 11), (6, 96, 11), (7, 0, 11), (8, 19, 11),
    (9, 115, 11), (10, 19, 11), (13, 0, 11), (14, 19, 11)]
  | 36 => [(5, 0, 11), (6, 96, 11), (7, 0, 11), (8, 19, 11),
    (9, 115, 11), (10, 19, 11), (12, 0, 11), (15, 19, 11)]
  | 37 => [(5, 0, 11), (6, 96, 11), (7, 0, 11), (8, 0, 11),
    (9, 0, 11), (10, 96, 11), (11, 0, 11), (15, 0, 12)]
  | 38 => [(5, 0, 12), (6, 0, 12), (7, 0, 12), (8, 0, 12),
    (9, 0, 12), (10, 0, 12), (11, 0, 12), (14, 0, 12)]
  | 39 => [(5, 0, 12), (6, 96, 12), (7, 0, 12), (8, 0, 12),
    (9, 0, 12), (10, 96, 12), (11, 0, 12), (12, 0, 12)]
  | 40 => [(4, 0, 12), (5, 1, 12), (6, 2, 12), (7, 3, 12),
    (8, 12, 12), (9, 13, 12), (10, 14, 12), (11, 15, 12)]
  | 41 => [(3, 0, 13), (5, 32, 13), (6, 0, 13), (9, 48, 13),
    (10, 16, 13), (12, 64, 13), (14, 0, 13), (15, 0, 13)]
  | 42 => [(3, 0, 23), (5, 0, 13), (6, 96, 13), (9, 16, 13),
    (10, 112, 13), (12, 0, 13), (13, 0, 13), (14, 96, 13)]
  | 43 => [(3, 0, 13), (5, 0, 13), (6, 96, 13), (8, 0, 13),
    (12, 0, 13), (13, 0, 13), (14, 96, 13), (15, 0, 13)]
  | 44 => [(3, 0, 13), (5, 32, 13), (6, 192, 13), (8, 0, 24),
    (11, 0, 13), (13, 32, 13), (14, 192, 13), (15, 0, 13)]
  | 45 => [(3, 0, 14), (5, 0, 25), (6, 0, 14), (8, 0, 14),
    (11, 0, 14), (12, 0, 14), (14, 0, 14), (15, 0, 14)]
  | 46 => [(3, 0, 14), (5, 0, 14), (6, 96, 14), (8, 0, 14),
    (11, 0, 14), (12, 0, 14), (13, 0, 14), (14, 96, 14)]
  | 47 => [(3, 0, 14), (5, 32, 14), (6, 0, 14), (8, 0, 14),
    (10, 0, 15), (12, 32, 15), (14, 0, 15), (15, 297, 14)]
  | 48 => [(3, 0, 26), (5, 0, 15), (6, 0, 15), (8, 0, 15),
    (10, 0, 15), (12, 0, 15), (13, 0, 15), (15, 0, 15)]
  | 49 => [(3, 0, 27), (5, 0, 15), (6, 0, 15), (8, 0, 15),
    (10, 0, 15), (12, 0, 15), (13, 0, 15), (14, 0, 15)]
  | 50 => [(3, 0, 16), (5, 32, 16), (6, 0, 28), (8, 0, 16),
    (10, 0, 16), (11, 0, 16), (12, 32, 16), (13, 32, 16)]
  | 51 => [(3, 0, 16), (5, 32, 16), (6, 192, 16), (8, 0, 16),
    (9, 0, 16), (10, 96, 16), (12, 128, 16), (15, 0, 16)]
  | 52 => [(3, 0, 29), (5, 32, 29), (6, 0, 16), (8, 0, 16),
    (9, 303, 16), (10, 0, 16), (12, 32, 16), (14, 303, 16)]
  | 53 => [(3, 0, 16), (5, 0, 16), (6, 96, 16), (7, 0, 16),
    (8, 0, 30), (13, 0, 16), (14, 96, 16), (15, 0, 16)]
  | 54 => [(3, 0, 17), (5, 0, 17), (6, 0, 17), (7, 0, 17),
    (8, 0, 17), (12, 0, 17), (14, 0, 17), (15, 297, 17)]
  | 55 => [(3, 0, 17), (5, 0, 17), (6, 96, 17), (7, 0, 17),
    (8, 11, 17), (12, 11, 17), (13, 107, 17), (14, 11, 17)]
  | 56 => [(3, 0, 17), (5, 32, 17), (6, 192, 17), (7, 0, 17),
    (8, 0, 31), (11, 0, 17), (13, 32, 17), (14, 192, 17)]
  | 57 => [(3, 0, 17), (5, 0, 17), (6, 96, 17), (7, 0, 17),
    (8, 0, 18), (11, 0, 18), (12, 0, 18), (15, 0, 18)]
  | 58 => [(3, 0, 18), (5, 0, 18), (6, 0, 18), (7, 0, 18),
    (8, 0, 32), (11, 0, 18), (12, 0, 18), (14, 0, 18)]
  | 59 => [(3, 0, 18), (5, 32, 18), (6, 0, 18), (7, 0, 18),
    (8, 0, 18), (10, 0, 18), (12, 32, 18), (15, 297, 18)]
  | 60 => [(3, 0, 19), (5, 0, 19), (6, 0, 19), (7, 0, 19),
    (8, 0, 19), (10, 0, 19), (12, 0, 19), (13, 0, 19)]
  | 61 => [(3, 0, 19), (5, 32, 19), (6, 192, 19), (7, 0, 19),
    (8, 15, 19), (9, 207, 19), (10, 47, 19), (12, 15, 19)]
  | 62 => [(3, 0, 19), (4, 7, 19), (8, 0, 19), (9, 33, 19),
    (10, 194, 19), (13, 197, 19), (14, 38, 19), (15, 7, 19)]
  | 63 => [(3, 0, 19), (4, 0, 33), (7, 0, 19), (8, 261, 19),
    (9, 261, 19), (10, 0, 19), (14, 0, 19), (15, 261, 19)]
  | 64 => [(3, 0, 20), (4, 0, 34), (7, 0, 20), (8, 0, 20),
    (9, 0, 20), (10, 96, 20), (13, 0, 20), (14, 96, 20)]
  | 65 => [(3, 0, 20), (4, 0, 20), (7, 0, 20), (8, 0, 20),
    (9, 0, 20), (10, 96, 20), (12, 0, 20), (15, 0, 20)]
  | 66 => [(3, 0, 20), (4, 0, 20), (7, 301, 20), (8, 0, 20),
    (9, 301, 20), (10, 0, 20), (12, 301, 20), (14, 301, 20)]
  | 67 => [(3, 0, 21), (4, 0, 35), (7, 0, 21), (8, 261, 21),
    (9, 261, 21), (10, 326, 21), (11, 0, 21), (15, 28, 21)]
  | 68 => [(3, 0, 21), (4, 0, 36), (7, 31, 36), (8, 0, 21),
    (9, 0, 21), (10, 31, 21), (11, 31, 21), (12, 31, 21)]
  | 69 => [(3, 0, 21), (4, 33, 21), (6, 266, 21), (7, 254, 21),
    (8, 241, 21), (9, 261, 21), (11, 46, 21), (12, 15, 21)]
  | 70 => [(3, 0, 21), (4, 33, 21), (6, 0, 21), (7, 33, 21),
    (8, 14, 21), (9, 47, 21), (10, 47, 21), (13, 14, 21)]
  | 71 => [(3, 0, 21), (4, 0, 21), (5, 0, 21), (6, 96, 21),
    (8, 12, 21), (9, 12, 21), (10, 108, 21), (15, 12, 21)]
  | 72 => [(2, 0, 21), (3, 1, 21), (4, 6, 21), (5, 7, 21),
    (8, 10, 21), (9, 11, 21), (14, 12, 21), (15, 13, 21)]
  | 73 => [(1, 0, 21), (2, 3, 21), (4, 5, 21), (7, 6, 21),
    (8, 9, 21), (11, 10, 21), (13, 12, 21), (14, 15, 21)]
  | _ => []


def layoutValid (s : Fin 74) (w : Mask × Fin 384 × Fin 37) : Bool :=
  let A := actionAt w.2.1
  let target := ((supportAt s).map A.toEmbedding, A w.1)
  if w.2.2.val < 22 then decide (target ∈ unionLayouts (Fin.ofNat 22 w.2.2.val))
  else decide (target = remaining (Fin.ofNat 15 (w.2.2.val - 22)))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem every_layout (s : Fin 74) :
    (layoutWitnesses s).all (layoutValid s) = true ∧
      ((layoutWitnesses s).map Prod.fst).toFinset = (univ : Finset Mask) \ supportAt s := by
  fin_cases s <;> decide +kernel

/-- One empty bank and eight pure banks give one of the fifteen configurations
that survive the uncoloured incidence constraints. -/
theorem exists_remaining_layout {K : Profile} {P : Finset Mask} {q : Mask}
    (h : Admissible K P {q}) (hP : P.card = 8) (hq : q ∉ P) :
    ∃ (s : Fin 15) (E : Mask ≃ Mask) (π : Equiv.Perm (Fin 4)),
      (P.map E.toEmbedding, E q) = remaining s ∧
      ∀ p i, E (maskFlip p i) = maskFlip (E p) (π i) := by
  obtain ⟨s, A, σ, hA, hS⟩ := support_covered P hP
  have hn : A q ∈ (univ : Finset Mask) \ supportAt s := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    rw [← hS]
    simpa only [mem_map_equiv, A.symm_apply_apply] using hq
  rw [← (every_layout s).2] at hn
  obtain ⟨w, hw, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  let B := actionAt w.2.1
  let E := A.trans B
  let π := σ.trans (axesAt w.2.1)
  have hE (p : Mask) (i : Fin 4) : E (maskFlip p i) = maskFlip (E p) (π i) := by
    simp only [E, π, Equiv.trans_apply, hA, B, actionAt_flip]
  have hmap : P.map E.toEmbedding = (supportAt s).map B.toEmbedding := by
    rw [show E.toEmbedding = A.toEmbedding.trans B.toEmbedding from rfl, ← map_map, hS]
  have hz : E q = B w.1 := by simpa only [E, Equiv.trans_apply] using congrArg B he.symm
  have ho := List.all_eq_true.mp (every_layout s).1 w hw
  change (if w.2.2.val < 22 then
      decide (((supportAt s).map B.toEmbedding, B w.1) ∈ unionLayouts (Fin.ofNat 22 w.2.2.val))
    else decide (((supportAt s).map B.toEmbedding, B w.1) =
      remaining (Fin.ofNat 15 (w.2.2.val - 22)))) = true at ho
  rw [← hmap, ← hz] at ho
  split at ho
  · have hRel := h.reindex E π hE
    rw [map_singleton] at hRel
    exact (union_impossible _ _ _ _ (of_decide_eq_true ho) hRel).elim
  · exact ⟨_, E, π, of_decide_eq_true ho, hE⟩

#print axioms exists_remaining_layout

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyUnionCover
