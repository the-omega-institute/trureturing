/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target15/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target15/Upper.forces_eleven; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target15/Upper.roots_checked
   digest: Decode packed chains and prefix trees for EGcw. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Packed.Packed8.Packed8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Packed.Packed9.Packed9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Packed.Packed10.Packed10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Packed.Packed11.Packed11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15.Packed.RootIds.RootIds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaTen YoshidaChainProjection

def edges : Edges 6 := ![(0, 3), (1, 4), (2, 4), (0, 5), (1, 5), (4, 5)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

theorem edges_distinct : Function.Injective (edge edges) := by decide

abbrev target := graph edges edges_ne

def table : PatternTable where
  count
    | 8 => 696
    | 9 => 36
    | 10 => 37
    | 11 => 19
    | _ => 0
  read n i :=
    let packed := match n with
      | 8 => Packed.packed8
      | 9 => Packed.packed9
      | 10 => Packed.packed10
      | 11 => Packed.packed11
      | _ => .page 0
    let width := edgeWidth n
    _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaNine.Replay.unpackPattern 186 width (packed.read (186 + 2 * width) i)

def root : Nat → Tree 3
  | 904 => branch [
    (0, leaf 1),
    (1, leaf 2),
    (2, leaf 3),
    (3, leaf 6),
    (7, leaf 7),
    (14, leaf 8),
    (15, leaf 9),
    (30, leaf 10),
    (31, branch [
      (0, leaf 1),
      (1, leaf 3),
      (2, leaf 5),
      (3, leaf 6),
      (7, leaf 8),
      (14, leaf 10),
      (15, leaf 13),
      (31, branch [
        (0, leaf 1),
        (1, leaf 4),
        (3, leaf 7),
        (7, leaf 10),
        (15, leaf 13),
        (31, leaf 16),
        (63, leaf 17)]),
      (62, leaf 14),
      (63, leaf 11),
      (95, leaf 15),
      (159, leaf 17),
      (287, leaf 19)]),
    (63, leaf 11),
    (95, leaf 12),
    (159, leaf 13)]
  | 4870 => branch [
    (0, leaf 14),
    (1, leaf 15),
    (2, leaf 16),
    (3, leaf 19),
    (7, leaf 20),
    (15, branch [
      (0, leaf 20),
      (1, leaf 24),
      (3, leaf 26),
      (7, leaf 28),
      (15, leaf 30),
      (16, leaf 31),
      (47, leaf 32),
      (48, leaf 33),
      (112, leaf 34),
      (240, leaf 35),
      (496, branch [
        (0, leaf 2),
        (1, leaf 5),
        (3, leaf 8),
        (7, leaf 11),
        (15, leaf 14),
        (31, leaf 18)]),
      (497, leaf 21),
      (498, leaf 25),
      (500, leaf 27),
      (504, leaf 29)]),
    (16, leaf 21),
    (17, leaf 22),
    (18, leaf 23),
    (19, leaf 24),
    (20, leaf 25),
    (23, leaf 4),
    (24, leaf 5),
    (31, leaf 17),
    (33, leaf 26),
    (34, leaf 27),
    (35, leaf 28),
    (36, leaf 29),
    (39, leaf 31),
    (40, leaf 32),
    (47, leaf 18),
    (48, leaf 33),
    (63, leaf 30),
    (79, leaf 34),
    (112, leaf 35),
    (143, leaf 36),
    (240, branch [
      (0, leaf 2),
      (1, leaf 4),
      (2, leaf 22),
      (3, leaf 7),
      (7, leaf 9),
      (15, leaf 36),
      (271, branch [
        (0, leaf 3),
        (1, leaf 6),
        (3, leaf 9),
        (7, leaf 12),
        (15, leaf 15),
        (31, leaf 19)]),
      (286, leaf 37),
      (287, leaf 23),
      (303, leaf 12),
      (335, leaf 16),
      (399, leaf 18)])]
  | i => leaf (Packed.rootIds.read 10 i)

def checkRoot (i : Nat) : Bool :=
  checkTree table 3 8 (catalog8 i) (root i)

set_option linter.style.longLine.maxLineLength 123

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target15
