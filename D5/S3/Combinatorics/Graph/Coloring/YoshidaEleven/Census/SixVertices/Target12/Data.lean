/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target12/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target12/Upper.forces_eleven; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target12/Upper.roots_checked
   digest: Decode packed chains and prefix trees for EAN_. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target12.Packed.Packed8.Packed8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target12.Packed.Packed9.Packed9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target12.Packed.Packed10.Packed10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target12.Packed.Packed11.Packed11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target12.Packed.RootIds.RootIds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target12

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaTen YoshidaChainProjection

def edges : Edges 6 := ![(0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (3, 5)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

theorem edges_distinct : Function.Injective (edge edges) := by decide

abbrev target := graph edges edges_ne

def table : PatternTable where
  count
    | 8 => 761
    | 9 => 42
    | 10 => 26
    | 11 => 18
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
    (3, leaf 3),
    (7, leaf 4),
    (15, leaf 5),
    (31, branch [
      (0, leaf 1),
      (1, leaf 3),
      (3, leaf 5),
      (7, leaf 7),
      (15, leaf 9),
      (31, branch [
        (0, leaf 1),
        (1, leaf 4),
        (3, leaf 7),
        (7, leaf 10),
        (15, leaf 13),
        (31, leaf 16),
        (63, leaf 17)]),
      (63, leaf 11),
      (95, leaf 13),
      (159, leaf 15),
      (287, leaf 17)]),
    (63, leaf 7),
    (95, leaf 8),
    (159, leaf 10)]
  | 4838 => branch [
    (0, leaf 12),
    (1, leaf 13),
    (2, leaf 14),
    (3, leaf 15),
    (5, leaf 16),
    (6, leaf 17),
    (7, leaf 18),
    (11, leaf 19),
    (13, leaf 21),
    (14, leaf 24),
    (15, leaf 27),
    (27, leaf 25),
    (30, leaf 22),
    (39, leaf 6)]
  | 4870 => branch [
    (0, leaf 28),
    (1, leaf 29),
    (2, leaf 30),
    (3, leaf 31),
    (5, leaf 32),
    (6, leaf 33),
    (7, leaf 34),
    (11, leaf 35),
    (13, leaf 36),
    (14, leaf 37),
    (15, branch [
      (0, leaf 10),
      (16, leaf 18),
      (48, leaf 19),
      (112, leaf 20),
      (240, leaf 21),
      (496, branch [
        (0, leaf 2),
        (1, leaf 5),
        (3, leaf 8),
        (7, leaf 11),
        (15, leaf 14),
        (31, leaf 18)]),
      (497, leaf 23),
      (498, leaf 24),
      (500, leaf 25),
      (504, leaf 26)]),
    (16, leaf 38),
    (17, leaf 26),
    (18, leaf 23),
    (39, leaf 6),
    (46, leaf 39),
    (48, leaf 40),
    (79, leaf 9),
    (112, leaf 41),
    (143, leaf 11),
    (240, branch [
      (0, leaf 2),
      (1, leaf 4),
      (3, leaf 6),
      (7, leaf 8),
      (15, leaf 22),
      (271, branch [
        (0, leaf 3),
        (1, leaf 6),
        (3, leaf 9),
        (7, leaf 12),
        (15, leaf 15),
        (31, leaf 18)]),
      (287, leaf 23),
      (303, leaf 12),
      (335, leaf 14),
      (399, leaf 16)]),
    (244, leaf 20),
    (248, leaf 42)]
  | i => leaf (Packed.rootIds.read 10 i)

def checkRoot (i : Nat) : Bool :=
  checkTree table 3 8 (catalog8 i) (root i)

set_option linter.style.longLine.maxLineLength 123

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target12
