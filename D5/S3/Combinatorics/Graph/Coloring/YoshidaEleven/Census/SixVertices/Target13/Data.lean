/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target13/Data
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target13/Upper.forces_eleven; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/SixVertices/Target13/Upper.roots_checked
   digest: Decode packed chains and prefix trees for ECSw. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target13.Packed.Packed8.Packed8
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target13.Packed.Packed9.Packed9
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target13.Packed.Packed10.Packed10
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target13.Packed.Packed11.Packed11
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target13.Packed.RootIds.RootIds
import D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.PrefixTree

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target13

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaTen YoshidaChainProjection

def edges : Edges 6 := ![(0, 3), (0, 4), (1, 4), (0, 5), (2, 5), (4, 5)]

theorem edges_ne : ∀ i, (edges i).1 ≠ (edges i).2 := by decide

theorem edges_distinct : Function.Injective (edge edges) := by decide

abbrev target := graph edges edges_ne

def table : PatternTable where
  count
    | 8 => 637
    | 9 => 80
    | 10 => 27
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
    (1, leaf 3),
    (3, leaf 5),
    (7, leaf 7),
    (15, leaf 9),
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
    (63, leaf 11),
    (95, leaf 13),
    (159, leaf 14)]
  | 4838 => branch [
    (0, leaf 15),
    (1, leaf 16),
    (2, leaf 17),
    (3, leaf 18),
    (7, leaf 19),
    (15, leaf 20),
    (24, leaf 21),
    (25, leaf 22),
    (27, leaf 25),
    (31, leaf 23),
    (39, leaf 12),
    (50, leaf 24),
    (52, leaf 26),
    (56, leaf 27),
    (79, leaf 28),
    (143, leaf 29)]
  | 4870 => branch [
    (0, leaf 30),
    (1, leaf 31),
    (2, leaf 32),
    (3, leaf 34),
    (4, leaf 35),
    (5, leaf 40),
    (6, leaf 41),
    (7, leaf 43),
    (11, leaf 44),
    (13, leaf 45),
    (14, leaf 46),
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
    (16, leaf 47),
    (17, leaf 48),
    (18, leaf 49),
    (19, leaf 55),
    (20, leaf 50),
    (21, leaf 56),
    (22, leaf 57),
    (23, leaf 58),
    (24, leaf 59),
    (31, leaf 36),
    (33, leaf 51),
    (34, leaf 52),
    (35, leaf 63),
    (36, leaf 53),
    (37, leaf 60),
    (38, leaf 61),
    (39, leaf 64),
    (40, leaf 62),
    (43, leaf 65),
    (45, leaf 66),
    (46, leaf 67),
    (47, leaf 37),
    (48, leaf 68),
    (49, leaf 38),
    (50, leaf 39),
    (52, leaf 33),
    (56, leaf 42),
    (63, leaf 54),
    (71, leaf 69),
    (75, leaf 70),
    (77, leaf 71),
    (78, leaf 72),
    (79, leaf 73),
    (112, leaf 74),
    (135, leaf 75),
    (139, leaf 76),
    (141, leaf 77),
    (142, leaf 78),
    (143, leaf 79),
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
        (31, leaf 19)]),
      (287, leaf 27),
      (303, leaf 12),
      (335, leaf 14),
      (399, leaf 16)])]
  | 6138 => branch [
    (0, leaf 4),
    (2, leaf 6),
    (6, leaf 80),
    (7, leaf 2),
    (14, leaf 8),
    (22, leaf 10)]
  | i => leaf (Packed.rootIds.read 10 i)

def checkRoot (i : Nat) : Bool :=
  checkTree table 3 8 (catalog8 i) (root i)

set_option linter.style.longLine.maxLineLength 123

end D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven.Census.SixVertices.Target13
