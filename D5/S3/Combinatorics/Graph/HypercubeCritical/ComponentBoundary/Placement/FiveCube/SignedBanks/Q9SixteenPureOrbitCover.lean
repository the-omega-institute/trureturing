/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SixteenPureOrbitCover
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The single exterior neighbour condition bounds the fully pure colourings to 23 group orbits. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixteenPureModularRepresentatives
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9UniqueCutWord
import Mathlib.Combinatorics.Colex
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits

/-! Both colours forbid a transverse receiver with exactly one source.
This reduces the fully pure orbit cover to 23 representatives. -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureOrbitCover

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open private actionAt actionAt_flip axesAt from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedEightPureOrbits

private def representative (k : Fin 23) : Finset Mask :=
  match k.val with
  | 0 => {2, 3, 4, 5, 8, 9}
  | 1 => {1, 2, 5, 6, 9, 10}
  | 2 => {3, 5, 6, 9, 10}
  | 3 => {1, 2, 4, 5, 6, 8, 9, 10}
  | 4 => {3, 4, 5, 6, 8, 9, 10}
  | 5 => {1, 2, 3, 7, 11}
  | 6 => {1, 2, 4, 7, 8, 11}
  | 7 => {1, 2, 3, 4, 7, 8, 11}
  | 8 => {4, 5, 6, 7, 8, 9, 10, 11}
  | 9 => {3, 5, 6, 9, 10, 12}
  | 10 => {1, 2, 5, 6, 7, 8, 11, 12}
  | 11 => {1, 2, 6, 7, 9, 11, 12}
  | 12 => {1, 2, 5, 6, 7, 9, 11, 12}
  | 13 => {3, 4, 6, 7, 8, 9, 11, 12}
  | 14 => {2, 5, 6, 7, 8, 9, 11, 12}
  | 15 => {1, 2, 3, 4, 5, 7, 11, 13}
  | 16 => {1, 2, 4, 7, 8, 11, 13}
  | 17 => {1, 2, 3, 4, 7, 8, 11, 13}
  | 18 => {1, 4, 6, 7, 8, 10, 11, 13}
  | 19 => {1, 2, 4, 7, 8, 11, 13, 14}
  | 20 => {1, 2, 3, 4, 5, 6, 8, 15}
  | 21 => {1, 2, 3, 5, 6, 7, 11, 15}
  | 22 => {1, 2, 4, 7, 9, 10, 12, 15}
  | _ => ∅

private theorem representative_mem (k : Fin 23) :
    representative k ∈ Q9SixteenPureModularRepresentatives.representatives := by
  fin_cases k <;> decide

/-- Each transverse vertex has zero, two, three, or four opposite-colour neighbours. -/
def NoUniqueCut (S : Finset Mask) : Prop :=
  ∀ p ∈ (univ : Finset Mask),
    ((univ : Finset (Fin 4)).filter fun i => (maskFlip p i ∈ S) ≠ (p ∈ S)).card ≠ 1

instance (S : Finset Mask) : Decidable (NoUniqueCut S) := by unfold NoUniqueCut; infer_instance

private abbrev Witness := Fin 23 × Fin 384 × Bool

private def image (w : Witness) : Finset Mask :=
  (if w.2.2 then univ \ representative w.1 else representative w.1).map
    (actionAt w.2.1).toEmbedding

private def witnesses (n : Fin 7) : List Witness :=
  match n.val with
  | 0 => [
      (2, 0, false), (5, 0, false), (2, 2, false), (2, 1, false), (2, 32, false),
      (2, 95, false), (2, 80, false), (2, 47, false), (2, 15, false), (5, 6, false),
      (2, 36, false), (2, 33, false), (2, 88, false), (2, 94, false), (2, 81, false),
      (2, 46, false), (2, 14, false), (5, 10, false), (5, 5, false), (2, 91, false),
      (2, 93, false), (2, 39, false), (2, 34, false), (2, 45, false), (2, 82, false),
      (2, 13, false), (5, 9, false), (2, 7, false), (2, 4, false), (2, 11, false),
      (2, 84, false), (2, 43, false), (2, 8, false), (2, 40, false), (2, 87, false),
      (5, 15, false), (5, 4, false), (2, 12, false), (5, 8, false), (2, 42, false),
      (2, 86, false), (5, 14, false), (5, 13, false), (5, 12, false)]
  | 1 => [
      (0, 0, false), (0, 96, false), (1, 0, false), (1, 256, false), (6, 0, false),
      (1, 257, false), (1, 258, false), (1, 259, false), (0, 224, false), (1, 32, false),
      (1, 176, false), (1, 128, false), (1, 80, false), (0, 368, false), (9, 0, false),
      (6, 32, false), (1, 177, false), (1, 129, false), (6, 131, false), (6, 80, false),
      (6, 179, false), (6, 261, false), (9, 1, false), (1, 180, false), (1, 181, false),
      (1, 136, false), (1, 137, false), (0, 14, false), (6, 128, false), (1, 82, false),
      (1, 34, false), (6, 35, false), (6, 176, false), (6, 83, false), (9, 2, false),
      (6, 262, false), (1, 84, false), (1, 86, false), (1, 40, false), (1, 42, false),
      (0, 109, false), (1, 4, false), (6, 5, false), (6, 256, false), (9, 4, false),
      (6, 85, false), (6, 182, false), (1, 8, false), (1, 12, false), (0, 235, false),
      (9, 7, false), (0, 375, false), (6, 259, false), (6, 181, false), (6, 86, false),
      (6, 9, false), (6, 41, false), (6, 138, false), (6, 137, false), (6, 42, false),
      (6, 12, false), (6, 263, false), (0, 371, false), (0, 227, false), (6, 183, false),
      (0, 373, false), (6, 87, false), (0, 374, false), (6, 139, false), (6, 43, false),
      (6, 13, false), (0, 233, false), (0, 234, false), (1, 13, false), (0, 101, false),
      (0, 105, false), (0, 108, false), (1, 43, false), (1, 87, false), (0, 6, false),
      (0, 10, false), (0, 12, false), (1, 139, false), (1, 183, false), (1, 263, false)]
  | 2 => [
      (4, 0, false), (7, 0, false), (4, 1, false), (4, 2, false), (4, 32, false),
      (4, 128, false), (4, 80, false), (4, 176, false), (4, 256, false), (11, 0, false),
      (11, 16, false), (4, 15, false), (7, 32, false), (4, 33, false), (11, 32, false),
      (7, 133, false), (7, 131, false), (4, 81, false), (7, 185, false), (16, 0, false),
      (7, 265, false), (7, 80, false), (7, 179, false), (7, 261, false), (11, 44, false),
      (4, 14, false), (4, 36, false), (11, 22, false), (4, 47, false), (11, 10, false),
      (4, 46, false), (4, 88, false), (4, 95, false), (4, 94, false), (7, 128, false),
      (4, 130, false), (11, 35, false), (7, 38, false), (7, 35, false), (4, 178, false),
      (7, 90, false), (16, 3, false), (7, 266, false), (11, 47, false), (4, 13, false),
      (7, 176, false), (7, 83, false), (7, 262, false), (4, 132, false), (11, 5, false),
      (4, 143, false), (11, 25, false), (4, 141, false), (4, 184, false), (4, 191, false),
      (4, 189, false), (7, 6, false), (7, 5, false), (4, 260, false), (16, 5, false),
      (7, 92, false), (7, 188, false), (11, 15, false), (4, 43, false), (11, 31, false),
      (4, 139, false), (4, 264, false), (4, 271, false), (4, 267, false), (4, 87, false),
      (4, 183, false), (4, 263, false), (7, 271, false), (16, 6, false), (7, 191, false),
      (7, 95, false), (16, 9, false), (16, 10, false), (16, 12, false), (16, 15, false),
      (7, 10, false), (7, 44, false), (7, 143, false), (7, 9, false), (7, 140, false),
      (7, 47, false), (7, 256, false), (7, 85, false), (7, 182, false), (7, 41, false),
      (7, 138, false), (7, 15, false), (11, 19, false), (11, 3, false), (4, 259, false),
      (7, 267, false), (4, 12, false), (11, 46, false), (11, 34, false), (7, 263, false),
      (11, 37, false), (4, 181, false), (7, 189, false), (4, 42, false), (11, 14, false),
      (4, 86, false), (7, 94, false), (4, 137, false), (11, 29, false), (16, 14, false),
      (4, 269, false), (4, 270, false), (11, 30, false), (11, 13, false), (7, 141, false),
      (7, 46, false), (11, 4, false), (4, 187, false), (4, 190, false), (11, 24, false),
      (4, 135, false), (4, 142, false), (7, 183, false), (11, 43, false), (7, 139, false),
      (7, 14, false), (11, 20, false), (4, 91, false), (4, 93, false), (11, 8, false),
      (4, 39, false), (4, 45, false), (11, 40, false), (7, 87, false), (7, 43, false),
      (7, 13, false), (4, 7, false), (4, 11, false), (7, 259, false), (7, 181, false),
      (7, 86, false), (7, 137, false), (7, 42, false), (7, 12, false)]
  | 3 => [
      (3, 0, false), (3, 3, false), (8, 0, false), (3, 32, false), (3, 80, false),
      (10, 0, false), (3, 44, true), (12, 0, false), (13, 0, false), (14, 0, false),
      (3, 92, true), (12, 96, false), (13, 16, false), (14, 96, false), (10, 16, false),
      (12, 16, false), (14, 16, false), (12, 112, false), (14, 112, false), (10, 32, false),
      (12, 9, true), (3, 10, true), (14, 1, false), (13, 1, false), (15, 0, false),
      (17, 0, false), (17, 32, false), (15, 16, false), (17, 80, false), (15, 48, false),
      (10, 80, false), (12, 21, true), (14, 17, false), (18, 0, false), (13, 17, false),
      (3, 6, true), (3, 37, false), (8, 32, false), (3, 90, true), (12, 224, false),
      (13, 48, false), (14, 224, false), (10, 48, false), (12, 48, false), (14, 48, false),
      (14, 240, false), (12, 121, true), (10, 64, false), (12, 51, true), (14, 49, false),
      (18, 32, false), (13, 49, false), (3, 38, true), (8, 80, false), (14, 368, false),
      (14, 352, false), (18, 80, false), (10, 269, true), (10, 187, true), (3, 89, false),
      (12, 227, true), (12, 101, true), (10, 135, true), (10, 128, false), (12, 106, true),
      (3, 9, true), (14, 98, false), (13, 18, false), (15, 96, false), (17, 96, false),
      (17, 35, false), (10, 176, false), (12, 118, true), (14, 114, false), (18, 3, false),
      (15, 112, false), (17, 83, false), (15, 51, false), (13, 2, false), (3, 5, true),
      (12, 236, true), (3, 41, true), (14, 228, false), (13, 52, false), (3, 86, false),
      (8, 128, false), (10, 144, false), (14, 144, false), (12, 60, true), (14, 208, false),
      (12, 26, true), (10, 160, false), (14, 146, false), (12, 63, false), (18, 128, false),
      (14, 376, false), (8, 176, false), (14, 288, false), (18, 176, false), (10, 286, true),
      (10, 91, true), (12, 239, false), (3, 42, false), (12, 6, true), (10, 39, true),
      (13, 53, true), (3, 85, true), (15, 224, false), (17, 102, false), (17, 5, false),
      (10, 256, false), (14, 244, false), (12, 127, false), (18, 37, false), (10, 272, false),
      (14, 212, false), (12, 31, false), (18, 134, false), (14, 360, false), (14, 296, false),
      (8, 256, false), (18, 256, false), (10, 174, true), (10, 77, true), (12, 111, false),
      (12, 15, false), (3, 12, false), (10, 7, true), (17, 38, false), (17, 6, false),
      (17, 101, false), (18, 89, false), (18, 186, false), (18, 268, false), (10, 158, true),
      (10, 61, true), (10, 27, true), (17, 90, false), (19, 0, false), (17, 91, true),
      (17, 88, true), (17, 100, true), (17, 7, true), (17, 39, true), (17, 4, true),
      (17, 103, true), (17, 36, true), (3, 15, false), (15, 225, true), (17, 82, true),
      (15, 113, true), (15, 18, true), (13, 3, true), (3, 35, true), (13, 19, true),
      (3, 83, true), (17, 34, true), (17, 97, true), (17, 2, true), (3, 47, false),
      (15, 97, true), (3, 95, false), (15, 2, true), (20, 0, false), (12, 229, false),
      (12, 99, false), (10, 129, false), (12, 234, true), (12, 3, false), (10, 34, false),
      (20, 16, false), (12, 115, false), (10, 177, false), (12, 19, false), (10, 82, false),
      (18, 2, false), (10, 19, false), (12, 23, true), (12, 119, true), (14, 115, false),
      (14, 19, false), (21, 0, false), (10, 3, false), (12, 11, true), (12, 107, true),
      (3, 8, true), (14, 99, false), (14, 3, false), (21, 16, false), (15, 50, false),
      (3, 4, true), (12, 108, true), (12, 12, true), (10, 4, false), (12, 124, true),
      (20, 48, false), (10, 257, false), (12, 53, false), (10, 68, false), (18, 36, false),
      (10, 53, false), (14, 245, false), (12, 55, true), (12, 126, false), (14, 53, false),
      (12, 28, true), (12, 58, true), (20, 144, false), (10, 274, false), (10, 164, false),
      (18, 132, false), (10, 150, false), (14, 214, false), (14, 150, false), (12, 59, false),
      (12, 29, false), (10, 24, false), (10, 56, false), (18, 88, false), (10, 152, false),
      (18, 184, false), (18, 264, false), (22, 0, false), (10, 156, true), (10, 60, true),
      (10, 154, true), (10, 26, true), (10, 57, true), (10, 25, true), (17, 89, true),
      (10, 73, false), (14, 361, false), (10, 170, false), (14, 298, false), (22, 16, false),
      (10, 172, true), (10, 76, true), (18, 260, true), (10, 168, true), (10, 72, true),
      (12, 56, false), (14, 148, true), (10, 166, true), (10, 148, true), (20, 146, true),
      (12, 30, false), (12, 57, true), (12, 110, false), (10, 6, true), (12, 14, false),
      (3, 13, false), (14, 52, true), (12, 52, true), (10, 69, true), (10, 52, true),
      (12, 54, false), (20, 49, true), (12, 125, false), (12, 13, false), (10, 5, true),
      (12, 109, false), (3, 14, false), (17, 37, true), (21, 32, false), (10, 37, false),
      (12, 4, false), (12, 237, true), (3, 40, true), (14, 229, false), (10, 89, false),
      (14, 377, false), (10, 284, false), (22, 48, false), (14, 290, true), (10, 282, true),
      (10, 90, true), (18, 178, true), (10, 280, true), (10, 88, true), (12, 24, false),
      (14, 210, true), (10, 278, true), (10, 146, true), (20, 148, true), (12, 62, false),
      (12, 25, true), (12, 238, false), (10, 38, true), (3, 43, false), (12, 7, true),
      (3, 87, false), (18, 130, true), (10, 276, true), (10, 162, true), (20, 150, true),
      (12, 61, true), (12, 27, true), (10, 36, true), (12, 5, true), (3, 84, true),
      (21, 33, true), (14, 2, true), (21, 17, true), (15, 19, true), (3, 34, true),
      (14, 18, true), (12, 18, true), (10, 83, true), (10, 18, true), (12, 22, false),
      (12, 114, true), (20, 17, true), (12, 2, true), (10, 35, true), (12, 235, false),
      (3, 46, false), (17, 3, true), (10, 2, true), (12, 10, false), (3, 82, true),
      (21, 1, true), (12, 98, true), (12, 228, true), (3, 94, false), (20, 1, true),
      (15, 3, true), (21, 128, false), (10, 134, false), (12, 100, false), (12, 226, false),
      (3, 88, true), (10, 186, false), (10, 268, false), (22, 144, false), (14, 369, true),
      (14, 353, true), (10, 265, true), (10, 185, true), (18, 81, true), (10, 264, true),
      (10, 184, true), (14, 225, true), (12, 120, false), (14, 241, true), (10, 261, true),
      (10, 49, true), (12, 49, true), (20, 52, true), (12, 122, true), (12, 225, true),
      (10, 133, true), (3, 91, false), (12, 103, true), (3, 39, false), (18, 33, true),
      (10, 260, true), (10, 65, true), (12, 50, false), (20, 53, true), (12, 123, true),
      (10, 132, true), (12, 102, true), (3, 36, true), (21, 130, true), (14, 97, true),
      (14, 113, true), (12, 113, true), (10, 179, true), (10, 17, true), (12, 117, false),
      (12, 17, true), (20, 18, true), (12, 97, true), (10, 131, true), (3, 93, false),
      (12, 231, true), (21, 18, true), (15, 115, true), (3, 81, true), (17, 99, true),
      (10, 1, true), (12, 105, false), (12, 1, true), (3, 45, false), (12, 232, false),
      (20, 2, true), (3, 33, true), (21, 2, true), (15, 99, true), (3, 7, false),
      (18, 1, true), (10, 178, true), (10, 81, true), (12, 20, false), (12, 116, false),
      (20, 19, true), (10, 130, true), (12, 230, true), (10, 33, true), (12, 233, false),
      (3, 11, false), (12, 8, false), (12, 104, false), (20, 3, true), (15, 49, true),
      (17, 81, true), (15, 17, true), (15, 114, true), (21, 19, true), (17, 33, true),
      (17, 1, true), (17, 98, true), (15, 1, true), (15, 98, true), (21, 3, true),
      (3, 2, true), (21, 132, true), (3, 1, true), (21, 36, true), (15, 229, true),
      (15, 228, true), (21, 37, true), (21, 134, true)]
  | 4 => [
      (11, 41, true), (7, 136, true), (7, 180, true), (7, 258, true), (4, 10, true),
      (4, 6, true), (11, 9, true), (4, 44, true), (4, 38, true), (4, 92, true),
      (4, 90, true), (11, 21, true), (7, 40, true), (4, 9, true), (7, 84, true),
      (7, 257, true), (4, 5, true), (11, 26, true), (4, 140, true), (4, 188, true),
      (4, 185, true), (11, 6, true), (4, 133, true), (7, 8, true), (4, 41, true),
      (4, 138, true), (4, 266, true), (4, 265, true), (11, 38, true), (7, 142, true),
      (7, 45, true), (7, 11, true), (16, 13, true), (16, 11, true), (16, 8, true),
      (4, 182, true), (4, 262, true), (7, 190, true), (16, 7, true), (7, 270, true),
      (4, 85, true), (4, 261, true), (7, 93, true), (16, 4, true), (7, 269, true),
      (7, 4, true), (7, 7, true), (7, 82, true), (7, 177, true), (4, 35, true),
      (4, 131, true), (4, 83, true), (4, 179, true), (16, 2, true), (7, 91, true),
      (7, 187, true), (7, 34, true), (7, 39, true), (7, 129, true), (7, 135, true),
      (11, 42, true), (4, 8, true), (4, 4, true), (11, 12, true), (4, 40, true),
      (11, 28, true), (4, 136, true), (4, 268, true), (11, 39, true), (11, 36, true),
      (4, 84, true), (4, 180, true), (7, 268, true), (4, 186, true), (11, 7, true),
      (11, 27, true), (4, 134, true), (4, 34, true), (11, 2, true), (4, 82, true),
      (4, 258, true), (7, 186, true), (11, 18, true), (7, 134, true), (4, 89, true),
      (11, 23, true), (11, 11, true), (4, 37, true), (11, 17, true), (4, 129, true),
      (4, 177, true), (4, 257, true), (7, 89, true), (11, 1, true), (7, 37, true),
      (11, 45, true), (11, 33, true), (7, 260, true), (7, 178, true), (7, 81, true),
      (7, 264, true), (16, 1, true), (7, 184, true), (7, 88, true), (7, 130, true),
      (7, 132, true), (7, 33, true), (7, 36, true), (4, 3, true), (7, 3, true),
      (7, 1, true), (7, 2, true)]
  | 5 => [
      (1, 262, true), (1, 182, true), (1, 138, true), (1, 261, true), (1, 41, true),
      (1, 85, true), (1, 9, true), (6, 136, true), (6, 40, true), (6, 8, true),
      (6, 180, true), (6, 258, true), (9, 6, true), (6, 84, true), (9, 5, true),
      (6, 257, true), (1, 5, true), (6, 4, true), (1, 179, true), (1, 83, true),
      (9, 3, true), (6, 82, true), (6, 177, true), (1, 35, true), (6, 34, true),
      (1, 131, true), (6, 129, true), (1, 260, true), (0, 232, true), (0, 372, true),
      (0, 104, true), (0, 100, true), (1, 178, true), (0, 370, true), (0, 226, true),
      (1, 130, true), (0, 8, true), (0, 4, true), (1, 81, true), (0, 369, true),
      (0, 225, true), (1, 33, true), (6, 260, true), (6, 178, true), (6, 81, true),
      (6, 130, true), (6, 33, true), (0, 2, true), (0, 97, true), (1, 1, true),
      (6, 1, true)]
  | 6 => [
      (2, 41, true), (2, 9, true), (2, 85, true), (2, 10, true), (2, 5, true),
      (2, 6, true), (2, 83, true), (2, 44, true), (2, 35, true), (2, 38, true),
      (2, 92, true), (2, 90, true), (5, 11, true), (2, 89, true), (2, 37, true),
      (5, 7, true), (2, 3, true), (5, 1, true), (5, 2, true), (5, 3, true)]

  | _ => []

private def supportCode (S : Finset Mask) : ℕ := ∑ p ∈ S, 2 ^ p.val

private def decode (n : ℕ) : Finset Mask := univ.filter fun p => n.testBit p.val

private def valEmbedding : Mask ↪ ℕ := ⟨Fin.val, fun _ _ h => Fin.ext h⟩

private theorem bitIndices_supportCode (S : Finset Mask) :
    (supportCode S).bitIndices.toFinset = S.map valEmbedding := by
  rw [← Finset.toFinset_bitIndices_sum_two_pow (S.map valEmbedding), sum_map]
  rfl

private theorem decode_supportCode (S : Finset Mask) : decode (supportCode S) = S := by
  have h := bitIndices_supportCode S
  let E := valEmbedding
  ext p
  have hp : p.val ∈ (S.map E) ↔ p ∈ S := by
    change E p ∈ (S.map E) ↔ p ∈ S
    simp
  simp only [decode, mem_filter, mem_univ, true_and]
  rw [← hp, show E = valEmbedding from rfl, ← h, List.mem_toFinset, Nat.mem_bitIndices]

private theorem supportCode_lt (S : Finset Mask) : supportCode S < 65536 := by
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f := fun p : Mask => (2 : ℕ) ^ p.val) (fun _ _ _ => Nat.zero_le _)
  exact lt_of_le_of_lt h (by decide)

private def codes (n : Fin 7) : List ℕ :=
  match n.val with
  | 0 => [
      1640, 2190, 2450, 2452, 4712, 5224, 5672, 5704, 5728, 8370, 8582, 8596, 10262, 10388,
      10516, 10628, 10640, 11010, 16596, 16774, 16786, 18454, 18578, 18706, 18818, 18832, 19716, 24598,
      24710, 24838, 24962, 24964, 26630, 26642, 26644, 28944, 33000, 34400, 36360, 37448, 37928, 45600,
      54336, 59520]
  | 1 => [
      828, 1370, 1638, 1904, 2454, 2992, 3536, 3808, 4454, 4698, 4940, 5180, 5418, 5654,
      5736, 8598, 9100, 10300, 10390, 10518, 10630, 10642, 10644, 12740, 13000, 15380, 15400, 15552,
      16790, 17802, 18522, 18582, 18710, 18822, 18834, 18836, 20898, 21672, 23058, 23112, 23200, 24678,
      24726, 24854, 24966, 24978, 24980, 26118, 26208, 26248, 26646, 26728, 26758, 26770, 26772, 26886,
      26898, 26900, 27010, 27012, 27024, 34408, 34438, 34918, 37480, 37522, 37992, 38036, 38440, 38472,
      38496, 39202, 39236, 39312, 41050, 42250, 42320, 42372, 43092, 49212, 49932, 49968, 50050, 51250,
      57358]
  | 2 => [
      1912, 2462, 2996, 3538, 4972, 5482, 5692, 5722, 5734, 6854, 7334, 7904, 8630, 9116,
      9938, 10398, 10422, 10556, 10638, 10646, 10674, 11030, 11142, 11154, 11618, 11728, 12742, 13466,
      14024, 14666, 14788, 15382, 15464, 15508, 16854, 17818, 18100, 18590, 18646, 18778, 18830, 18838,
      18900, 19300, 19376, 19734, 19846, 19860, 20902, 21148, 22184, 22828, 22946, 23062, 23144, 23186,
      24758, 24790, 24934, 24982, 25010, 25044, 25432, 25484, 25912, 25994, 26134, 26216, 26246, 26684,
      26714, 26726, 26766, 26774, 26802, 26836, 26902, 27014, 27026, 27028, 27398, 27410, 27522, 27910,
      27924, 28036, 28950, 29074, 29076, 30994, 30996, 31120, 33622, 34102, 34406, 34536, 34672, 34712,
      35192, 36456, 37150, 37466, 37608, 37708, 37796, 37948, 38120, 38186, 38338, 38504, 39314, 39316,
      39476, 40018, 40488, 40520, 41324, 42374, 42388, 42524, 43094, 43348, 45672, 46150, 46632, 46688,
      49514, 50054, 50066, 50714, 51254, 51506, 53798, 54376, 54856, 54880, 57374, 57614, 59526, 59538,
      59540, 59778, 59780, 59792]
  | 3 => [
      1910, 3814, 4080, 4958, 5438, 6630, 6862, 6886, 7128, 7140, 7342, 7398, 7608, 7650,
      7830, 7846, 7860, 7878, 7890, 9690, 9946, 9970, 10200, 10212, 10430, 10654, 10678, 11150,
      11158, 11186, 11610, 11626, 11640, 11730, 11892, 12130, 13018, 13260, 13498, 13530, 13740, 13770,
      13974, 13978, 13980, 14022, 14034, 14694, 14698, 14700, 14790, 14940, 15178, 15420, 15450, 15462,
      15510, 15558, 15570, 15658, 15690, 15714, 15810, 17340, 18108, 18164, 18360, 18402, 18654, 18846,
      18902, 19260, 19308, 19320, 19380, 19854, 19862, 19924, 20082, 20324, 21180, 21212, 21420, 21450,
      21692, 21930, 22166, 22170, 22172, 22182, 22196, 22886, 22890, 22892, 22950, 23100, 23130, 23142,
      23190, 23206, 23220, 23340, 23372, 23396, 23460, 23610, 23852, 24822, 25014, 25046, 25404, 25452,
      25464, 25500, 25946, 25962, 25976, 26010, 26172, 26202, 26214, 26262, 26266, 26268, 26424, 26456,
      26480, 26520, 26782, 26806, 26838, 26940, 26970, 26982, 26986, 26988, 27000, 27022, 27030, 27058,
      27092, 27414, 27526, 27538, 27926, 28038, 28052, 28384, 28422, 29078, 29106, 29140, 29262, 29528,
      29742, 30008, 30998, 31122, 31124, 31432, 31506, 31912, 32020, 33150, 33630, 33654, 33660, 34110,
      34166, 34170, 34590, 34614, 34620, 34646, 34650, 34680, 34710, 34714, 34716, 34740, 34770, 35054,
      35190, 35194, 35196, 35320, 35700, 36210, 36494, 36584, 36760, 37182, 37214, 37230, 37662, 37686,
      37692, 37718, 37734, 37740, 37782, 37788, 37798, 37812, 37830, 38174, 38198, 38230, 38234, 38246,
      38250, 38294, 38298, 38310, 38342, 38354, 38430, 38454, 38460, 38486, 38490, 38502, 38550, 38554,
      38556, 38566, 38580, 38598, 38610, 38632, 39222, 39228, 39254, 39258, 39270, 39274, 39276, 39318,
      39334, 39366, 39478, 39510, 39526, 39574, 39590, 39604, 39622, 39732, 39780, 39844, 39856, 39990,
      40022, 40038, 40086, 40102, 40134, 40146, 40274, 40290, 40386, 40400, 40552, 41210, 41310, 41326,
      41340, 41452, 41820, 42270, 42300, 42326, 42330, 42342, 42346, 42360, 42390, 42394, 42450, 42526,
      42582, 42586, 42646, 42650, 42652, 42706, 42780, 42840, 42892, 42904, 43132, 43350, 43354, 43366,
      43370, 43372, 43384, 44370, 44386, 44572, 44810, 45390, 45746, 45800, 45988, 46110, 46166, 46170,
      46230, 46234, 46278, 46290, 46406, 46410, 46530, 46532, 46696, 47430, 47434, 47668, 47906, 48198,
      48210, 48212, 48450, 48680, 49404, 49470, 49518, 49530, 49642, 49950, 49974, 49980, 50010, 50022,
      50028, 50040, 50070, 50076, 50100, 50490, 50718, 50742, 50748, 50838, 50842, 50844, 50868, 50970,
      51000, 51082, 51096, 51322, 51510, 51516, 51558, 51562, 51564, 51576, 52020, 52068, 52762, 53004,
      53550, 53790, 53814, 53820, 53910, 53916, 53926, 53940, 54054, 54060, 54178, 54180, 54484, 54504,
      54722, 54888, 55590, 55596, 55846, 55858, 55860, 56100, 56402, 56644, 56904, 57454, 57630, 57660,
      57690, 57706, 57708, 57720, 58140, 58200, 58650, 58680, 58894, 58906, 58908, 59160, 59534, 59542,
      59570, 59604, 59624, 59782, 59794, 59796, 60290, 60804, 61064, 61990, 62256, 62534, 62800, 63072,
      63888, 64160, 64704]
  | 4 => [
      7910, 10686, 11166, 11190, 11762, 12242, 14042, 14798, 15302, 15518, 15542, 15722, 18910, 19444,
      19870, 19926, 20404, 22204, 22958, 23198, 23254, 23404, 23974, 25078, 25564, 26042, 26294, 26326,
      26488, 26814, 26846, 26870, 27038, 27062, 27094, 27482, 27494, 27534, 27542, 27570, 27964, 28006,
      28046, 28054, 28116, 28438, 28550, 29110, 29142, 29596, 30106, 31036, 31066, 31126, 31154, 31188,
      31510, 31634, 32022, 32148, 34678, 34808, 36728, 37726, 37868, 38206, 38378, 39326, 39860, 40402,
      40508, 40538, 40680, 42422, 42908, 43388, 43862, 45932, 46534, 46652, 46694, 46824, 48214, 48744,
      50134, 51098, 51578, 52534, 54182, 54634, 54874, 54886, 55016, 55862, 56936, 57710, 58910, 59550,
      59574, 59606, 59790, 59798, 59826, 59860, 60294, 60306, 60806, 60820, 61726, 63080, 63890, 63892]
  | 5 => [
      12274, 15310, 15550, 20468, 23262, 23982, 26358, 27070, 27102, 27126, 27550, 27574, 27606, 28062,
      28086, 28118, 28518, 28566, 29660, 30138, 31134, 31158, 31190, 31578, 31638, 32060, 32150, 36856,
      39406, 40606, 42490, 44890, 46060, 46774, 47974, 48700, 50172, 53052, 54762, 54998, 56678, 56922,
      59806, 59830, 59862, 60310, 60822, 62268, 62810, 63078, 63894]
  | 6 => [
      27614, 27638, 28094, 28150, 28598, 28630, 31166, 31198, 31646, 31702, 32158, 32182, 59646, 60374,
      60854, 61326, 63902, 64434, 64980, 65256]
  | _ => []

set_option maxHeartbeats 7000000 in
private theorem image_codes (n : Fin 7) :
    (witnesses n).map (supportCode ∘ image) = codes n := by
  fin_cases n <;> decide

private theorem uniqueCutBits_eq_zero (S : Finset Mask) (h : NoUniqueCut S) :
    Q9UniqueCutWord.uniqueCutBits (supportCode S) % 65536 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro p
  change (Q9UniqueCutWord.uniqueCutBits (supportCode S) % 2 ^ 16).testBit p =
    (0 : ℕ).testBit p
  rw [Nat.testBit_mod_two_pow]
  by_cases hp : p < 16
  · let q : Mask := ⟨p, hp⟩
    have hc (i : Fin 4) : (maskFlip q i ∈ decode (supportCode S)) ≠
        (q ∈ decode (supportCode S)) ↔
          (supportCode S).testBit (maskFlip q i).val ≠ (supportCode S).testBit q.val := by
      simp only [decode, mem_filter, mem_univ, true_and]
      cases (supportCode S).testBit (maskFlip q i).val <;>
        cases (supportCode S).testBit q.val <;> decide
    simp only [hp, decide_true, Bool.true_and, Nat.zero_testBit, Bool.eq_false_iff]
    intro hb
    have he := (Q9UniqueCutWord.testBit_uniqueCutBits (supportCode S) q).mp hb
    have hh := h q (mem_univ _)
    rw [← decode_supportCode S] at hh
    exact hh (by simpa only [hc] using he)
  · simp [hp]

private def normalizedCode (z : ℕ) : Bool :=
  !z.testBit 0 && (5 ≤ z.bitIndices.length) && (z.bitIndices.length ≤ 11) && (Q9UniqueCutWord.uniqueCutBits z % 65536 == 0)

private def codeBlock (h : Fin 256) : Bool :=
  (List.range 256).all fun l =>
    let z := 256 * h.val + l
    !normalizedCode z ||
      (List.finRange 7).any fun n => ((codes n).filter fun w => w / 256 == h.val).contains z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem checked_blocks (h : Fin 256) : codeBlock h = true := by
  fin_cases h <;> decide +kernel


/-- Every normalized fully pure pattern satisfying the cut rule is a relabeling
of a verified modular representative, possibly with the colours exchanged. -/
theorem exists_representative {S : Finset Mask} (h0 : (0 : Mask) ∉ S)
    (hlo : 5 ≤ S.card) (hhi : S.card ≤ 11) (hcut : NoUniqueCut S) :
    ∃ (P : Finset Mask) (E : Mask ≃ Mask) (π : Equiv.Perm (Fin 4)) (swap : Bool),
      P ∈ Q9SixteenPureModularRepresentatives.representatives ∧
      (∀ p i, E (maskFlip p i) = maskFlip (E p) (π i)) ∧
      S = (if swap then univ \ P else P).map E.toEmbedding := by
  let z := supportCode S
  let h : Fin 256 := ⟨z / 256, by
    have hh : z < 65536 := supportCode_lt S
    omega⟩
  have hl : z % 256 ∈ List.range 256 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have ht := List.all_eq_true.mp (checked_blocks h) (z % 256) hl
  have he : 256 * h.val + z % 256 = z := Nat.div_add_mod z 256
  change (!normalizedCode (256 * h.val + z % 256) ||
    (List.finRange 7).any (fun n =>
      ((codes n).filter (fun w => w / 256 == h.val)).contains (256 * h.val + z % 256))) = true at ht
  rw [he] at ht
  have hcard : z.bitIndices.length = S.card := by
    rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup, bitIndices_supportCode, card_map]
  have hbit : z.testBit 0 = false := by
    have hz : (0 : Mask) ∉ decode z := by rwa [decode_supportCode]
    simpa [decode] using hz
  have hcut' : Q9UniqueCutWord.uniqueCutBits z % 65536 = 0 := uniqueCutBits_eq_zero S hcut
  have hz : normalizedCode z = true := by
    simp [normalizedCode, hbit, hcard, hlo, hhi, hcut']
  simp only [hz, Bool.not_true, Bool.false_or] at ht
  obtain ⟨n, _, hn⟩ := List.any_eq_true.mp ht
  have hn' : z ∈ codes n := (List.mem_filter.mp (List.contains_iff_mem.mp hn)).1
  rw [← image_codes n] at hn'
  obtain ⟨w, _, he⟩ := List.mem_map.mp hn'
  have he' : image w = S := by
    have hh := congrArg decode he
    simpa [Function.comp_def, z, decode_supportCode] using hh
  exact ⟨representative w.1, actionAt w.2.1, axesAt w.2.1, w.2.2,
    representative_mem _, actionAt_flip _, he'.symm⟩

#print axioms exists_representative

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureOrbitCover
