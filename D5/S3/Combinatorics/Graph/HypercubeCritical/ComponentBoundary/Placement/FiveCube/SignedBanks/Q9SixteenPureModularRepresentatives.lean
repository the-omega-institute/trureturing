/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9SixteenPureModularRepresentatives
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact exterior row combinations leave six fully pure transverse colour representatives. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeRowCovariance
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-! Kernel checks of the modular obstructions for the fully pure colour representatives. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureModularRepresentatives

open Finset
open scoped BigOperators
open Q9IsotropicHuang (flipSign)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ModThreeRowCovariance (RowSupported not_rowSupported_of_row_certificate)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

private structure Obstruction where
  red : Finset Mask
  blueSide : Bool
  vanished : Mask
  rows : List (Mask × ZMod 3)
deriving DecidableEq

private def Obstruction.support (c : Obstruction) : Finset Mask :=
  if c.blueSide then univ \ c.red else c.red

private def Obstruction.rowSet (c : Obstruction) : Finset Mask := (c.rows.map Prod.fst).toFinset

private def Obstruction.weight (c : Obstruction) (p : Mask) : ZMod 3 :=
  (c.rows.lookup p).getD 0

private def Obstruction.Valid (c : Obstruction) : Prop :=
  c.vanished ∈ c.support ∧ Disjoint c.rowSet c.support ∧
  ∀ r ∈ c.support,
    (∑ p ∈ c.rowSet, ∑ i : Fin 4, if maskFlip p i = r then
      c.weight p * (flipSign i (cubeMask p) : ZMod 3) else 0) =
      if r = c.vanished then 1 else 0

private instance (c : Obstruction) : Decidable c.Valid := by unfold Obstruction.Valid; infer_instance


private def obstructionBlock (i : Fin 10) : List Obstruction :=
  match i.val with
  | 0 => [
  ⟨{1, 2, 3, 4, 5}, false, 1, [(9, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 6}, false, 1, [(9, 1)]⟩,
  ⟨{1, 2, 3, 4, 7}, false, 1, [(9, 1)]⟩,
  ⟨{1, 2, 3, 5, 7}, false, 1, [(9, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 7}, false, 1, [(9, 1)]⟩,
  ⟨{1, 2, 3, 5, 6, 7}, false, 1, [(9, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 7}, false, 1, [(9, 1)]⟩,
  ⟨{1, 2, 3, 4, 8}, false, 1, [(0, 1), (5, 1), (6, 2), (9, 1)]⟩,
  ⟨{1, 2, 3, 5, 8}, false, 1, [(0, 2), (6, 1), (9, 2)]⟩,
  ⟨{2, 3, 4, 5, 8}, false, 2, [(0, 1), (6, 1), (9, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 8}, false, 1, [(0, 1), (6, 1), (10, 2)]⟩,
  ⟨{1, 3, 5, 6, 8}, false, 1, [(0, 2), (9, 2)]⟩,
  ⟨{1, 2, 3, 5, 6, 8}, false, 1, [(9, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 8}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 7, 8}, false, 1, [(0, 1), (5, 1), (6, 2), (9, 1)]⟩,
  ⟨{1, 2, 4, 7, 8}, false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 3, 4, 7, 8}, false, 1, [(0, 1), (5, 1), (6, 2), (9, 1)]⟩,
  ⟨{1, 2, 3, 4, 7, 8}, false, 1, [(0, 1), (5, 1), (6, 2), (9, 1)]⟩,
  ⟨{1, 3, 5, 7, 8}, false, 1, [(0, 2), (9, 2)]⟩
    ]
  | 1 => [
  ⟨{2, 3, 5, 7, 8}, false, 2, [(0, 2), (9, 2)]⟩,
  ⟨{1, 2, 3, 5, 7, 8}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{2, 3, 4, 5, 7, 8}, false, 2, [(9, 1), (10, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 7, 8}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{3, 5, 6, 7, 8}, false, 3, [(11, 2)]⟩,
  ⟨{1, 3, 5, 6, 7, 8}, false, 1, [(0, 2), (9, 2)]⟩,
  ⟨{1, 2, 3, 5, 6, 7, 8}, false, 1, [(9, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 7, 8}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 5, 9}, false, 1, [(0, 1), (6, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 9}, false, 1, [(0, 1), (6, 1), (10, 2)]⟩,
  ⟨{1, 2, 3, 6, 9}, false, 1, [(5, 2)]⟩,
  ⟨{1, 2, 4, 6, 9}, false, 1, [(3, 1), (10, 2)]⟩,
  ⟨{1, 3, 4, 6, 9}, false, 1, [(0, 2), (5, 1)]⟩,
  ⟨{1, 2, 3, 4, 6, 9}, false, 1, [(0, 2), (5, 1), (10, 2)]⟩,
  ⟨{1, 2, 3, 5, 6, 9}, false, 1, [(0, 1), (10, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 4, 7, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 7, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 5, 7, 9}, false, 1, [(0, 1), (10, 1)]⟩
    ]
  | 2 => [
  ⟨{1, 2, 3, 4, 5, 7, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 6, 7, 9}, false, 1, [(0, 1), (10, 1)]⟩,
  ⟨{1, 2, 4, 6, 7, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 6, 7, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 3, 5, 6, 7, 9}, false, 1, [(0, 1)]⟩,
  ⟨{1, 2, 3, 5, 6, 7, 9}, false, 1, [(0, 1), (10, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 7, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 8, 9}, false, 1, [(0, 1), (6, 1), (10, 2)]⟩,
  ⟨{1, 2, 4, 6, 8, 9}, false, 1, [(0, 1), (3, 2), (5, 2), (10, 2)]⟩,
  ⟨{3, 4, 6, 8, 9}, false, 3, [(2, 2), (7, 2)]⟩,
  ⟨{1, 3, 4, 6, 8, 9}, false, 1, [(0, 2), (5, 1), (10, 1)]⟩,
  ⟨{1, 2, 3, 4, 6, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{3, 5, 6, 8, 9}, false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩,
  ⟨{1, 3, 5, 6, 8, 9}, false, 1, [(0, 1), (10, 2)]⟩,
  ⟨{2, 3, 5, 6, 8, 9}, false, 2, [(0, 1), (10, 2)]⟩,
  ⟨{1, 2, 3, 5, 6, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{2, 3, 4, 5, 6, 8, 9}, false, 6, [(1, 1), (7, 1), (11, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 4, 7, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩
    ]
  | 3 => [
  ⟨{1, 3, 4, 7, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 7, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 5, 7, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 7, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 6, 7, 8, 9}, false, 1, [(3, 2), (5, 1)]⟩,
  ⟨{1, 2, 6, 7, 8, 9}, false, 1, [(0, 2), (3, 1), (5, 2), (10, 1)]⟩,
  ⟨{1, 3, 6, 7, 8, 9}, false, 1, [(0, 1), (10, 2)]⟩,
  ⟨{2, 3, 6, 7, 8, 9}, false, 2, [(0, 1), (10, 2)]⟩,
  ⟨{1, 2, 3, 6, 7, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{2, 4, 6, 7, 8, 9}, false, 2, [(0, 2), (3, 2), (5, 1), (10, 1)]⟩,
  ⟨{1, 2, 4, 6, 7, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{3, 4, 6, 7, 8, 9}, false, 3, [(1, 2), (11, 1)]⟩,
  ⟨{1, 3, 4, 6, 7, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{2, 3, 4, 6, 7, 8, 9}, false, 2, [(0, 2), (5, 2), (12, 2), (15, 1)]⟩,
  ⟨{1, 2, 3, 4, 6, 7, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 3, 5, 6, 7, 8, 9}, false, 1, [(0, 1), (12, 1)]⟩,
  ⟨{1, 2, 3, 5, 6, 7, 8, 9}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{2, 3, 4, 5, 6, 7, 8, 9}, false, 6, [(14, 2)]⟩,
  ⟨{1, 5, 6, 9, 10}, false, 1, [(0, 1)]⟩
    ]
  | 4 => [
  ⟨{1, 2, 5, 6, 9, 10}, false, 1, [(0, 2), (3, 2)]⟩,
  ⟨{3, 5, 6, 9, 10}, false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩,
  ⟨{1, 3, 5, 6, 9, 10}, false, 1, [(0, 1)]⟩,
  ⟨{1, 2, 3, 5, 6, 9, 10}, true, 0, [(1, 1)]⟩,
  ⟨{1, 4, 5, 6, 9, 10}, false, 1, [(3, 1)]⟩,
  ⟨{1, 2, 4, 5, 6, 9, 10}, false, 1, [(0, 2), (3, 2), (12, 1)]⟩,
  ⟨{3, 4, 5, 6, 9, 10}, false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩,
  ⟨{1, 3, 4, 5, 6, 9, 10}, false, 1, [(0, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 9, 10}, false, 4, [(12, 1)]⟩,
  ⟨{1, 4, 7, 9, 10}, false, 1, [(0, 1), (12, 2)]⟩,
  ⟨{1, 2, 4, 7, 9, 10}, false, 1, [(0, 2), (3, 2), (12, 1), (15, 1)]⟩,
  ⟨{1, 3, 4, 7, 9, 10}, false, 1, [(0, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 7, 9, 10}, false, 1, [(5, 2), (12, 1), (15, 1)]⟩,
  ⟨{4, 5, 7, 9, 10}, false, 4, [(0, 1)]⟩,
  ⟨{1, 4, 5, 7, 9, 10}, false, 1, [(0, 1), (12, 2)]⟩,
  ⟨{2, 4, 5, 7, 9, 10}, false, 2, [(0, 2), (12, 1)]⟩,
  ⟨{1, 2, 4, 5, 7, 9, 10}, false, 1, [(0, 2), (3, 2), (12, 1), (15, 1)]⟩,
  ⟨{3, 4, 5, 7, 9, 10}, false, 3, [(1, 2), (2, 2), (8, 2), (13, 1)]⟩,
  ⟨{1, 3, 4, 5, 7, 9, 10}, false, 1, [(0, 1), (12, 2)]⟩
    ]
  | 5 => [
  ⟨{2, 3, 4, 5, 7, 9, 10}, false, 2, [(0, 2), (12, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 7, 9, 10}, false, 1, [(0, 1), (6, 2), (12, 1), (15, 1)]⟩,
  ⟨{1, 3, 5, 6, 7, 9, 10}, false, 1, [(0, 1)]⟩,
  ⟨{1, 2, 3, 5, 6, 7, 9, 10}, false, 7, [(15, 1)]⟩,
  ⟨{4, 5, 6, 7, 9, 10}, false, 4, [(0, 1)]⟩,
  ⟨{1, 4, 5, 6, 7, 9, 10}, false, 1, [(0, 1), (12, 2)]⟩,
  ⟨{1, 2, 4, 5, 6, 7, 9, 10}, false, 1, [(0, 2), (3, 2), (12, 1), (15, 1)]⟩,
  ⟨{3, 4, 5, 6, 7, 9, 10}, false, 3, [(1, 1), (2, 1), (11, 1), (13, 2), (14, 2)]⟩,
  ⟨{1, 2, 4, 5, 6, 8, 9, 10}, true, 0, [(1, 2), (2, 1)]⟩,
  ⟨{3, 4, 5, 6, 8, 9, 10}, false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩,
  ⟨{1, 3, 4, 5, 6, 8, 9, 10}, false, 5, [(2, 2), (7, 2), (11, 1), (13, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 8, 9, 10}, true, 0, [(1, 1)]⟩,
  ⟨{1, 2, 4, 7, 8, 9, 10}, false, 1, [(0, 1), (3, 1), (5, 1), (12, 1), (15, 1)]⟩,
  ⟨{1, 2, 3, 4, 7, 8, 9, 10}, false, 1, [(0, 1), (6, 2), (12, 1), (15, 1)]⟩,
  ⟨{1, 2, 3, 5, 7, 8, 9, 10}, false, 1, [(0, 1), (6, 2), (12, 1), (15, 1)]⟩,
  ⟨{4, 5, 7, 8, 9, 10}, false, 4, [(3, 1), (6, 2)]⟩,
  ⟨{1, 4, 5, 7, 8, 9, 10}, false, 1, [(0, 2), (3, 2), (6, 1), (12, 2)]⟩,
  ⟨{2, 4, 5, 7, 8, 9, 10}, false, 2, [(0, 1), (3, 1), (6, 2), (12, 1)]⟩,
  ⟨{1, 2, 4, 5, 7, 8, 9, 10}, false, 1, [(0, 1), (6, 2), (12, 1), (15, 1)]⟩
    ]
  | 6 => [
  ⟨{1, 3, 4, 5, 7, 8, 9, 10}, false, 1, [(0, 1), (6, 2), (12, 1), (15, 1)]⟩,
  ⟨{2, 3, 4, 5, 7, 8, 9, 10}, false, 7, [(0, 2), (6, 1), (12, 2)]⟩,
  ⟨{5, 6, 7, 8, 9, 10}, false, 5, [(1, 1), (2, 1), (4, 2), (11, 2)]⟩,
  ⟨{1, 5, 6, 7, 8, 9, 10}, false, 1, [(0, 1), (12, 1)]⟩,
  ⟨{1, 2, 5, 6, 7, 8, 9, 10}, false, 1, [(0, 2), (3, 2), (12, 2), (15, 1)]⟩,
  ⟨{3, 5, 6, 7, 8, 9, 10}, false, 3, [(1, 1), (2, 1), (11, 1), (13, 2), (14, 2)]⟩,
  ⟨{1, 3, 5, 6, 7, 8, 9, 10}, false, 1, [(0, 1), (12, 1)]⟩,
  ⟨{4, 5, 6, 7, 8, 9, 10}, false, 4, [(0, 2), (12, 2)]⟩,
  ⟨{1, 4, 5, 6, 7, 8, 9, 10}, false, 1, [(3, 1), (15, 2)]⟩,
  ⟨{3, 4, 5, 6, 7, 8, 9, 10}, false, 3, [(1, 1), (2, 1), (11, 1), (13, 2), (14, 2)]⟩,
  ⟨{1, 2, 3, 4, 7, 11}, false, 4, [(0, 1), (9, 2), (10, 1)]⟩,
  ⟨{1, 2, 3, 5, 7, 11}, false, 5, [(4, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 7, 11}, false, 4, [(0, 1), (9, 2), (10, 1)]⟩,
  ⟨{1, 2, 3, 5, 6, 7, 11}, false, 5, [(13, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 7, 11}, false, 4, [(0, 1), (9, 2), (10, 1)]⟩,
  ⟨{1, 2, 4, 7, 8, 11}, false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 2, 3, 4, 7, 8, 11}, false, 4, [(0, 1), (9, 2), (10, 1)]⟩,
  ⟨{1, 2, 3, 5, 7, 8, 11}, false, 5, [(4, 1)]⟩,
  ⟨{1, 2, 4, 5, 7, 8, 11}, false, 1, [(0, 1), (3, 1), (6, 2), (9, 2), (10, 2), (12, 1)]⟩
    ]
  | 7 => [
  ⟨{1, 2, 3, 4, 5, 7, 8, 11}, false, 4, [(0, 1), (9, 2), (10, 1)]⟩,
  ⟨{1, 2, 4, 5, 6, 7, 8, 11}, false, 1, [(0, 1), (3, 1), (9, 2), (12, 2), (15, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 7, 9, 11}, false, 4, [(12, 1)]⟩,
  ⟨{1, 2, 3, 6, 7, 9, 11}, false, 6, [(4, 2)]⟩,
  ⟨{1, 2, 3, 5, 6, 7, 9, 11}, false, 5, [(8, 2), (13, 2)]⟩,
  ⟨{1, 3, 4, 5, 6, 7, 9, 11}, false, 1, [(0, 1), (12, 2)]⟩,
  ⟨{1, 2, 4, 5, 7, 8, 9, 11}, false, 2, [(0, 2), (3, 1), (6, 2), (10, 1)]⟩,
  ⟨{1, 2, 4, 6, 7, 8, 9, 11}, false, 1, [(0, 1), (3, 1), (5, 1), (12, 1), (15, 1)]⟩,
  ⟨{1, 4, 5, 6, 7, 8, 9, 11}, false, 6, [(2, 2)]⟩,
  ⟨{4, 5, 6, 7, 8, 9, 10, 11}, false, 4, [(0, 2), (12, 2)]⟩,
  ⟨{3, 5, 6, 9, 10, 12}, false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩,
  ⟨{1, 3, 5, 6, 9, 10, 12}, false, 1, [(0, 1)]⟩,
  ⟨{1, 2, 3, 5, 6, 9, 10, 12}, false, 12, [(4, 1), (7, 1), (8, 1), (11, 1), (13, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 9, 10, 12}, true, 0, [(1, 1)]⟩,
  ⟨{1, 2, 7, 9, 10, 12}, false, 1, [(0, 2), (3, 2), (15, 1)]⟩,
  ⟨{1, 2, 3, 7, 9, 10, 12}, false, 1, [(5, 2), (15, 1)]⟩,
  ⟨{1, 2, 4, 7, 9, 10, 12}, false, 7, [(15, 1)]⟩,
  ⟨{3, 4, 7, 9, 10, 12}, false, 3, [(1, 2), (2, 2), (8, 2), (13, 1)]⟩,
  ⟨{1, 3, 4, 7, 9, 10, 12}, false, 1, [(0, 2), (5, 1), (15, 2)]⟩
    ]
  | 8 => [
  ⟨{1, 2, 3, 4, 7, 9, 10, 12}, false, 3, [(11, 2), (13, 2), (14, 2)]⟩,
  ⟨{2, 3, 5, 7, 9, 10, 12}, false, 2, [(0, 2)]⟩,
  ⟨{2, 3, 4, 5, 7, 9, 10, 12}, false, 2, [(0, 1), (6, 1), (15, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 8, 9, 10, 12}, true, 0, [(1, 1)]⟩,
  ⟨{1, 2, 3, 7, 8, 9, 10, 12}, false, 1, [(5, 2), (15, 1)]⟩,
  ⟨{1, 2, 4, 7, 8, 9, 10, 12}, false, 7, [(15, 1)]⟩,
  ⟨{3, 4, 7, 8, 9, 10, 12}, false, 3, [(1, 2), (2, 2), (13, 2), (14, 2)]⟩,
  ⟨{1, 3, 4, 7, 8, 9, 10, 12}, false, 1, [(5, 2), (6, 2), (15, 2)]⟩,
  ⟨{2, 3, 5, 7, 8, 9, 10, 12}, false, 2, [(6, 2), (15, 1)]⟩,
  ⟨{3, 5, 6, 7, 8, 9, 10, 12}, false, 3, [(1, 1), (2, 1), (11, 1), (13, 2), (14, 2)]⟩,
  ⟨{1, 2, 7, 11, 12}, false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 2, 4, 7, 11, 12}, false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 2, 5, 7, 11, 12}, false, 1, [(0, 2), (3, 1), (6, 2), (9, 1)]⟩,
  ⟨{1, 2, 4, 5, 7, 11, 12}, false, 1, [(0, 2), (3, 1), (6, 2), (9, 1)]⟩,
  ⟨{1, 2, 5, 6, 7, 11, 12}, false, 1, [(0, 1), (3, 1), (9, 2), (15, 2)]⟩,
  ⟨{1, 2, 4, 7, 8, 11, 12}, false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 2, 5, 7, 8, 11, 12}, false, 1, [(3, 1), (6, 1), (15, 1)]⟩,
  ⟨{1, 2, 4, 5, 7, 8, 11, 12}, false, 1, [(0, 1), (3, 1), (6, 1), (9, 2), (10, 1), (15, 1)]⟩,
  ⟨{1, 2, 5, 6, 7, 8, 11, 12}, false, 7, [(0, 2), (3, 1), (10, 1)]⟩
    ]
  | 9 => [
  ⟨{1, 2, 4, 5, 7, 9, 11, 12}, false, 1, [(3, 1), (10, 2), (15, 2)]⟩,
  ⟨{1, 2, 6, 7, 9, 11, 12}, false, 1, [(0, 2), (3, 1), (5, 2), (10, 1)]⟩,
  ⟨{1, 2, 5, 6, 7, 9, 11, 12}, false, 1, [(3, 1), (10, 2), (15, 2)]⟩,
  ⟨{2, 5, 6, 7, 8, 9, 11, 12}, false, 2, [(0, 2), (3, 2), (10, 1), (15, 1)]⟩,
  ⟨{1, 2, 4, 7, 8, 11, 13}, false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 2, 3, 4, 7, 8, 11, 13}, false, 4, [(0, 1), (5, 1), (6, 2), (12, 1)]⟩,
  ⟨{1, 2, 4, 6, 7, 8, 11, 13}, false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 4, 6, 7, 8, 10, 11, 13}, false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 2, 4, 7, 8, 11, 13, 14}, false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 7, 15}, false, 1, [(9, 1)]⟩,
  ⟨{1, 2, 3, 4, 5, 6, 8, 15}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 7, 9, 15}, false, 1, [(0, 1), (10, 1), (12, 2)]⟩,
  ⟨{1, 2, 3, 4, 5, 8, 9, 15}, false, 1, [(0, 1), (6, 1), (10, 2)]⟩,
  ⟨{1, 3, 5, 7, 9, 11, 13, 15}, false, 1, [(0, 1)]⟩
    ]
  | _ => []

set_option maxHeartbeats 5000000 in
private theorem block_valid (i : Fin 10) :
    ∀ c ∈ obstructionBlock i, c.Valid := by
  fin_cases i <;> decide

private def obstructions : List Obstruction :=
  (List.finRange 10).flatMap obstructionBlock

/-- Representatives with a possible modular label for both colours. -/
def remaining : Finset (Finset Mask) := {
  {2, 3, 4, 5, 8, 9},
  {1, 2, 3, 7, 11},
  {3, 4, 6, 7, 8, 9, 11, 12},
  {1, 2, 3, 4, 5, 7, 11, 13},
  {1, 2, 3, 5, 6, 7, 11, 15},
  {1, 2, 4, 7, 9, 10, 12, 15}
}

/-- The checked representative set for the fully pure colourings. -/
def representatives : Finset (Finset Mask) :=
  remaining ∪ (obstructions.map Obstruction.red).toFinset

private theorem obstruction_excludes (c : Obstruction) (hv : c.Valid) :
    ¬ RowSupported (c.support.map cubeMask.toEmbedding) := by
  classical
  refine not_rowSupported_of_row_certificate
    (S := c.support.map cubeMask.toEmbedding) (T := c.rowSet.map cubeMask.toEmbedding)
    (q := cubeMask c.vanished) (mem_map.mpr ⟨_, hv.1, rfl⟩) ?_
    (fun p => c.weight (cubeMask.symm p)) ?_
  · rw [disjoint_left]
    intro r ht hs
    exact disjoint_left.mp hv.2.1 (mem_map_equiv.mp ht) (mem_map_equiv.mp hs)
  · intro r hmem
    obtain ⟨q, hq, hqr⟩ := Finset.mem_map.mp hmem
    subst r
    simpa [sum_map, ← decode_flip, Equiv.apply_eq_iff_eq] using hv.2.2 q hq

/-- On the orbit representatives, exterior row elimination leaves just six layouts. -/
theorem mem_remaining {S : Finset Mask} (h : S ∈ representatives)
    (hR : RowSupported (S.map cubeMask.toEmbedding))
    (hB : RowSupported ((univ \ S).map cubeMask.toEmbedding)) : S ∈ remaining := by
  rcases mem_union.mp h with h | h
  · exact h
  · obtain ⟨c, hc, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
    have he := obstruction_excludes c (block_valid i c hi)
    subst S
    by_cases hb : c.blueSide
    · exact (he (by simpa [Obstruction.support, hb] using hB)).elim
    · exact (he (by simpa [Obstruction.support, hb] using hR)).elim

#print axioms mem_remaining

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SixteenPureModularRepresentatives
