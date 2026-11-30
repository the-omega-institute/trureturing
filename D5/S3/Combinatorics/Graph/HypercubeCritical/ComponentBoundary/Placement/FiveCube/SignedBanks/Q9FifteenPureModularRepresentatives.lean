/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FifteenPureModularRepresentatives
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact modular row combinations obstruct the exceptional-bank colour representatives. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeRowCovariance
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-! Kernel checks of the modular obstructions for the fifteen pure colour representatives. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FifteenPureModularRepresentatives

open Finset
open scoped BigOperators
open Q9IsotropicHuang (flipSign)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ModThreeRowCovariance (RowSupported not_rowSupported_of_row_certificate)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

private structure Obstruction where
  red : Finset Mask
  blue : Finset Mask
  blueSide : Bool
  vanished : Mask
  rows : List (Mask × ZMod 3)
deriving DecidableEq

private def Obstruction.support (c : Obstruction) : Finset Mask :=
  if c.blueSide then c.blue else c.red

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


private def obstructionBlock (i : Fin 6) : List Obstruction :=
  match i.val with
  | 0 => [
    ⟨{1, 2, 3, 13, 14, 15}, {4, 5, 6, 7, 8, 9, 10, 11, 12}, false, 1, [(5, 1), (9, 2)]⟩,
    ⟨{1, 2, 4, 7, 8, 11}, {3, 5, 6, 9, 10, 12, 13, 14, 15}, false, 4, [(0, 1), (9, 2), (10, 1)]⟩,
    ⟨{1, 2, 5, 6, 13, 14}, {3, 4, 7, 8, 9, 10, 11, 12, 15}, false, 1, [(0, 2), (3, 2)]⟩,
    ⟨{1, 2, 7, 11, 13, 14}, {3, 4, 5, 6, 8, 9, 10, 12, 15}, false, 2, [(3, 1), (5, 2), (9, 1)]⟩,
    ⟨{3, 5, 6, 9, 10, 12}, {1, 2, 4, 7, 8, 11, 13, 14, 15}, false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩,
    ⟨{3, 5, 6, 9, 10, 15}, {1, 2, 4, 7, 8, 11, 12, 13, 14}, false, 6, [(1, 2), (7, 1), (13, 2)]⟩,
    ⟨{3, 5, 6, 11, 13, 14}, {1, 2, 4, 7, 8, 9, 10, 12, 15}, true, 8, [(0, 2), (3, 2), (5, 1)]⟩,
    ⟨{3, 5, 7, 10, 12, 14}, {1, 2, 4, 6, 8, 9, 11, 13, 15}, false, 3, [(2, 2), (11, 1)]⟩,
    ⟨{1, 2, 3, 4, 5, 8, 9}, {6, 7, 10, 11, 12, 13, 14, 15}, false, 1, [(0, 1), (6, 1), (10, 2)]⟩,
    ⟨{1, 2, 3, 4, 7, 8, 11}, {5, 6, 9, 10, 12, 13, 14, 15}, false, 4, [(0, 1), (9, 2), (10, 1)]⟩,
    ⟨{1, 2, 3, 4, 8, 12, 15}, {5, 6, 7, 9, 10, 11, 13, 14}, false, 3, [(7, 2), (11, 1)]⟩,
    ⟨{1, 2, 3, 7, 11, 13, 14}, {4, 5, 6, 8, 9, 10, 12, 15}, false, 14, [(5, 2), (9, 2), (15, 1)]⟩,
    ⟨{1, 2, 4, 7, 8, 11, 13}, {3, 5, 6, 9, 10, 12, 14, 15}, false, 1, [(0, 1), (3, 1), (5, 2), (9, 1)]⟩
    ]
  | 1 => [
    ⟨{1, 2, 5, 6, 11, 13, 14}, {3, 4, 7, 8, 9, 10, 12, 15}, false, 5, [(4, 2), (7, 2)]⟩,
    ⟨{1, 2, 5, 7, 10, 11, 12}, {3, 4, 6, 8, 9, 13, 14, 15}, false, 5, [(4, 2), (13, 1)]⟩,
    ⟨{1, 2, 7, 11, 13, 14, 15}, {3, 4, 5, 6, 8, 9, 10, 12}, false, 2, [(3, 1), (5, 2), (9, 1)]⟩,
    ⟨{3, 5, 6, 7, 9, 10, 15}, {1, 2, 4, 8, 11, 12, 13, 14}, false, 10, [(1, 1), (11, 1), (13, 2)]⟩,
    ⟨{3, 5, 6, 9, 10, 12, 15}, {1, 2, 4, 7, 8, 11, 13, 14}, false, 3, [(1, 1), (2, 1), (7, 1), (11, 2)]⟩,
    ⟨{3, 5, 6, 9, 10, 13, 14}, {1, 2, 4, 7, 8, 11, 12, 15}, false, 13, [(12, 2), (15, 2)]⟩,
    ⟨{0, 1, 2, 12, 13, 14}, {0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15}, false, 0, [(4, 2), (8, 1)]⟩,
    ⟨{0, 1, 3, 12, 13, 15}, {0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14}, false, 0, [(4, 2), (8, 1)]⟩,
    ⟨{0, 1, 6, 7, 10, 11}, {0, 2, 3, 4, 5, 8, 9, 12, 13, 14, 15}, true, 0, [(1, 1), (7, 1), (11, 2)]⟩,
    ⟨{0, 3, 5, 6, 9, 10}, {0, 1, 2, 4, 7, 8, 11, 12, 13, 14, 15}, false, 5, [(1, 2), (8, 2), (11, 2)]⟩,
    ⟨{0, 3, 5, 6, 9, 15}, {0, 1, 2, 4, 7, 8, 10, 11, 12, 13, 14}, false, 9, [(1, 1), (2, 2), (4, 1)]⟩,
    ⟨{0, 3, 5, 10, 12, 15}, {0, 1, 2, 4, 6, 7, 8, 9, 11, 13, 14}, false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩,
    ⟨{0, 1, 2, 4, 7, 8, 11}, {0, 3, 5, 6, 9, 10, 12, 13, 14, 15}, false, 7, [(3, 1), (9, 2), (10, 2)]⟩
    ]
  | 2 => [
    ⟨{0, 1, 2, 4, 9, 10, 12}, {0, 3, 5, 6, 7, 8, 11, 13, 14, 15}, false, 0, [(8, 2), (11, 2), (13, 1)]⟩,
    ⟨{0, 1, 2, 5, 6, 9, 10}, {0, 3, 4, 7, 8, 11, 12, 13, 14, 15}, true, 0, [(1, 2), (2, 1)]⟩,
    ⟨{0, 1, 2, 5, 7, 9, 11}, {0, 3, 4, 6, 8, 10, 12, 13, 14, 15}, false, 1, [(3, 1), (6, 2), (10, 1)]⟩,
    ⟨{0, 1, 2, 7, 11, 12, 15}, {0, 3, 4, 5, 6, 8, 9, 10, 13, 14}, false, 0, [(4, 2), (8, 1)]⟩,
    ⟨{0, 1, 2, 7, 12, 13, 14}, {0, 3, 4, 5, 6, 8, 9, 10, 11, 15}, false, 0, [(4, 2), (8, 1)]⟩,
    ⟨{0, 1, 3, 6, 10, 13, 14}, {0, 2, 4, 5, 7, 8, 9, 11, 12, 15}, false, 1, [(5, 1), (9, 2)]⟩,
    ⟨{0, 1, 3, 6, 12, 13, 15}, {0, 2, 4, 5, 7, 8, 9, 10, 11, 14}, false, 1, [(5, 1), (9, 2)]⟩,
    ⟨{0, 3, 5, 6, 7, 9, 15}, {0, 1, 2, 4, 8, 10, 11, 12, 13, 14}, false, 9, [(1, 1), (2, 2), (4, 1)]⟩,
    ⟨{0, 3, 5, 6, 9, 10, 12}, {0, 1, 2, 4, 7, 8, 11, 13, 14, 15}, false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩,
    ⟨{0, 3, 5, 6, 9, 10, 15}, {0, 1, 2, 4, 7, 8, 11, 12, 13, 14}, false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩,
    ⟨{0, 3, 5, 7, 10, 12, 14}, {0, 1, 2, 4, 6, 8, 9, 11, 13, 15}, false, 7, [(6, 2), (15, 2)]⟩,
    ⟨{0, 3, 7, 11, 12, 13, 14}, {0, 1, 2, 4, 5, 6, 8, 9, 10, 15}, false, 0, [(1, 2), (2, 1)]⟩,
    ⟨{0, 1, 2, 3, 4, 7, 8, 11}, {0, 5, 6, 9, 10, 12, 13, 14, 15}, true, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩
    ]
  | 3 => [
    ⟨{0, 1, 2, 3, 4, 8, 12, 15}, {0, 5, 6, 7, 9, 10, 11, 13, 14}, false, 3, [(7, 2), (11, 1)]⟩,
    ⟨{0, 1, 2, 3, 4, 9, 14, 15}, {0, 5, 6, 7, 8, 10, 11, 12, 13}, true, 5, [(2, 1), (4, 1), (14, 1)]⟩,
    ⟨{0, 1, 2, 3, 5, 10, 13, 14}, {0, 4, 6, 7, 8, 9, 11, 12, 15}, false, 13, [(12, 2), (15, 2)]⟩,
    ⟨{0, 1, 2, 3, 7, 11, 12, 15}, {0, 4, 5, 6, 8, 9, 10, 13, 14}, false, 0, [(4, 2), (8, 1)]⟩,
    ⟨{0, 1, 2, 3, 12, 13, 14, 15}, {0, 4, 5, 6, 7, 8, 9, 10, 11}, false, 0, [(4, 2), (8, 1)]⟩,
    ⟨{0, 1, 2, 4, 7, 8, 11, 13}, {0, 3, 5, 6, 9, 10, 12, 14, 15}, false, 7, [(3, 1), (5, 1), (6, 2), (10, 1), (12, 1)]⟩,
    ⟨{0, 1, 2, 4, 7, 9, 14, 15}, {0, 3, 5, 6, 8, 10, 11, 12, 13}, false, 9, [(11, 2), (13, 1)]⟩,
    ⟨{0, 1, 2, 4, 9, 10, 13, 14}, {0, 3, 5, 6, 7, 8, 11, 12, 15}, false, 1, [(3, 2), (5, 1), (6, 2), (12, 1)]⟩,
    ⟨{0, 1, 2, 5, 6, 7, 11, 12}, {0, 3, 4, 8, 9, 10, 13, 14, 15}, false, 0, [(4, 1), (13, 1), (14, 2)]⟩,
    ⟨{0, 1, 2, 5, 6, 9, 10, 12}, {0, 3, 4, 7, 8, 11, 13, 14, 15}, false, 12, [(4, 1), (7, 1), (8, 1), (11, 1), (13, 2)]⟩,
    ⟨{0, 1, 2, 5, 6, 9, 10, 15}, {0, 3, 4, 7, 8, 11, 12, 13, 14}, false, 15, [(4, 1), (7, 1), (8, 1), (11, 1), (13, 2)]⟩,
    ⟨{0, 1, 2, 5, 6, 9, 11, 15}, {0, 3, 4, 7, 8, 10, 12, 13, 14}, false, 0, [(4, 2), (7, 2), (8, 1), (13, 1)]⟩,
    ⟨{0, 1, 2, 5, 6, 11, 12, 13}, {0, 3, 4, 7, 8, 9, 10, 14, 15}, false, 0, [(4, 1), (7, 2), (14, 1)]⟩
    ]
  | 4 => [
    ⟨{0, 1, 2, 5, 6, 11, 12, 15}, {0, 3, 4, 7, 8, 9, 10, 13, 14}, false, 0, [(4, 1), (7, 1), (13, 2)]⟩,
    ⟨{0, 1, 2, 5, 6, 12, 13, 14}, {0, 3, 4, 7, 8, 9, 10, 11, 15}, true, 4, [(5, 2), (6, 1)]⟩,
    ⟨{0, 1, 2, 5, 7, 10, 11, 12}, {0, 3, 4, 6, 8, 9, 13, 14, 15}, false, 1, [(3, 1), (6, 1), (15, 1)]⟩,
    ⟨{0, 1, 2, 5, 7, 10, 11, 15}, {0, 3, 4, 6, 8, 9, 12, 13, 14}, true, 6, [(1, 2), (2, 2), (11, 1)]⟩,
    ⟨{0, 1, 2, 5, 7, 11, 12, 14}, {0, 3, 4, 6, 8, 9, 10, 13, 15}, false, 1, [(3, 1), (6, 2), (10, 1)]⟩,
    ⟨{0, 1, 2, 5, 7, 11, 12, 15}, {0, 3, 4, 6, 8, 9, 10, 13, 14}, false, 0, [(4, 1), (13, 1), (14, 2)]⟩,
    ⟨{0, 1, 2, 5, 9, 12, 14, 15}, {0, 3, 4, 6, 7, 8, 10, 11, 13}, false, 2, [(6, 1), (10, 2)]⟩,
    ⟨{0, 1, 2, 5, 10, 13, 14, 15}, {0, 3, 4, 6, 7, 8, 9, 11, 12}, true, 0, [(1, 2), (2, 1), (13, 2), (14, 2)]⟩,
    ⟨{0, 1, 2, 5, 11, 12, 14, 15}, {0, 3, 4, 6, 7, 8, 9, 10, 13}, false, 0, [(4, 1), (7, 1), (13, 2)]⟩,
    ⟨{0, 1, 2, 7, 11, 12, 13, 14}, {0, 3, 4, 5, 6, 8, 9, 10, 15}, false, 0, [(4, 2), (8, 1)]⟩,
    ⟨{0, 1, 3, 5, 6, 10, 13, 14}, {0, 2, 4, 7, 8, 9, 11, 12, 15}, false, 13, [(12, 2), (15, 2)]⟩,
    ⟨{0, 1, 3, 5, 10, 11, 12, 13}, {0, 2, 4, 6, 7, 8, 9, 14, 15}, false, 3, [(2, 2), (4, 1), (7, 2), (8, 2)]⟩,
    ⟨{0, 1, 3, 6, 7, 10, 12, 13}, {0, 2, 4, 5, 8, 9, 11, 14, 15}, false, 3, [(2, 1), (4, 2), (8, 1)]⟩
    ]
  | 5 => [
    ⟨{0, 1, 3, 6, 7, 10, 13, 14}, {0, 2, 4, 5, 8, 9, 11, 12, 15}, false, 1, [(5, 2), (12, 1), (15, 1)]⟩,
    ⟨{0, 1, 3, 6, 10, 12, 13, 15}, {0, 2, 4, 5, 7, 8, 9, 11, 14}, false, 1, [(5, 1), (9, 2)]⟩,
    ⟨{0, 1, 3, 6, 11, 12, 13, 14}, {0, 2, 4, 5, 7, 8, 9, 10, 15}, false, 1, [(9, 1), (10, 1), (15, 1)]⟩,
    ⟨{0, 1, 6, 7, 10, 11, 12, 13}, {0, 2, 3, 4, 5, 8, 9, 14, 15}, true, 0, [(1, 1), (7, 1), (11, 2)]⟩,
    ⟨{0, 1, 6, 7, 10, 11, 12, 15}, {0, 2, 3, 4, 5, 8, 9, 13, 14}, false, 15, [(2, 1), (4, 1), (14, 1)]⟩,
    ⟨{0, 1, 6, 7, 10, 11, 13, 14}, {0, 2, 3, 4, 5, 8, 9, 12, 15}, false, 14, [(3, 1), (5, 1), (15, 1)]⟩,
    ⟨{0, 3, 5, 6, 7, 9, 10, 15}, {0, 1, 2, 4, 8, 11, 12, 13, 14}, false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩,
    ⟨{0, 3, 5, 6, 9, 10, 12, 15}, {0, 1, 2, 4, 7, 8, 11, 13, 14}, false, 0, [(1, 1), (2, 2), (4, 1), (8, 2)]⟩,
    ⟨{0, 3, 5, 6, 9, 10, 13, 14}, {0, 1, 2, 4, 7, 8, 11, 12, 15}, false, 13, [(12, 2), (15, 2)]⟩,
    ⟨{0, 3, 5, 6, 9, 11, 13, 14}, {0, 1, 2, 4, 7, 8, 10, 12, 15}, false, 9, [(1, 1), (2, 1), (7, 1)]⟩,
    ⟨{0, 3, 5, 7, 9, 11, 13, 14}, {0, 1, 2, 4, 6, 8, 10, 12, 15}, false, 3, [(1, 1), (4, 1), (8, 2)]⟩,
    ⟨{0, 3, 5, 7, 10, 11, 13, 14}, {0, 1, 2, 4, 6, 8, 9, 12, 15}, false, 5, [(1, 2), (2, 1), (8, 1)]⟩,
    ⟨{0, 3, 7, 11, 12, 13, 14, 15}, {0, 1, 2, 4, 5, 6, 8, 9, 10}, false, 0, [(1, 2), (2, 1)]⟩
    ]
  | _ => []

set_option maxHeartbeats 5000000 in
private theorem block_valid (i : Fin 6) :
    ∀ c ∈ obstructionBlock i, c.Valid := by
  fin_cases i <;> decide

private def obstructions : List Obstruction :=
  (List.finRange 6).flatMap obstructionBlock

/-- The two one-empty representatives left by the signed exterior rows. -/
def remaining : Finset (Finset Mask × Finset Mask) := {
  ({1, 2, 5, 6, 11, 15}, {3, 4, 7, 8, 9, 10, 12, 13, 14}),
  ({1, 2, 3, 5, 6, 9, 10}, {4, 7, 8, 11, 12, 13, 14, 15})
}

/-- The profiles satisfying the exterior single-neighbour test, up to the
stabilizer of the exceptional transverse bank and colour exchange. -/
def representatives : Finset (Finset Mask × Finset Mask) :=
  remaining ∪ (obstructions.map (fun c => (c.red, c.blue))).toFinset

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

/-- The exact row certificates reduce the 80 representatives to the two one-empty layouts. -/
theorem mem_remaining {R B : Finset Mask} (h : (R, B) ∈ representatives)
    (hR : RowSupported (R.map cubeMask.toEmbedding))
    (hB : RowSupported (B.map cubeMask.toEmbedding)) : (R, B) ∈ remaining := by
  rcases mem_union.mp h with h | h
  · exact h
  · obtain ⟨c, hc, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
    have he := obstruction_excludes c (block_valid i c hi)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    by_cases hb : c.blueSide
    · exact (he (by simpa [Obstruction.support, hb] using hB)).elim
    · exact (he (by simpa [Obstruction.support, hb] using hR)).elim

#print axioms mem_remaining

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FifteenPureModularRepresentatives
