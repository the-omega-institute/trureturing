/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FiveChosenSupportShape
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exterior signed rows force a five-bank chosen support to be a closed transverse star. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-! The only five-point support of the signed exterior rows in the transverse
four-cube is a closed star. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveChosenSupportShape

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (flipSign)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ChosenBankTransport (chosenSupport incoming no_mod_three_row_certificate)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

def closedStar (p : Mask) : Finset Mask :=
  insert p (univ.image (maskFlip p))

def outsideDegree (S : Finset Mask) (p : Mask) : ℕ :=
  ((univ : Finset (Fin 4)).filter fun i => maskFlip p i ∈ S).card

private structure Obstruction where
  support : Finset Mask
  vanished : Mask
  rows : List (Mask × ZMod 3)
deriving DecidableEq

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

private def obstructions : List Obstruction := [
  ⟨{0, 3, 5, 10, 12}, 10, [(1, 1), (2, 1), (7, 1)]⟩,
  ⟨{0, 3, 5, 10, 15}, 5, [(1, 2), (2, 1), (8, 1)]⟩,
  ⟨{0, 3, 5, 12, 15}, 3, [(1, 1), (4, 1), (8, 2)]⟩,
  ⟨{0, 3, 6, 9, 12}, 9, [(1, 1), (2, 1), (7, 1)]⟩,
  ⟨{0, 3, 6, 9, 15}, 6, [(1, 1), (2, 2), (8, 2)]⟩,
  ⟨{0, 3, 6, 12, 15}, 3, [(2, 1), (4, 2), (8, 1)]⟩,
  ⟨{0, 3, 9, 12, 15}, 3, [(1, 1), (4, 1), (8, 2)]⟩,
  ⟨{0, 3, 10, 12, 15}, 3, [(2, 1), (4, 2), (8, 1)]⟩,
  ⟨{0, 5, 6, 9, 10}, 9, [(1, 1), (4, 2), (7, 2)]⟩,
  ⟨{0, 5, 6, 9, 15}, 6, [(1, 2), (4, 2), (8, 1)]⟩,
  ⟨{0, 5, 6, 10, 15}, 5, [(2, 2), (4, 1), (8, 2)]⟩,
  ⟨{0, 5, 9, 10, 15}, 5, [(1, 2), (2, 1), (8, 1)]⟩,
  ⟨{0, 5, 10, 12, 15}, 5, [(2, 2), (4, 1), (8, 2)]⟩,
  ⟨{0, 6, 9, 10, 15}, 6, [(1, 1), (2, 2), (8, 2)]⟩,
  ⟨{0, 6, 9, 12, 15}, 6, [(1, 2), (4, 2), (8, 1)]⟩,
  ⟨{1, 2, 4, 11, 13}, 11, [(0, 1), (3, 2), (6, 1)]⟩,
  ⟨{1, 2, 4, 11, 14}, 4, [(0, 1), (3, 1), (9, 1)]⟩,
  ⟨{1, 2, 4, 13, 14}, 2, [(0, 2), (5, 1), (9, 2)]⟩,
  ⟨{1, 2, 7, 8, 13}, 8, [(0, 2), (3, 1), (6, 2)]⟩,
  ⟨{1, 2, 7, 8, 14}, 7, [(0, 1), (3, 1), (9, 1)]⟩,
  ⟨{1, 2, 7, 13, 14}, 2, [(3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 2, 8, 13, 14}, 2, [(0, 2), (5, 1), (9, 2)]⟩,
  ⟨{1, 2, 11, 13, 14}, 2, [(3, 1), (5, 2), (9, 1)]⟩,
  ⟨{1, 4, 7, 8, 11}, 8, [(0, 2), (5, 2), (6, 1)]⟩,
  ⟨{1, 4, 7, 8, 14}, 7, [(0, 2), (5, 1), (9, 2)]⟩,
  ⟨{1, 4, 7, 11, 14}, 4, [(3, 2), (5, 1), (9, 2)]⟩,
  ⟨{1, 4, 8, 11, 14}, 4, [(0, 1), (3, 1), (9, 1)]⟩,
  ⟨{1, 4, 11, 13, 14}, 4, [(3, 2), (5, 1), (9, 2)]⟩,
  ⟨{1, 7, 8, 11, 14}, 7, [(0, 1), (3, 1), (9, 1)]⟩,
  ⟨{1, 7, 8, 13, 14}, 7, [(0, 2), (5, 1), (9, 2)]⟩,
  ⟨{2, 4, 7, 8, 11}, 8, [(0, 2), (5, 2), (6, 1)]⟩,
  ⟨{2, 4, 7, 8, 13}, 7, [(0, 1), (6, 1), (10, 2)]⟩,
  ⟨{2, 4, 7, 11, 13}, 4, [(3, 1), (6, 2), (10, 1)]⟩,
  ⟨{2, 4, 8, 11, 13}, 4, [(0, 1), (3, 2), (10, 2)]⟩,
  ⟨{2, 4, 11, 13, 14}, 4, [(3, 1), (6, 2), (10, 1)]⟩,
  ⟨{2, 7, 8, 11, 13}, 7, [(0, 2), (3, 1), (10, 1)]⟩,
  ⟨{2, 7, 8, 13, 14}, 7, [(0, 1), (6, 1), (10, 2)]⟩,
  ⟨{3, 5, 6, 9, 10}, 9, [(1, 1), (4, 2), (7, 2)]⟩,
  ⟨{3, 5, 6, 9, 12}, 6, [(1, 1), (7, 1), (11, 2)]⟩,
  ⟨{3, 5, 6, 10, 12}, 5, [(2, 1), (7, 1), (11, 2)]⟩,
  ⟨{3, 5, 9, 10, 12}, 5, [(1, 2), (2, 2), (11, 1)]⟩,
  ⟨{3, 5, 10, 12, 15}, 5, [(2, 1), (7, 1), (11, 2)]⟩,
  ⟨{3, 6, 9, 10, 12}, 6, [(1, 2), (2, 2), (11, 1)]⟩,
  ⟨{3, 6, 9, 12, 15}, 6, [(1, 1), (7, 1), (11, 2)]⟩,
  ⟨{4, 7, 8, 11, 13}, 7, [(0, 1), (5, 1), (12, 1)]⟩,
  ⟨{4, 7, 8, 11, 14}, 7, [(0, 2), (6, 1), (12, 2)]⟩,
  ⟨{5, 6, 9, 10, 12}, 6, [(1, 1), (4, 2), (13, 1)]⟩,
  ⟨{5, 6, 9, 10, 15}, 6, [(1, 2), (7, 1), (13, 2)]⟩
]

set_option maxHeartbeats 4000000 in
private theorem obstructions_valid : ∀ c ∈ obstructions, Obstruction.Valid c := by decide

private def outsideSingletonFree (S : Finset Mask) : Prop :=
  ∀ p ∈ (univ : Finset Mask), p ∉ S → outsideDegree S p ≠ 1

private instance : DecidablePred outsideSingletonFree := fun S => by
  unfold outsideSingletonFree
  infer_instance

private def starSupports : Finset (Finset Mask) := univ.image closedStar

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
private theorem covered :
    ((univ : Finset Mask).powersetCard 5).filter outsideSingletonFree ⊆
      starSupports ∪ (obstructions.map Obstruction.support).toFinset := by decide

open Classical in
private theorem outsideSingletonFree_of_geometry {C : Finset (Q 9)} (b : Bool)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (S : Finset Mask) (hS : S.map cubeMask.toEmbedding = chosenSupport C b) :
    outsideSingletonFree S := by
  intro p _ hp
  have hpm : cubeMask p ∉ chosenSupport C b := by
    simpa [← hS] using hp
  have heq : ((univ : Finset (Fin 4)).filter fun i => maskFlip p i ∈ S) =
      incoming (chosenSupport C b) (cubeMask p) := by
    ext i
    simp [incoming, ← hS, ← decode_flip]
  rw [outsideDegree, heq]
  exact Q9ChosenBankTransport.incoming_card_ne_one hr hb hpm

open Classical in
private theorem no_obstruction {C : Finset (Q 9)} (b : Bool)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced C)
    (c : Obstruction) (hv : c.Valid) (hC : c.support.map cubeMask.toEmbedding = chosenSupport C b) :
    False := by
  refine no_mod_three_row_certificate hr hb (c.support.map cubeMask.toEmbedding)
    (c.rowSet.map cubeMask.toEmbedding) hC.symm (cubeMask c.vanished)
    (mem_map.mpr ⟨_, hv.1, rfl⟩) ?_
    (fun p => c.weight (cubeMask.symm p)) ?_
  · rw [disjoint_left]
    intro r ht hs
    exact disjoint_left.mp hv.2.1 (mem_map_equiv.mp ht) (mem_map_equiv.mp hs)
  · intro r hmem
    obtain ⟨q, hq, hqr⟩ := Finset.mem_map.mp hmem
    subst r
    simpa [sum_map, ← decode_flip, Equiv.apply_eq_iff_eq] using hv.2.2 q hq

open Classical in
/-- The sign constraints force every five-bank chosen support to be a transverse closed star. -/
theorem exists_closedStar {C : Finset (Q 9)} (b : Bool)
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced C)
    (hcard : (chosenSupport C b).card = 5) :
    ∃ p : Mask, chosenSupport C b = (closedStar p).map cubeMask.toEmbedding := by
  let S := (chosenSupport C b).map cubeMask.symm.toEmbedding
  have hS : S.map cubeMask.toEmbedding = chosenSupport C b := by
    ext p
    simp [S]
  have hmem : S ∈ ((univ : Finset Mask).powersetCard 5).filter outsideSingletonFree :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simpa [S] using hcard⟩,
      outsideSingletonFree_of_geometry b hr hb S hS⟩
  rcases mem_union.mp (covered hmem) with hstar | hcert
  · obtain ⟨p, _, hp⟩ := mem_image.mp hstar
    exact ⟨p, hS.symm.trans (congrArg _ hp.symm)⟩
  · obtain ⟨c, hc, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hcert)
    exact (no_obstruction b hr hb c (obstructions_valid c hc) (by simpa [heq] using hS)).elim

#print axioms exists_closedStar

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FiveChosenSupportShape
