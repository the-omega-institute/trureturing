/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedEightPureOrbits
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The disconnected bichromatic eight-pure layouts reduce to 66 transverse cube orbits. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Occupied.SupportBlocksLow
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Occupied.SupportBlocksHigh
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Occupied.ColourWitnesses
import Mathlib.Data.List.Chain

/-! Two-stage orbit cover of the bichromatic eight-pure layouts with no opposite edge.
The representative order agrees with the exact integer certificates. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DisconnectedEightPureOrbits

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open private relabel relabel_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private supportBlockLow from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Occupied.SupportBlocksLow
open private supportBlockHigh from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Occupied.SupportBlocksHigh
open private ColourWitness ColourWitness.left ColourWitness.target ColourWitness.action
  ColourWitness.swap colourWitnesses from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Occupied.ColourWitnesses

/-- No edge of the transverse cube joins opposite pure colours. -/
def noOppositeEdge (L R : Finset Mask) : Prop :=
  ∀ p ∈ L, ∀ i : Fin 4, maskFlip p i ∉ R

instance (L R : Finset Mask) : Decidable (noOppositeEdge L R) := by
  unfold noOppositeEdge
  infer_instance

private def xorMask (z p : Mask) : Mask := Fin.ofNat 16 (z.val ^^^ p.val)

private theorem xorMask_twice : ∀ z p, xorMask z (xorMask z p) = p := by decide

private def translateMask (z : Mask) : Mask ≃ Mask :=
  ⟨xorMask z, xorMask z, xorMask_twice z, xorMask_twice z⟩

private theorem translateMask_zero : ∀ z, translateMask z z = 0 := by decide

private theorem translateMask_flip : ∀ z p i,
    translateMask z (maskFlip p i) = maskFlip (translateMask z p) i := by decide

private def permutationAt (i : Fin 24) : Equiv.Perm (Fin 4) :=
  (permsOfList (List.finRange 4))[i.val]?.getD 1

private def axesAt (a : Fin 384) : Equiv.Perm (Fin 4) :=
  permutationAt (Fin.ofNat 24 (a.val / 16))

private def actionAt (a : Fin 384) : Mask ≃ Mask :=
  (relabel (axesAt a)).trans (translateMask (Fin.ofNat 16 a.val))

private theorem actionAt_flip (a : Fin 384) (p : Mask) (i : Fin 4) :
    actionAt a (maskFlip p i) = maskFlip (actionAt a p) (axesAt a i) := by
  simp only [actionAt, Equiv.trans_apply, relabel_flip, translateMask_flip]

private theorem symm_flip {E : Mask ≃ Mask} {σ : Equiv.Perm (Fin 4)}
    (hE : ∀ p i, E (maskFlip p i) = maskFlip (E p) (σ i)) (p : Mask) (i : Fin 4) :
    E.symm (maskFlip p i) = maskFlip (E.symm p) (σ.symm i) := by
  apply E.injective
  rw [Equiv.apply_symm_apply, hE, Equiv.apply_symm_apply, σ.apply_symm_apply]

private theorem map_symm_map (E : Mask ≃ Mask) (S : Finset Mask) :
    (S.map E.toEmbedding).map E.symm.toEmbedding = S := by
  ext p
  simp only [mem_map_equiv, Equiv.symm_symm, E.symm_apply_apply]

private theorem noOppositeEdge_map {L R : Finset Mask}
    (h : noOppositeEdge L R) (E : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4))
    (hE : ∀ p i, E (maskFlip p i) = maskFlip (E p) (σ i)) :
    noOppositeEdge (L.map E.toEmbedding) (R.map E.toEmbedding) := by
  intro p hp i hq
  have hp' : E.symm p ∈ L := mem_map_equiv.mp hp
  have hq' : E.symm (maskFlip p i) ∈ R := mem_map_equiv.mp hq
  rw [symm_flip hE] at hq'
  exact h (E.symm p) hp' (σ.symm i) hq'

/-- One support from each eight-subset orbit of the four-cube. -/
private def supportAt (i : Fin 74) : Finset Mask :=
  match i.val with
  | 0 => {0, 1, 2, 3, 4, 5, 6, 7}
  | 1 => {0, 1, 2, 3, 4, 5, 6, 8}
  | 2 => {0, 1, 2, 3, 4, 5, 6, 9}
  | 3 => {0, 1, 2, 3, 4, 5, 6, 11}
  | 4 => {0, 1, 2, 3, 4, 5, 6, 15}
  | 5 => {0, 1, 2, 3, 4, 5, 8, 9}
  | 6 => {0, 1, 2, 3, 4, 5, 8, 10}
  | 7 => {0, 1, 2, 3, 4, 5, 8, 11}
  | 8 => {0, 1, 2, 3, 4, 5, 8, 14}
  | 9 => {0, 1, 2, 3, 4, 5, 8, 15}
  | 10 => {0, 1, 2, 3, 4, 5, 10, 11}
  | 11 => {0, 1, 2, 3, 4, 5, 10, 12}
  | 12 => {0, 1, 2, 3, 4, 5, 10, 13}
  | 13 => {0, 1, 2, 3, 4, 5, 10, 14}
  | 14 => {0, 1, 2, 3, 4, 5, 10, 15}
  | 15 => {0, 1, 2, 3, 4, 5, 14, 15}
  | 16 => {0, 1, 2, 3, 4, 7, 8, 11}
  | 17 => {0, 1, 2, 3, 4, 7, 8, 12}
  | 18 => {0, 1, 2, 3, 4, 7, 8, 13}
  | 19 => {0, 1, 2, 3, 4, 7, 8, 15}
  | 20 => {0, 1, 2, 3, 4, 7, 9, 10}
  | 21 => {0, 1, 2, 3, 4, 7, 9, 12}
  | 22 => {0, 1, 2, 3, 4, 7, 9, 13}
  | 23 => {0, 1, 2, 3, 4, 7, 9, 14}
  | 24 => {0, 1, 2, 3, 4, 7, 12, 13}
  | 25 => {0, 1, 2, 3, 4, 7, 12, 15}
  | 26 => {0, 1, 2, 3, 4, 7, 13, 14}
  | 27 => {0, 1, 2, 3, 4, 8, 12, 15}
  | 28 => {0, 1, 2, 3, 4, 8, 13, 14}
  | 29 => {0, 1, 2, 3, 4, 8, 13, 15}
  | 30 => {0, 1, 2, 3, 4, 9, 12, 13}
  | 31 => {0, 1, 2, 3, 4, 9, 12, 14}
  | 32 => {0, 1, 2, 3, 4, 9, 12, 15}
  | 33 => {0, 1, 2, 3, 4, 9, 14, 15}
  | 34 => {0, 1, 2, 3, 4, 11, 12, 13}
  | 35 => {0, 1, 2, 3, 4, 11, 12, 15}
  | 36 => {0, 1, 2, 3, 4, 11, 13, 14}
  | 37 => {0, 1, 2, 3, 4, 12, 13, 14}
  | 38 => {0, 1, 2, 3, 4, 12, 13, 15}
  | 39 => {0, 1, 2, 3, 4, 13, 14, 15}
  | 40 => {0, 1, 2, 3, 12, 13, 14, 15}
  | 41 => {0, 1, 2, 4, 7, 8, 11, 13}
  | 42 => {0, 1, 2, 4, 7, 8, 11, 15}
  | 43 => {0, 1, 2, 4, 7, 9, 10, 11}
  | 44 => {0, 1, 2, 4, 7, 9, 10, 12}
  | 45 => {0, 1, 2, 4, 7, 9, 10, 13}
  | 46 => {0, 1, 2, 4, 7, 9, 10, 15}
  | 47 => {0, 1, 2, 4, 7, 9, 11, 13}
  | 48 => {0, 1, 2, 4, 7, 9, 11, 14}
  | 49 => {0, 1, 2, 4, 7, 9, 11, 15}
  | 50 => {0, 1, 2, 4, 7, 9, 14, 15}
  | 51 => {0, 1, 2, 4, 7, 11, 13, 14}
  | 52 => {0, 1, 2, 4, 7, 11, 13, 15}
  | 53 => {0, 1, 2, 4, 9, 10, 11, 12}
  | 54 => {0, 1, 2, 4, 9, 10, 11, 13}
  | 55 => {0, 1, 2, 4, 9, 10, 11, 15}
  | 56 => {0, 1, 2, 4, 9, 10, 12, 15}
  | 57 => {0, 1, 2, 4, 9, 10, 13, 14}
  | 58 => {0, 1, 2, 4, 9, 10, 13, 15}
  | 59 => {0, 1, 2, 4, 9, 11, 13, 14}
  | 60 => {0, 1, 2, 4, 9, 11, 14, 15}
  | 61 => {0, 1, 2, 4, 11, 13, 14, 15}
  | 62 => {0, 1, 2, 5, 6, 7, 11, 12}
  | 63 => {0, 1, 2, 5, 6, 11, 12, 13}
  | 64 => {0, 1, 2, 5, 6, 11, 12, 15}
  | 65 => {0, 1, 2, 5, 6, 11, 13, 14}
  | 66 => {0, 1, 2, 5, 6, 11, 13, 15}
  | 67 => {0, 1, 2, 5, 6, 12, 13, 14}
  | 68 => {0, 1, 2, 5, 6, 13, 14, 15}
  | 69 => {0, 1, 2, 5, 10, 13, 14, 15}
  | 70 => {0, 1, 2, 5, 11, 12, 14, 15}
  | 71 => {0, 1, 2, 7, 11, 12, 13, 14}
  | 72 => {0, 1, 6, 7, 10, 11, 12, 13}
  | 73 => {0, 3, 5, 6, 9, 10, 12, 15}
  | _ => ∅

/-- The 66 ordered pairs use the order in disconnected-exact.jsonl. -/
def representative (i : Fin 66) : Finset Mask × Finset Mask :=
  match i.val with
  | 0 => ({0, 1, 2, 3, 4, 5, 6}, {15})
  | 1 => ({0, 1, 2, 3, 4, 5, 8}, {14})
  | 2 => ({0, 1, 2, 3, 4, 5, 8}, {15})
  | 3 => ({0, 1, 2, 3, 4, 5, 10}, {15})
  | 4 => ({0, 1, 2, 3, 4, 5}, {14, 15})
  | 5 => ({0, 1, 2, 3, 4, 7, 8}, {13})
  | 6 => ({0, 1, 2, 3, 4, 7, 9}, {14})
  | 7 => ({0, 1, 2, 3, 4, 7}, {13, 14})
  | 8 => ({13}, {0, 1, 2, 3, 4, 7, 14})
  | 9 => ({0, 1, 2, 3, 4, 8, 12}, {15})
  | 10 => ({0, 1, 2, 3, 4, 8}, {13, 14})
  | 11 => ({13}, {0, 1, 2, 3, 4, 8, 14})
  | 12 => ({0, 1, 2, 3, 4, 8}, {13, 15})
  | 13 => ({0, 1, 2, 3, 4, 9, 12}, {15})
  | 14 => ({0, 1, 2, 3, 4, 9}, {14, 15})
  | 15 => ({0, 1, 2, 3, 4, 11}, {13, 14})
  | 16 => ({13}, {0, 1, 2, 3, 4, 11, 14})
  | 17 => ({0, 1, 2, 3, 4}, {13, 14, 15})
  | 18 => ({0, 1, 2, 3}, {12, 13, 14, 15})
  | 19 => ({7}, {0, 1, 2, 4, 8, 11, 13})
  | 20 => ({0, 1, 2, 4, 8}, {7, 11, 13})
  | 21 => ({0, 1, 2, 4, 7, 8}, {11, 13})
  | 22 => ({0, 1, 2, 4, 8}, {7, 11, 15})
  | 23 => ({7}, {0, 1, 2, 4, 9, 10, 11})
  | 24 => ({7}, {0, 1, 2, 4, 9, 10, 12})
  | 25 => ({7}, {0, 1, 2, 4, 9, 10, 13})
  | 26 => ({0, 1, 2, 4, 9, 10}, {7, 15})
  | 27 => ({7}, {0, 1, 2, 4, 9, 11, 13})
  | 28 => ({7}, {0, 1, 2, 4, 9, 11, 14})
  | 29 => ({0, 1, 2, 4, 9, 11}, {7, 14})
  | 30 => ({0, 1, 2, 4, 7, 9, 11}, {14})
  | 31 => ({0, 1, 2, 4, 9}, {7, 14, 15})
  | 32 => ({0, 1, 2, 4}, {7, 11, 13, 14})
  | 33 => ({7}, {0, 1, 2, 4, 11, 13, 14})
  | 34 => ({0, 1, 2, 4, 7}, {11, 13, 14})
  | 35 => ({11}, {0, 1, 2, 4, 7, 13, 14})
  | 36 => ({0, 1, 2, 4, 11}, {7, 13, 14})
  | 37 => ({7, 11}, {0, 1, 2, 4, 13, 14})
  | 38 => ({0, 1, 2, 4, 7, 11}, {13, 14})
  | 39 => ({0, 1, 2, 4}, {7, 11, 13, 15})
  | 40 => ({0, 1, 2, 4, 9, 10, 12}, {15})
  | 41 => ({0, 1, 2, 4, 9, 11, 13}, {14})
  | 42 => ({0, 1, 2, 4}, {11, 13, 14, 15})
  | 43 => ({0, 1, 2, 5, 6, 7}, {11, 12})
  | 44 => ({11}, {0, 1, 2, 5, 6, 7, 12})
  | 45 => ({11}, {0, 1, 2, 5, 6, 12, 13})
  | 46 => ({0, 1, 2, 5, 6}, {11, 12, 15})
  | 47 => ({12}, {0, 1, 2, 5, 6, 11, 15})
  | 48 => ({0, 1, 2, 5, 6, 12}, {11, 15})
  | 49 => ({11}, {0, 1, 2, 5, 6, 13, 14})
  | 50 => ({0, 1, 2, 5}, {11, 12, 14, 15})
  | 51 => ({0, 1, 2}, {7, 11, 12, 13, 14})
  | 52 => ({7}, {0, 1, 2, 11, 12, 13, 14})
  | 53 => ({0, 1, 2, 7}, {11, 12, 13, 14})
  | 54 => ({7, 11}, {0, 1, 2, 12, 13, 14})
  | 55 => ({0, 1}, {6, 7, 10, 11, 12, 13})
  | 56 => ({0, 1, 6, 7}, {10, 11, 12, 13})
  | 57 => ({0}, {3, 5, 6, 9, 10, 12, 15})
  | 58 => ({0, 3}, {5, 6, 9, 10, 12, 15})
  | 59 => ({0, 3, 5}, {6, 9, 10, 12, 15})
  | 60 => ({0, 3, 5, 6}, {9, 10, 12, 15})
  | 61 => ({0, 3, 5, 9}, {6, 10, 12, 15})
  | 62 => ({6, 9}, {0, 3, 5, 10, 12, 15})
  | 63 => ({0, 6, 9}, {3, 5, 10, 12, 15})
  | 64 => ({0, 3, 6, 9}, {5, 10, 12, 15})
  | 65 => ({5, 6, 9, 10}, {0, 3, 12, 15})
  | _ => (∅, ∅)

def representatives : Finset (Finset Mask × Finset Mask) :=
  univ.image representative

private theorem support_card (i : Fin 74) : (supportAt i).card = 8 := by
  fin_cases i <;> decide

private def supportBlock (i : Fin 68) : List (ℕ × ℕ) :=
  if i.val < 34 then supportBlockLow i else supportBlockHigh i

private def supportWitnesses : List (ℕ × ℕ) :=
  ((List.finRange 68).map supportBlock).flatten

private def supportIndex (w : ℕ × ℕ) : Fin 74 := Fin.ofNat 74 (w.2 / 384)
private def actionIndex (w : ℕ × ℕ) : Fin 384 := Fin.ofNat 384 w.2

private def supportImage (w : ℕ × ℕ) : Finset Mask :=
  (supportAt (supportIndex w)).map (actionAt (actionIndex w)).toEmbedding

private def supportCode (S : Finset Mask) : ℕ := ∑ p ∈ S, 2 ^ p.val

private def supportOK (w : ℕ × ℕ) : Bool :=
  decide (0 ∈ supportImage w ∧ supportCode ((supportImage w).erase 0) = w.1)

-- Independent checks keep the reduction of the support table bounded.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock0_checked :
    (supportBlock 0).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock1_checked :
    (supportBlock 1).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock2_checked :
    (supportBlock 2).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock3_checked :
    (supportBlock 3).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock4_checked :
    (supportBlock 4).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock5_checked :
    (supportBlock 5).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock6_checked :
    (supportBlock 6).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock7_checked :
    (supportBlock 7).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock8_checked :
    (supportBlock 8).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock9_checked :
    (supportBlock 9).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock10_checked :
    (supportBlock 10).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock11_checked :
    (supportBlock 11).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock12_checked :
    (supportBlock 12).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock13_checked :
    (supportBlock 13).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock14_checked :
    (supportBlock 14).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock15_checked :
    (supportBlock 15).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock16_checked :
    (supportBlock 16).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock17_checked :
    (supportBlock 17).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock18_checked :
    (supportBlock 18).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock19_checked :
    (supportBlock 19).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock20_checked :
    (supportBlock 20).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock21_checked :
    (supportBlock 21).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock22_checked :
    (supportBlock 22).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock23_checked :
    (supportBlock 23).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock24_checked :
    (supportBlock 24).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock25_checked :
    (supportBlock 25).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock26_checked :
    (supportBlock 26).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock27_checked :
    (supportBlock 27).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock28_checked :
    (supportBlock 28).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock29_checked :
    (supportBlock 29).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock30_checked :
    (supportBlock 30).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock31_checked :
    (supportBlock 31).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock32_checked :
    (supportBlock 32).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock33_checked :
    (supportBlock 33).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock34_checked :
    (supportBlock 34).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock35_checked :
    (supportBlock 35).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock36_checked :
    (supportBlock 36).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock37_checked :
    (supportBlock 37).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock38_checked :
    (supportBlock 38).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock39_checked :
    (supportBlock 39).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock40_checked :
    (supportBlock 40).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock41_checked :
    (supportBlock 41).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock42_checked :
    (supportBlock 42).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock43_checked :
    (supportBlock 43).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock44_checked :
    (supportBlock 44).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock45_checked :
    (supportBlock 45).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock46_checked :
    (supportBlock 46).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock47_checked :
    (supportBlock 47).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock48_checked :
    (supportBlock 48).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock49_checked :
    (supportBlock 49).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock50_checked :
    (supportBlock 50).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock51_checked :
    (supportBlock 51).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock52_checked :
    (supportBlock 52).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock53_checked :
    (supportBlock 53).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock54_checked :
    (supportBlock 54).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock55_checked :
    (supportBlock 55).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock56_checked :
    (supportBlock 56).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock57_checked :
    (supportBlock 57).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock58_checked :
    (supportBlock 58).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock59_checked :
    (supportBlock 59).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock60_checked :
    (supportBlock 60).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock61_checked :
    (supportBlock 61).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock62_checked :
    (supportBlock 62).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock63_checked :
    (supportBlock 63).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock64_checked :
    (supportBlock 64).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock65_checked :
    (supportBlock 65).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock66_checked :
    (supportBlock 66).all supportOK = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Kernel reduction checks a block of translated supports.
private theorem supportBlock67_checked :
    (supportBlock 67).all supportOK = true := by decide

private theorem supportBlocks_checked (i : Fin 68) :
    (supportBlock i).all supportOK = true := by
  fin_cases i
  · exact supportBlock0_checked
  · exact supportBlock1_checked
  · exact supportBlock2_checked
  · exact supportBlock3_checked
  · exact supportBlock4_checked
  · exact supportBlock5_checked
  · exact supportBlock6_checked
  · exact supportBlock7_checked
  · exact supportBlock8_checked
  · exact supportBlock9_checked
  · exact supportBlock10_checked
  · exact supportBlock11_checked
  · exact supportBlock12_checked
  · exact supportBlock13_checked
  · exact supportBlock14_checked
  · exact supportBlock15_checked
  · exact supportBlock16_checked
  · exact supportBlock17_checked
  · exact supportBlock18_checked
  · exact supportBlock19_checked
  · exact supportBlock20_checked
  · exact supportBlock21_checked
  · exact supportBlock22_checked
  · exact supportBlock23_checked
  · exact supportBlock24_checked
  · exact supportBlock25_checked
  · exact supportBlock26_checked
  · exact supportBlock27_checked
  · exact supportBlock28_checked
  · exact supportBlock29_checked
  · exact supportBlock30_checked
  · exact supportBlock31_checked
  · exact supportBlock32_checked
  · exact supportBlock33_checked
  · exact supportBlock34_checked
  · exact supportBlock35_checked
  · exact supportBlock36_checked
  · exact supportBlock37_checked
  · exact supportBlock38_checked
  · exact supportBlock39_checked
  · exact supportBlock40_checked
  · exact supportBlock41_checked
  · exact supportBlock42_checked
  · exact supportBlock43_checked
  · exact supportBlock44_checked
  · exact supportBlock45_checked
  · exact supportBlock46_checked
  · exact supportBlock47_checked
  · exact supportBlock48_checked
  · exact supportBlock49_checked
  · exact supportBlock50_checked
  · exact supportBlock51_checked
  · exact supportBlock52_checked
  · exact supportBlock53_checked
  · exact supportBlock54_checked
  · exact supportBlock55_checked
  · exact supportBlock56_checked
  · exact supportBlock57_checked
  · exact supportBlock58_checked
  · exact supportBlock59_checked
  · exact supportBlock60_checked
  · exact supportBlock61_checked
  · exact supportBlock62_checked
  · exact supportBlock63_checked
  · exact supportBlock64_checked
  · exact supportBlock65_checked
  · exact supportBlock66_checked
  · exact supportBlock67_checked

private theorem support_valid (w : ℕ × ℕ) (hw : w ∈ supportWitnesses) :
    0 ∈ supportImage w ∧ supportCode ((supportImage w).erase 0) = w.1 := by
  obtain ⟨block, hb, hwb⟩ := List.mem_flatten.mp hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  exact of_decide_eq_true (List.all_eq_true.mp (supportBlocks_checked i) w hwb)

private def codeBlocks : List (List ℕ) :=
  (List.finRange 68).map (fun i => (supportBlock i).map Prod.fst)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem codeBlock_chain (i : Fin 68) :
    ((supportBlock i).map Prod.fst).IsChain (· < ·) := by
  fin_cases i <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem codeBlocks_endpoints :
    codeBlocks.IsChain (fun l₁ l₂ =>
      l₁.getLast?.getD 0 < l₂.head?.getD 0) := by decide

private theorem codeBlocks_join :
    codeBlocks.IsChain (fun l₁ l₂ =>
      ∀ᵉ (x ∈ l₁.getLast?) (y ∈ l₂.head?), x < y) := by
  apply codeBlocks_endpoints.imp
  intro l₁ l₂ h x hx y hy
  change l₁.getLast? = some x at hx
  change l₂.head? = some y at hy
  simpa only [hx, hy, Option.getD_some] using h

set_option maxRecDepth 8192 in
private theorem codeBlocks_nonempty : [] ∉ codeBlocks := by decide

private theorem witness_codes_nodup : (supportWitnesses.map Prod.fst).Nodup := by
  have heq : supportWitnesses.map Prod.fst = codeBlocks.flatten := by
    simp only [supportWitnesses, List.map_flatten, List.map_map, codeBlocks, Function.comp_def]
  rw [heq]
  have hc : codeBlocks.flatten.IsChain (· < ·) :=
    (List.isChain_flatten codeBlocks_nonempty).2
      ⟨fun l hl => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
        exact codeBlock_chain i, codeBlocks_join⟩
  exact (List.isChain_iff_pairwise.mp hc).imp (fun h => ne_of_lt h)

private def supportImages : List (Finset Mask) :=
  supportWitnesses.map (fun w => (supportImage w).erase 0)

private theorem supportImages_nodup : supportImages.Nodup := by
  apply List.Nodup.of_map (f := supportCode)
  have he : supportImages.map supportCode = supportWitnesses.map Prod.fst := by
    unfold supportImages
    rw [List.map_map]
    exact List.map_congr_left fun w hw => (support_valid w hw).2
  rw [he]
  exact witness_codes_nodup

private def supportKeys : Finset (Finset Mask) := supportImages.toFinset

private def supportCandidates : Finset (Finset Mask) :=
  ((univ : Finset Mask).erase 0).powersetCard 7

private theorem candidates_card : supportCandidates.card = 6435 := by
  rw [supportCandidates, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ]
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem witness_count : supportWitnesses.length = 6435 := by
  rw [supportWitnesses, List.length_flatten, List.map_map]
  decide

private theorem supportKeys_eq_candidates : supportKeys = supportCandidates := by
  apply eq_of_subset_of_card_le
  · intro F hF
    change F ∈ supportImages.toFinset at hF
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hF)
    have hz := (support_valid w hw).1
    apply mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro p hp
      exact mem_erase.mpr ⟨(mem_erase.mp hp).1, mem_univ _⟩
    · rw [card_erase_of_mem hz, supportImage, card_map, support_card]
  · rw [candidates_card]
    change 6435 ≤ supportImages.toFinset.card
    rw [List.toFinset_card_of_nodup supportImages_nodup, supportImages, List.length_map,
      witness_count]

/-- Every eight-element support admits a translation and permutation to a
listed support. The same permutation acts on the four axes. -/
private theorem support_covered (S : Finset Mask) (hS : S.card = 8) :
    ∃ (s : Fin 74) (E : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4)),
      (∀ p i, E (maskFlip p i) = maskFlip (E p) (σ i)) ∧
      S.map E.toEmbedding = supportAt s := by
  obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < S.card)
  let T := S.map (translateMask z).toEmbedding
  have ht0 : 0 ∈ T := mem_map.mpr ⟨z, hz, translateMask_zero z⟩
  have htcard : T.card = 8 := by simpa only [T, card_map] using hS
  have hk : T.erase 0 ∈ supportKeys := by
    rw [supportKeys_eq_candidates]
    apply mem_powersetCard.mpr
    refine ⟨?_, by rw [card_erase_of_mem ht0, htcard]⟩
    intro p hp
    exact mem_erase.mpr ⟨(mem_erase.mp hp).1, mem_univ _⟩
  change T.erase 0 ∈ supportImages.toFinset at hk
  obtain ⟨w, hw, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  have hfull : supportImage w = T := by
    calc
      supportImage w = insert 0 ((supportImage w).erase 0) :=
        (insert_erase (support_valid w hw).1).symm
      _ = insert 0 (T.erase 0) := congrArg (insert 0) he
      _ = T := insert_erase ht0
  let A := actionAt (actionIndex w)
  refine ⟨supportIndex w, (translateMask z).trans A.symm, (axesAt (actionIndex w)).symm, ?_, ?_⟩
  · intro p i
    simp only [Equiv.trans_apply, translateMask_flip, A, symm_flip (actionAt_flip (actionIndex w))]
  · change S.map ((translateMask z).toEmbedding.trans A.symm.toEmbedding) = _
    rw [← map_map]
    change T.map A.symm.toEmbedding = _
    rw [← hfull]
    exact map_symm_map A (supportAt (supportIndex w))

private def colourOptions (S : Finset Mask) : Finset (Finset Mask) :=
  S.powerset.filter (fun L => L.Nonempty ∧ (S \ L).Nonempty ∧ noOppositeEdge L (S \ L))

private def colourPair (S : Finset Mask) (w : ColourWitness) : Finset Mask × Finset Mask :=
  if ColourWitness.swap w then (S \ ColourWitness.left w, ColourWitness.left w)
  else (ColourWitness.left w, S \ ColourWitness.left w)

private def colourOK (s : Fin 74) (w : ColourWitness) : Bool :=
  decide ((ColourWitness.left w) ⊆ supportAt s ∧ (ColourWitness.left w).Nonempty ∧
    ((supportAt s) \ ColourWitness.left w).Nonempty ∧
    noOppositeEdge (ColourWitness.left w) ((supportAt s) \ ColourWitness.left w) ∧
    ((colourPair (supportAt s) w).1.map (actionAt (ColourWitness.action w)).toEmbedding,
      (colourPair (supportAt s) w).2.map (actionAt (ColourWitness.action w)).toEmbedding) =
      representative (ColourWitness.target w))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem colourWitnesses_checked (s : Fin 74) :
    (colourWitnesses s).all (colourOK s) = true := by
  fin_cases s <;> decide

private theorem colour_valid (s : Fin 74) (w : ColourWitness) (hw : w ∈ colourWitnesses s) :
    (ColourWitness.left w) ⊆ supportAt s ∧ (ColourWitness.left w).Nonempty ∧
      ((supportAt s) \ ColourWitness.left w).Nonempty ∧
      noOppositeEdge (ColourWitness.left w) ((supportAt s) \ ColourWitness.left w) ∧
      ((colourPair (supportAt s) w).1.map (actionAt (ColourWitness.action w)).toEmbedding,
        (colourPair (supportAt s) w).2.map (actionAt (ColourWitness.action w)).toEmbedding) =
        representative (ColourWitness.target w) :=
  of_decide_eq_true (List.all_eq_true.mp (colourWitnesses_checked s) w hw)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem colour_codes_chain (s : Fin 74) :
    ((colourWitnesses s).map (supportCode ∘ ColourWitness.left)).IsChain (· < ·) := by
  fin_cases s <;> decide

private theorem colour_keys_nodup (s : Fin 74) :
    ((colourWitnesses s).map ColourWitness.left).Nodup := by
  apply List.Nodup.of_map (f := supportCode)
  rw [List.map_map]
  exact (List.isChain_iff_pairwise.mp (colour_codes_chain s)).imp (fun h => ne_of_lt h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem colour_count (s : Fin 74) :
    (colourOptions (supportAt s)).card = (colourWitnesses s).length := by
  fin_cases s <;> decide

private theorem colourKeys_cover (s : Fin 74) :
    colourOptions (supportAt s) ⊆ ((colourWitnesses s).map ColourWitness.left).toFinset := by
  have he : ((colourWitnesses s).map ColourWitness.left).toFinset =
      colourOptions (supportAt s) := by
    apply eq_of_subset_of_card_le
    · intro L hL
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hL)
      have hv := colour_valid s w hw
      exact mem_filter.mpr ⟨mem_powerset.mpr hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
    · rw [List.toFinset_card_of_nodup (colour_keys_nodup s), List.length_map, colour_count]
  exact he.ge

/-- A disjoint, nonempty bichromatic eight-pure layout with no opposite
edge admits a cube symmetry and colour choice taking it to a certificate row. -/
theorem covered {pure : Bool → Finset Mask}
    (hdis : Disjoint (pure false) (pure true))
    (hsize : (pure false).card + (pure true).card = 8)
    (hL : (pure false).Nonempty) (hR : (pure true).Nonempty)
    (hsep : noOppositeEdge (pure false) (pure true)) :
    ∃ (c : Bool) (E : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4)),
      (∀ p i, E (maskFlip p i) = maskFlip (E p) (σ i)) ∧
      ((pure c).map E.toEmbedding, (pure (!c)).map E.toEmbedding) ∈ representatives := by
  have hS : (pure false ∪ pure true).card = 8 :=
    (card_union_of_disjoint hdis).trans hsize
  obtain ⟨s, E, σ, hE, hshape⟩ := support_covered _ hS
  let L := (pure false).map E.toEmbedding
  let R := (pure true).map E.toEmbedding
  have hLR : L ∪ R = supportAt s := by
    simpa only [map_union, L, R] using hshape
  have hdis' : Disjoint L R := (Finset.disjoint_map E.toEmbedding).2 hdis
  have hR' : supportAt s \ L = R := by
    rw [← hLR]
    ext p
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun hp => ⟨Or.inr hp, fun hL => disjoint_left.mp hdis' hL hp⟩⟩
  have hopt : L ∈ colourOptions (supportAt s) := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr ?_, ?_⟩
    · rw [← hLR]
      exact subset_union_left
    · rw [hR']
      exact ⟨hL.map, hR.map, noOppositeEdge_map hsep E σ hE⟩
  obtain ⟨w, hw, hwLeft⟩ :=
    List.mem_map.mp (List.mem_toFinset.mp (colourKeys_cover s hopt))
  have hcol :
      ((colourPair (supportAt s) w).1.map (actionAt (ColourWitness.action w)).toEmbedding,
        (colourPair (supportAt s) w).2.map (actionAt (ColourWitness.action w)).toEmbedding) =
        representative (ColourWitness.target w) :=
    (colour_valid s w hw).2.2.2.2
  refine ⟨ColourWitness.swap w, E.trans (actionAt (ColourWitness.action w)),
    σ.trans (axesAt (ColourWitness.action w)), ?_, ?_⟩
  · intro p i
    simp only [Equiv.trans_apply, hE, actionAt_flip]
  · have hpair :
        ((pure (ColourWitness.swap w)).map E.toEmbedding, (pure (!(ColourWitness.swap w))).map E.toEmbedding) =
          colourPair (supportAt s) w := by
      rw [colourPair, hwLeft, hR']
      cases hs : ColourWitness.swap w <;> simp [hs, L, R]
    rw [← hpair] at hcol
    have hmap (T : Finset Mask) :
        (T.map E.toEmbedding).map (actionAt (ColourWitness.action w)).toEmbedding =
          T.map (E.trans (actionAt (ColourWitness.action w))).toEmbedding := map_map _ _ _
    change (((pure (ColourWitness.swap w)).map E.toEmbedding).map
      (actionAt (ColourWitness.action w)).toEmbedding,
      ((pure (!ColourWitness.swap w)).map E.toEmbedding).map
        (actionAt (ColourWitness.action w)).toEmbedding) = _ at hcol
    simp only [hmap] at hcol
    rw [hcol]
    exact mem_image.mpr ⟨ColourWitness.target w, mem_univ _, rfl⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DisconnectedEightPureOrbits
