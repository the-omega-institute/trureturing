/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubeBalancedFibreCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Eigenspace.Basic]
   utility: none
   digest: A balanced subcubic five-axis fibre has at most seventeen occupied vertices. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubeBipartiteGram
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubeFibreIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubeFreeParityGram
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubeGramCompression
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubeSwitchingSplitGram

/-! A balanced subcubic five-axis fibre has at most seventeen occupied vertices. -/

set_option autoImplicit false

namespace FiveCubeBalancedFibreCapacity

open scoped Matrix
open Finset
open D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeComponentBoundary (directions)
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9MaskedGram (maskedBlock)
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
  (parityBank)
open FiveCubeFibreIncidence (ordinaryBlock)

open Classical in
/-- Compression to the occupied parity shores and the minimum critical component
size force a total occupancy of at most seventeen. -/
theorem parity_banks_card_add_le_seventeen (S : Finset (Q 9)) (A : Finset (Fin 9))
    (hA : A.card = 5) (z : Q 9) (b : Bool)
    (hbal : IsBalanced S) (hdeg : ∀ x ∈ S, (directions S x).card ≤ 3) :
    (parityBank S A z b).card + (parityBank S A z (!b)).card ≤ 17 := by
  let L := parityBank S A z b
  let H := (parityBank univ A z b).filter (fun x => x ∉ S)
  let R := parityBank S A z (!b)
  let B := ordinaryBlock S A z b
  let C := maskedBlock A H R
  obtain ⟨a, d, ha, hd, hab⟩ :=
    FiveCubeFibreIncidence.exists_switching_diagonal (A := A) (z := z) (b := b) hbal
  have hgram := FiveCubeGramCompression.switched_split_gram a d
    (maskedBlock A L R) B C ha hd hab
    (FiveCubeFreeParityGram.five_axis_split_gram S A hA z b)
  have hpsd := FiveCubeGramCompression.posSemidef_sub_gram B (C * Matrix.diagonal d) hgram
  have hcomponents := FiveCubeBipartiteGram.ten_mul_finrank_eigenspace_le_card_add B
    (FiveCubeFibreIncidence.ordinaryBlock_zero_or_one (S := S) (A := A) (z := z) (b := b))
    hpsd (FiveCubeFibreIncidence.row_card_le_three hdeg)
    (FiveCubeFibreIncidence.column_card_le_three hdeg)
    (FiveCubeFibreIncidence.noFour hbal) (FiveCubeFibreIncidence.noSix hbal)
  have hrows := FiveCubeFreeParityGram.five_axis_row_card S A hA z b
  have hcap := FiveCubeGramCompression.card_add_le_seventeen B (C * Matrix.diagonal d)
    hgram (by simpa [L, H] using hrows) hcomponents
  simpa [L, R, Fintype.card_coe] using hcap

end FiveCubeBalancedFibreCapacity
