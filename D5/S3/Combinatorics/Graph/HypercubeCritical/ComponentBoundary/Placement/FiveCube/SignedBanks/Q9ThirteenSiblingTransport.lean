/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenSiblingTransport
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-sibling-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two transverse cube actions put Cases 37 and 48 in the Case 27 red geometry. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenSiblingBlue
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27Star

/-! Cases 37 and 48 have the same red support as Case 27 after transverse cube actions. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenSiblingBlue

open Finset
open BalancedCriticalSpectrum (Q)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9FourteenPureCandidate (Candidate)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9TightDistanceTwoNormalized (normalize_minimumDisplacements)
open Q9TransverseActionGeometry (extendAxes extendAxes_free extendAxes_transverse)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize)
open private translation permute from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private lift_transverse from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private normalize_chosenSupport normalize_regular_balanced standardFreeAxes_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient
open private normalize_hammingDist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactNormalized

/-- The red support before sending the two sibling cases to Case 27 coordinates. -/
def originalRed (case48 : Bool) : Finset Mask :=
  if case48 then {0, 3, 4, 5, 6, 7, 12, 15} else {0, 1, 3, 5, 6, 7, 9, 15}

def originalBlue (case48 : Bool) : Finset Mask :=
  if case48 then {0, 1, 2, 3, 5, 8, 9, 10, 11, 13, 14} else {0, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14}

private def axes (b : Bool) : Equiv.Perm (Fin 4) :=
  if b then (Equiv.swap 0 1).trans (Equiv.swap 0 2) else Equiv.refl _

private def translateMask (b : Bool) : Mask := if b then 5 else 3

private def origin (b : Bool) : Q 9 := lift (fun _ : Fin 5 => false) (cubeMask (translateMask b))

private def action (b : Bool) : Q 4 ≃ Q 4 :=
  (permute (axes b)).trans (translation (cubeMask 3))

private theorem origin_even : ∀ b, parity (origin b) = false := by decide +kernel

private theorem translate_bit : ∀ b (i : Fin 4),
    cubeMask (translateMask b) ((axes b).symm i) = cubeMask 3 i := by decide +kernel

private theorem map_red : ∀ b,
    ((originalRed b).map cubeMask.toEmbedding).map (action b).toEmbedding =
      Q9ThirteenCase27Factors.redSupport.map cubeMask.toEmbedding := by decide +kernel

private theorem map_blue : ∀ b,
    ((originalBlue b).map cubeMask.toEmbedding).map (action b).toEmbedding =
      (support b).map cubeMask.toEmbedding := by decide +kernel

open Classical in
/-- Transport both sibling supports to the shared red geometry while keeping
the two free directions distinguished by the distance-two contact hypothesis. -/
theorem sibling_transport (b : Bool) {R B : Finset (Q 9)} (h : Candidate R B)
    (hR : chosenSupport R false = (originalRed b).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (originalBlue b).map cubeMask.toEmbedding) :
    ∃ R' B' : Finset (Q 9), Candidate R' B' ∧
      chosenSupport R' false = Q9ThirteenCase27Factors.redSupport.map cubeMask.toEmbedding ∧
      chosenSupport B' false = (support b).map cubeMask.toEmbedding := by
  let σ := (extendAxes (axes b)).symm
  let o := origin b
  let E := normalize σ o
  let R' := R.map E.toEmbedding
  let B' := B.map E.toEmbedding
  have hs : false + parity o = false := by
    change false + parity (origin b) = false
    rw [origin_even b] <;> rfl
  have ht (i : Fin 4) : σ (transverse i) = transverse ((axes b).symm i) := by
    apply (extendAxes (axes b)).injective
    change extendAxes (axes b) ((extendAxes (axes b)).symm (transverse i)) = _
    rw [Equiv.apply_symm_apply, extendAxes_transverse, Equiv.apply_symm_apply]
  have hf (i : Fin 5) : σ (i.castAdd 4) = i.castAdd 4 := by
    apply (extendAxes (axes b)).injective
    change extendAxes (axes b) ((extendAxes (axes b)).symm (i.castAdd 4)) = _
    rw [Equiv.apply_symm_apply, extendAxes_free]
  have hproj (x : Q 9) : E x ∘ transverse = action b (x ∘ transverse) := by
    funext i
    change (x (σ (transverse i)) != o (σ (transverse i))) =
      Bool.xor (cubeMask 3 i) (x (transverse ((axes b).symm i)))
    rw [ht]
    have ho : o ∘ transverse = cubeMask (translateMask b) := lift_transverse _ _
    have hbit : o (transverse ((axes b).symm i)) = cubeMask 3 i :=
      (congrFun ho _).trans (translate_bit b i)
    rw [hbit]
    cases x (transverse ((axes b).symm i)) <;> cases cubeMask 3 i <;> rfl
  have hmap (S : Finset (Q 9)) : chosenSupport (S.map E.toEmbedding) false =
      (chosenSupport S false).map (action b).toEmbedding := by
    have hh := normalize_chosenSupport σ o (action b) hproj S false
    rw [hs] at hh
    exact hh
  have hd (T : Finset (Fin 9)) :
      T.map σ.toEmbedding ∈ minimumDisplacements R B false 2 ↔
        T ∈ minimumDisplacements R' B' false 2 := by
    have hh := normalize_minimumDisplacements σ o R B false 2
    rw [hs] at hh
    change T.map σ.toEmbedding ∈ _ ↔ T ∈ minimumDisplacements
      (R.map (normalize σ o).toEmbedding) (B.map (normalize σ o).toEmbedding) false 2
    simp only [hh, ← Equiv.finsetCongr_toEmbedding, mem_map_equiv,
      Equiv.finsetCongr_symm, Equiv.symm_symm, Equiv.finsetCongr_apply]
  obtain ⟨hr, hbr⟩ := normalize_regular_balanced σ o h.regularR h.balancedR
  obtain ⟨hb, hbb⟩ := normalize_regular_balanced σ o h.regularB h.balancedB
  have h' : Candidate R' B' := {
    regularR := hr
    regularB := hb
    balancedR := hbr
    balancedB := hbb
    largeR := by simpa [R'] using h.largeR
    largeB := by simpa [B'] using h.largeB
    total := by simpa [R', B'] using h.total
    sep := by
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      change 2 ≤ hammingDist (normalize σ o u) (normalize σ o v)
      rw [normalize_hammingDist]
      exact h.sep u hu v hv
    inside := by
      intro T hT hsub
      apply h.inside _ ((hd T).mpr hT)
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      have hj' := hsub hj
      change j ∈ Q9FourteenPureAmbient.standardFreeAxes at hj'
      change σ j ∈ Q9FourteenPureAmbient.standardFreeAxes
      rw [standardFreeAxes_eq] at hj' ⊢
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hj'
      exact mem_map.mpr ⟨k, hk, (hf k).symm⟩
    missing := by
      have hz : σ (0 : Fin 9) = 0 := hf 0
      have ho : σ (1 : Fin 9) = 1 := hf 1
      intro i
      rcases h.missing ((axes b).symm i) with ⟨h0, h1⟩
      constructor
      · intro hc
        apply h0
        simpa [hz, ht] using (hd {0, transverse i}).mpr hc
      · intro hc
        apply h1
        simpa [ho, ht] using (hd {1, transverse i}).mpr hc
  }
  refine ⟨R', B', h', ?_, ?_⟩
  · rw [hmap R, hR, map_red]
  · rw [hmap B, hB, map_blue]

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenSiblingBlue
