/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9EvenBankZeroTranslation
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case43-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Free translation preserves the chosen supports and forbidden contacts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCandidate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient

/-! Normalize an even point in the zero transverse bank by free translation. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EvenBankZeroTranslation

open BalancedCriticalSpectrum (Q)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
  (normalize origin)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9FourteenPureCandidate (Candidate)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (cubeMask)
open Q9TightDistanceTwoNormalized (normalize_minimumDisplacements)
open Q9TransverseEdgeProfile (bank mem_bank)
open private normalize_center from
  D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeCoordinateNormalization
open private normalize_bank normalize_chosenSupport normalize_regular_balanced from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureAmbient
open private normalize_hammingDist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactNormalized

local notation "freeZero" => (fun _ : Fin 5 => false)

open Classical in
/-- Translation by a chosen blue point in the zero transverse bank preserves
both candidate colours, their chosen masks and the forbidden direction pairs. -/
theorem candidate_at_even_bank_zero {R B : Finset (Q 9)} (h : Candidate R B)
    {o : Q 9} (ho : o ∈ bank B transverse false (cubeMask 0)) :
    let E := normalize (Equiv.refl (Fin 9)) o
    Candidate (R.map E.toEmbedding) (B.map E.toEmbedding) ∧
    (∀ S : Finset (Q 9), chosenSupport (S.map E.toEmbedding) false = chosenSupport S false) ∧
    lift freeZero (cubeMask 0) ∈ bank (B.map E.toEmbedding) transverse false (cubeMask 0) := by
  let σ := Equiv.refl (Fin 9)
  let E := normalize σ o
  let R' := R.map E.toEmbedding
  let B' := B.map E.toEmbedding
  have ⟨_, hpar, htrans⟩ := mem_bank.mp ho
  have hshift : false + parity o = false := by
    rw [show parity o = false from hpar] <;> rfl
  have hproj (v : Q 9) : E v ∘ transverse = (Equiv.refl (Q 4)) (v ∘ transverse) := by
    funext i
    have ho' : o (transverse i) = false := by
      change (o ∘ transverse) i = false
      rw [htrans]
      have hz : ∀ j : Fin 4, cubeMask 0 j = false := by decide +kernel
      exact hz i
    change (v (transverse i) != o (transverse i)) = v (transverse i)
    rw [ho']
    cases v (transverse i) <;> rfl
  have hmap (S : Finset (Q 9)) : chosenSupport (S.map E.toEmbedding) false =
      chosenSupport S false := by
    have hm := normalize_chosenSupport σ o (Equiv.refl (Q 4)) hproj S false
    rw [hshift] at hm
    simpa [E, Finset.map_refl] using hm
  obtain ⟨hr, hbr⟩ := normalize_regular_balanced σ o h.regularR h.balancedR
  obtain ⟨hb, hbb⟩ := normalize_regular_balanced σ o h.regularB h.balancedB
  have hd : minimumDisplacements R' B' false 2 = minimumDisplacements R B false 2 := by
    have ht := normalize_minimumDisplacements σ o R B false 2
    rw [hshift] at ht
    have hm : (Finset.mapEmbedding σ.symm.toEmbedding).toEmbedding =
        Function.Embedding.refl (Finset (Fin 9)) := by
      apply Function.Embedding.ext
      intro s
      change s.map (Function.Embedding.refl _) = s
      exact Finset.map_refl
    simpa only [hm, Finset.map_refl] using ht
  have h' : Candidate R' B' := {
    regularR := hr
    regularB := hb
    balancedR := hbr
    balancedB := hbb
    largeR := by simpa only [R', Finset.card_map] using h.largeR
    largeB := by simpa only [B', Finset.card_map] using h.largeB
    total := by simpa only [R', B', Finset.card_map] using h.total
    sep := by
      intro r hr b hb
      obtain ⟨r0, hr0, rfl⟩ := Finset.mem_map.mp hr
      obtain ⟨b0, hb0, rfl⟩ := Finset.mem_map.mp hb
      change 2 ≤ hammingDist (normalize σ o r0) (normalize σ o b0)
      rw [normalize_hammingDist]
      exact h.sep r0 hr0 b0 hb0
    inside := hd.symm ▸ h.inside
    missing := hd.symm ▸ h.missing
  }
  have hz : E o = lift freeZero (cubeMask 0) := by
    have horigin : origin = lift freeZero (cubeMask 0) := by decide +kernel
    exact (normalize_center σ o).trans horigin
  have hblue0 : lift freeZero (cubeMask 0) ∈ bank B' transverse false (cubeMask 0) := by
    have hbank := normalize_bank σ o (Equiv.refl (Q 4)) hproj B false (cubeMask 0)
    rw [hshift] at hbank
    change bank B' transverse false (cubeMask 0) =
        (bank B transverse false (cubeMask 0)).map E.toEmbedding at hbank
    rw [hbank]
    exact Finset.mem_map.mpr ⟨o, ho, hz⟩
  exact ⟨h', hmap, hblue0⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EvenBankZeroTranslation
