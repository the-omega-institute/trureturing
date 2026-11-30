/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureSectorNormalization
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exceptional distance and mixed occupancy determine the normalized sector. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPurePairNormalization
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureOrbitChecks
import Mathlib.Data.Finset.SymmDiff

/-! Exceptional distance and mixed occupancy determine the normalized sector. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover

open Finset
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9FourteenPurePairNormalization (second normalize_pair)
open scoped symmDiff

private theorem sector_of_mixed (d : Fin 4) {M : Finset Mask}
    (hsub : M ⊆ {0, second d}) (horder : 0 ∈ M → second d ∈ M) :
    ∃ s : Sector, pure s = univ \ {0, second d} ∧ mixed s = M := by
  let m : Fin 3 := if 0 ∈ M then 2 else if second d ∈ M then 1 else 0
  let s : Sector := ⟨3 * d.val + m.val, by omega⟩
  have hdiv : s.val / 3 = d.val := by dsimp [s]; omega
  have hmod : s.val % 3 = m.val := by dsimp [s]; omega
  have hmask : exceptionalMask s = second d := by
    simp [exceptionalMask, distance, second, hdiv]
  have hmem (r : Mask) :
      r ∈ M ↔ (r = 0 ∧ 0 ∈ M) ∨ (r = second d ∧ second d ∈ M) := by
    constructor
    · intro hr
      rcases mem_insert.mp (hsub hr) with rfl | hs
      · exact Or.inl ⟨rfl, hr⟩
      · obtain rfl := mem_singleton.mp hs
        exact Or.inr ⟨rfl, hr⟩
    · rintro (⟨rfl, hr⟩ | ⟨rfl, hr⟩) <;> exact hr
  refine ⟨s, by rw [pure_eq, hmask], ?_⟩
  rw [mixed_eq, hmod, hmask]
  ext r
  rw [hmem]
  by_cases h0 : 0 ∈ M
  · simp [m, h0, horder h0]
  · by_cases hq : second d ∈ M <;> simp [m, h0, hq]

/-- Fourteen pure masks determine a sector after a transverse cube action.
When exactly one exceptional mask is mixed, the empty mask is sent to zero. -/
theorem normalize_supports (R B : Finset Mask) (hcard : (R ∆ B).card = 14) :
    ∃ (s : Sector) (red : Finset Mask) (E : Mask ≃ Mask) (π : Equiv.Perm (Fin 4)),
      red ⊆ pure s ∧
      (∀ r i, E (maskFlip r i) = maskFlip (E r) (π i)) ∧
      R.map E.toEmbedding = redSupport s red ∧ B.map E.toEmbedding = blueSupport s red := by
  have hex : (univ \ (R ∆ B)).card = 2 := by
    simp [card_sdiff_of_subset (subset_univ _), hcard]
  obtain ⟨p, q, hne, hpq⟩ := card_eq_two.mp hex
  obtain ⟨p, q, hne, hpq, horder⟩ :
      ∃ p q : Mask, p ≠ q ∧ univ \ (R ∆ B) = {p, q} ∧ (p ∈ R ∩ B → q ∈ R ∩ B) := by
    by_cases h : p ∈ R ∩ B → q ∈ R ∩ B
    · exact ⟨p, q, hne, hpq, h⟩
    · exact ⟨q, p, hne.symm, hpq.trans (pair_comm p q), fun hq => (h fun _ => hq).elim⟩
  obtain ⟨d, E, π, hp, hq, hflip⟩ := normalize_pair hne
  let R' := R.map E.toEmbedding
  let B' := B.map E.toEmbedding
  have hP : R' ∆ B' = univ \ {0, second d} := by
    have h : R ∆ B = univ \ {p, q} := by
      rw [← hpq, Finset.sdiff_sdiff_eq_self (subset_univ _)]
    simpa only [Finset.symmDiff_def, map_union, Finset.map_sdiff, map_univ_equiv, map_insert,
      map_singleton, Equiv.toEmbedding_apply, hp, hq, R', B'] using
      congrArg (fun S : Finset Mask => S.map E.toEmbedding) h
  have hsub : R' ∩ B' ⊆ ({0, second d} : Finset Mask) := by
    intro r hr
    simp only [mem_inter] at hr
    have hnot : r ∈ univ \ (R' ∆ B') := by simp [mem_symmDiff, hr.1, hr.2]
    rwa [hP, Finset.sdiff_sdiff_eq_self (subset_univ _)] at hnot
  have horder' : 0 ∈ R' ∩ B' → second d ∈ R' ∩ B' := by
    simpa only [R', B', ← map_inter, ← hp, ← hq, mem_map_equiv, Equiv.symm_apply_apply]
      using horder
  obtain ⟨s, hpure, hmixed⟩ := sector_of_mixed d hsub horder'
  have hpure' : R' ∆ B' = pure s := hP.trans hpure.symm
  refine ⟨s, R' \ B', E, π, ?_, hflip, ?_, ?_⟩
  · rw [← hpure']
    exact symmDiff_subset_sdiff
  · rw [redSupport, hmixed, sdiff_union_inter]
  · have hblue : pure s \ (R' \ B') = B' \ R' := by
      rw [← hpure']
      ext r
      simp only [mem_sdiff, mem_symmDiff]
      tauto
    rw [blueSupport, hblue, hmixed, inter_comm R' B', sdiff_union_inter]

#print axioms normalize_supports

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureOrbitCover
