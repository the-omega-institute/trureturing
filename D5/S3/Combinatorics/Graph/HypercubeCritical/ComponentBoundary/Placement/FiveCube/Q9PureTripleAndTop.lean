/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9PureTripleAndTop
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local cubic parity equations exclude this transverse fibre layout. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarCompletion

/-! Exclusion of a normalized monochromatic pure pair. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.CubeStarParity

open Finset
open scoped symmDiff BigOperators
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions flip_injective mem_directions)
open private Mask next rowDegree rowDegree_eq row_odd_excludes_singleton row_opposite_xor
  oddBank from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarRows
open private oddBank_star_card three_full_banks_eq completion_three_avoids_full_star from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticStarCompletion

open Classical in
private theorem three_star_completion_xor_full_card_ge_four
    (c r : Q 5) (I : Finset (Fin 5)) (hI : I.card = 3) :
    4 ≤ (oddBank (I.image (flip c)) ∆ univ.image (flip r)).card := by
  let A := oddBank (I.image (flip c))
  let F := univ.image (flip r)
  have hA : A.card = 7 := by
    change (oddBank (I.image (flip c))).card = 7
    rw [oddBank_star_card, hI]
  have hF : F.card = 5 := by
    change (univ.image (flip r)).card = 5
    rw [card_image_of_injective _ (flip_injective r), card_univ, Fintype.card_fin]
  have hpos : 0 < (F \ A).card := by
    obtain ⟨x, hxF, hxA⟩ := not_subset.mp (completion_three_avoids_full_star c r I hI)
    exact card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxF, hxA⟩⟩
  have hFa := card_sdiff_add_card_eq_card (inter_subset_left : F ∩ A ⊆ F)
  have hAf := card_sdiff_add_card_eq_card (inter_subset_left : A ∩ F ⊆ A)
  rw [sdiff_inter_self_left] at hFa hAf
  rw [inter_comm A F] at hAf
  have hdis : Disjoint (A \ F) (F \ A) := by
    exact disjoint_left.mpr fun _ ha hf => (mem_sdiff.mp ha).2 (mem_sdiff.mp hf).1
  change 4 ≤ (A ∆ F).card
  change 4 ≤ ((A \ F) ∪ (F \ A)).card
  rw [card_union_of_disjoint hdis]
  omega

open Classical in
/-- In the triple-and-top pure layout, the three banks just below the top are
equal full stars. The opposite top and the six weight-two rows already need
at least thirty-eight vertices. -/
theorem no_triple_and_top_shape
    (B R : Mask → Finset (Q 5))
    (hPure : ∀ p ∈ ({0,1,2,4,7,8,15} : Finset Mask), B p = ∅)
    (hParity : ∀ p u, u ∈ R p ↔ Odd (rowDegree B p u))
    (hReg : ∀ p u, u ∈ R p → rowDegree B p u = 3)
    (hThree : ∀ p ∈ ({3,5,6,9,10,12} : Finset Mask),
      ∃ (c : Q 5) (I : Finset (Fin 5)), I.card = 3 ∧ B p = I.image (flip c))
    (hFull : ∀ p ∈ ({11,13,14} : Finset Mask), ∃ r : Q 5, B p = univ.image (flip r))
    (hCommon : ∀ c r : Q 5, c ≠ r →
      ((univ.image (flip c)) ∩ (univ.image (flip r))).card ≤ 2)
    (hSum : (∑ p : Mask, (R p).card) = 33) : False := by
  let A := B 11
  let C := B 13
  let F := B 14
  have hn := row_odd_excludes_singleton B R hParity hReg 15
  have hp7 := hPure 7 (by decide)
  have hp15 := hPure 15 (by decide)
  have hNo (u : Q 5) :
      ((if u ∈ F then 1 else 0) + (if u ∈ C then 1 else 0) +
        (if u ∈ A then 1 else 0)) ≠ 1 := by
    have h := hn u
    rw [rowDegree_eq] at h
    change (directions (B 15) u).card +
      ((if u ∈ F then 1 else 0) + (if u ∈ C then 1 else 0) +
        (if u ∈ A then 1 else 0) + (if u ∈ B 7 then 1 else 0)) ≠ 1 at h
    rw [hp7, hp15] at h
    simpa [directions] using h
  have hFcover : F ⊆ C ∪ A := by
    intro u hu
    by_contra hnmem
    have hC : u ∉ C := fun hm => hnmem (mem_union_left _ hm)
    have hA : u ∉ A := fun hm => hnmem (mem_union_right _ hm)
    exact hNo u (by simp [hu,hC,hA])
  have hCcover : C ⊆ F ∪ A := by
    intro u hu
    by_contra hnmem
    have hF : u ∉ F := fun hm => hnmem (mem_union_left _ hm)
    have hA : u ∉ A := fun hm => hnmem (mem_union_right _ hm)
    exact hNo u (by simp [hu,hF,hA])
  have hAcover : A ⊆ F ∪ C := by
    intro u hu
    by_contra hnmem
    have hF : u ∉ F := fun hm => hnmem (mem_union_left _ hm)
    have hC : u ∉ C := fun hm => hnmem (mem_union_right _ hm)
    exact hNo u (by simp [hu,hF,hC])
  have hCard (p : Mask) (hp : p ∈ ({11,13,14} : Finset Mask)) : (B p).card = 5 := by
    obtain ⟨r, hr⟩ := hFull p hp
    rw [hr, card_image_of_injective _ (flip_injective r), card_univ, Fintype.card_fin]
  have hInter (p q : Mask) (hp : p ∈ ({11,13,14} : Finset Mask))
      (hq : q ∈ ({11,13,14} : Finset Mask)) (hne : B p ≠ B q) :
      (B p ∩ B q).card ≤ 2 := by
    obtain ⟨r,hr⟩ := hFull p hp
    obtain ⟨s,hs⟩ := hFull q hq
    rw [hr,hs]
    exact hCommon r s (fun h => hne (hr.trans (h ▸ hs.symm)))
  obtain ⟨hFC, hCA⟩ := three_full_banks_eq F C A
    (hCard 14 (by decide)) (hCard 13 (by decide)) (hCard 11 (by decide))
    hFcover hCcover hAcover
    (hInter 14 13 (by decide) (by decide)) (hInter 14 11 (by decide) (by decide))
    (hInter 13 11 (by decide) (by decide))
  have hPairs : B 11 = F ∧ B 13 = F := ⟨(hFC.trans hCA).symm, hFC.symm⟩
  have hOddEmpty : oddBank (∅ : Finset (Q 5)) = ∅ := by
    ext u
    simp [oddBank, directions]
  have h15 : R 15 = F := by
    have h := row_opposite_xor B R hParity 15
    change R 15 = oddBank (B 15) ∆ (F ∆ C ∆ A ∆ B 7) at h
    rw [hp7, hp15, hOddEmpty, hFC, hCA, symmDiff_self] at h
    simpa [symmDiff, hFC, hCA] using h
  have hOcc (p : Mask) (hp : p ∈ ({3,5,6} : Finset Mask)) :
      4 ≤ (R p).card := by
    obtain ⟨c,I,hI,hB⟩ := hThree p (by
      rcases mem_insert.mp hp with rfl | hp
      · decide
      rcases mem_insert.mp hp with rfl | hp
      · decide
      obtain rfl := mem_singleton.mp hp
      decide)
    obtain ⟨r,hr⟩ := hFull 14 (by decide)
    have h := row_opposite_xor B R hParity p
    have hsub : R p = oddBank (B p) ∆ F := by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · change R 3 = oddBank (B 3) ∆ (B 2 ∆ B 1 ∆ B 7 ∆ B 11) at h
        rw [hPure 2 (by decide), hPure 1 (by decide), hp7, hPairs.1] at h
        simpa [symmDiff] using h
      · change R 5 = oddBank (B 5) ∆ (B 4 ∆ B 7 ∆ B 1 ∆ B 13) at h
        rw [hPure 4 (by decide), hp7, hPure 1 (by decide), hPairs.2] at h
        simpa [symmDiff] using h
      · change R 6 = oddBank (B 6) ∆ (B 7 ∆ B 4 ∆ B 2 ∆ F) at h
        rw [hp7, hPure 4 (by decide), hPure 2 (by decide)] at h
        simpa [symmDiff] using h
    rw [hsub, hB, show F = univ.image (flip r) from hr]
    exact three_star_completion_xor_full_card_ge_four c r I hI
  have hNon (p : Mask) (hp : p ∈ ({9,10,12} : Finset Mask)) :
      (R p).card = 7 := by
    obtain ⟨c,I,hI,hB⟩ := hThree p (by
      rcases mem_insert.mp hp with rfl | hp
      · decide
      rcases mem_insert.mp hp with rfl | hp
      · decide
      obtain rfl := mem_singleton.mp hp
      decide)
    have h := row_opposite_xor B R hParity p
    have hsub : R p = oddBank (B p) := by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · change R 9 = oddBank (B 9) ∆ (B 8 ∆ B 11 ∆ B 13 ∆ B 1) at h
        rw [hPure 8 (by decide), hPure 1 (by decide), hPairs.1, hPairs.2] at h
        simpa [symmDiff] using h
      · change R 10 = oddBank (B 10) ∆ (B 11 ∆ B 8 ∆ F ∆ B 2) at h
        rw [hPure 8 (by decide), hPure 2 (by decide), hPairs.1] at h
        simpa [symmDiff] using h
      · change R 12 = oddBank (B 12) ∆ (B 13 ∆ F ∆ B 8 ∆ B 4) at h
        rw [hPure 8 (by decide), hPure 4 (by decide), hPairs.2] at h
        simpa [symmDiff] using h
    rw [hsub, hB, oddBank_star_card, hI]
  have h15c : (R 15).card = 5 := h15 ▸ hCard 14 (by decide)
  have h3 := hOcc 3 (by decide)
  have h5 := hOcc 5 (by decide)
  have h6 := hOcc 6 (by decide)
  have h9 := hNon 9 (by decide)
  have h10 := hNon 10 (by decide)
  have h12 := hNon 12 (by decide)
  let T : Finset Mask := {3,5,6,9,10,12,15}
  have htotal : (∑ p ∈ T, (R p).card) ≤ 33 := hSum ▸
    sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => Nat.zero_le _)
  have hT : (∑ p ∈ T, (R p).card) =
      (R 3).card + (R 5).card + (R 6).card + (R 9).card + (R 10).card +
        (R 12).card + (R 15).card := by
    unfold T
    rw [sum_insert (by decide : (3 : Mask) ∉ ({5,6,9,10,12,15} : Finset Mask)),
        sum_insert (by decide : (5 : Mask) ∉ ({6,9,10,12,15} : Finset Mask)),
        sum_insert (by decide : (6 : Mask) ∉ ({9,10,12,15} : Finset Mask)),
        sum_insert (by decide : (9 : Mask) ∉ ({10,12,15} : Finset Mask)),
        sum_insert (by decide : (10 : Mask) ∉ ({12,15} : Finset Mask)),
        sum_pair (by decide : (12 : Mask) ≠ 15)]
    ac_rfl
  rw [hT] at htotal
  omega


end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.CubeStarParity
