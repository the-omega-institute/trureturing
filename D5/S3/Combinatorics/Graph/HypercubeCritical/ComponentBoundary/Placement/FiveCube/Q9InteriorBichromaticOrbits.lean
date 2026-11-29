/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9InteriorBichromaticOrbits
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A pure closed star leaves five bichromatic arrangement types outside it. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

/-! The closed transverse star fixes one pure colour. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InteriorBichromaticOrbits

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open Q9MonochromaticProfiles (Mask maskFlip representatives cubeMask normalizeAt)
local notation "closedStar" => Q9MonochromaticProfiles.star
local notation "purePatterns" => Q9MonochromaticProfiles.pure
open private orbit_cover relabel relabel_star relabel_flip relabel_zero star_eq translation encode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles

open private translate translate_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.Translation.HuangTranslationObstruction

/-- The six labelled layouts after placing the interior at zero and reducing
the unordered extra pair. The middle two singleton choices are exchanged by
swapping axes three and four. -/
def labelledLayouts : Finset (Finset Mask × Finset Mask) :=
  {(insert 3 closedStar, {13}), (insert 3 closedStar, {15}),
   (insert 7 closedStar, {11}), (insert 11 closedStar, {7}),
   (closedStar, {7, 11}), (closedStar, {7, 15})}

private def noOppositeEdge (C D : Finset Mask) : Prop :=
  ∀ p ∈ C, ∀ i : Fin 4, maskFlip p i ∉ D

private instance (C D : Finset Mask) : Decidable (noOppositeEdge C D) := by
  unfold noOppositeEdge
  infer_instance

private theorem nonempty_subset_pair {a b : Mask} {T : Finset Mask}
    (h : T ⊆ {a, b}) (hne : T.Nonempty) : T = {a} ∨ T = {b} ∨ T = {a, b} := by
  have hmem (x : Mask) (hx : x ∈ T) : x = a ∨ x = b := by
    simpa only [mem_insert, mem_singleton] using h hx
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
  · right; right
    exact subset_antisymm h (insert_subset ha (singleton_subset_iff.mpr hb))
  · left
    refine subset_antisymm (fun x hx => ?_) (singleton_subset_iff.mpr ha)
    exact mem_singleton.mpr ((hmem x hx).resolve_right (fun he => hb (he ▸ hx)))
  · right; left
    refine subset_antisymm (fun x hx => ?_) (singleton_subset_iff.mpr hb)
    exact mem_singleton.mpr ((hmem x hx).resolve_left (fun he => ha (he ▸ hx)))
  · obtain ⟨x, hx⟩ := hne
    exact ((hmem x hx).elim (fun he => ha (he ▸ hx)) (fun he => hb (he ▸ hx))).elim

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
-- Only the two patterns outside the closed star have a colour choice.
private theorem labelled_options {a b : Mask} (h : (a, b) ∈ representatives)
    (T : Finset Mask) (hT : T ∈ ({a, b} : Finset Mask).powerset) (hne : T.Nonempty) :
    noOppositeEdge (purePatterns a b \ T) T →
      (purePatterns a b \ T, T) ∈ labelledLayouts := by
  obtain rfl | rfl | rfl := nonempty_subset_pair (mem_powerset.mp hT) hne <;>
    simp only [representatives, mem_insert, mem_singleton, Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

open Classical in
/-- Having a pure interior reduces the coloured configuration to the
finite colourings of the two extra patterns. -/
theorem covered (C D : Finset Mask) (hstar : closedStar ⊆ C) (hdis : Disjoint C D)
    (hsize : C.card + D.card = 7) (hD : D.Nonempty)
    (hsep : noOppositeEdge C D) :
    ∃ σ : Equiv.Perm (Fin 4),
      (C.map (relabel σ).toEmbedding, D.map (relabel σ).toEmbedding) ∈ labelledLayouts := by
  have hstarU : closedStar ⊆ C ∪ D := hstar.trans subset_union_left
  have hstarc : (closedStar).card = 5 := by decide
  have htwo : ((C ∪ D) \ closedStar).card = 2 := by
    rw [card_sdiff_of_subset hstarU, card_union_of_disjoint hdis, hsize, hstarc]
  obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp htwo
  have ha : a ∉ closedStar := (mem_sdiff.mp (hpair ▸ mem_insert_self a {b})).2
  have hb : b ∉ closedStar := (mem_sdiff.mp (hpair ▸ mem_insert_of_mem
    (mem_singleton_self b))).2
  have hU : C ∪ D = purePatterns a b := by
    rw [← sdiff_union_of_subset hstarU, hpair]
    ext q
    simp [Q9MonochromaticProfiles.pure]
  obtain ⟨σ, hrep | hrep⟩ := orbit_cover a b ha hb hab
  all_goals
    let e := (relabel σ).toEmbedding
    let S := C.map e
    let T := D.map e
    have hshape : S ∪ T = purePatterns (relabel σ a) (relabel σ b) := by
      change C.map e ∪ D.map e = _
      rw [← map_union, hU]
      simp only [Q9MonochromaticProfiles.pure, map_insert]
      rw [show (closedStar).map e = closedStar from relabel_star σ]
      rfl
    have hsStar : closedStar ⊆ S := by
      rw [← relabel_star σ]
      exact map_subset_map.mpr hstar
    have hST : Disjoint S T := (Finset.disjoint_map e).mpr hdis
    have hT : T.Nonempty := hD.map
    have hvalid : noOppositeEdge S T := by
      intro q hq i hu
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hq
      obtain ⟨y, hy, he⟩ := mem_map.mp hu
      have hy' : y = maskFlip x (σ.symm i) := by
        apply (relabel σ).injective
        rw [relabel_flip, σ.apply_symm_apply]
        exact he
      exact hsep x hx (σ.symm i) (hy' ▸ hy)
    have hS : S = (S ∪ T) \ T := by
      ext x
      constructor
      · intro hx
        exact mem_sdiff.mpr ⟨mem_union_left _ hx, fun ht => disjoint_left.mp hST hx ht⟩
      · intro hx
        exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_right (mem_sdiff.mp hx).2
    have hMem : T ⊆ ({relabel σ a, relabel σ b} : Finset Mask) := by
      intro q hq
      have hq' : q ∈ purePatterns (relabel σ a) (relabel σ b) :=
        hshape ▸ mem_union_right S hq
      have hn : q ∉ closedStar := fun h => disjoint_left.mp hST (hsStar h) hq
      simp only [Q9MonochromaticProfiles.pure, mem_insert, hn, or_false] at hq'
      simpa only [mem_insert, mem_singleton] using hq'
    refine ⟨σ, ?_⟩
    change (S, T) ∈ _
    rw [hS, hshape]
    rw [hS, hshape] at hvalid
  · exact labelled_options hrep T (mem_powerset.mpr hMem) hT hvalid
  · rw [show purePatterns (relabel σ a) (relabel σ b) = purePatterns (relabel σ b) (relabel σ a) by
      simp only [Q9MonochromaticProfiles.pure, insert_comm]] at hvalid ⊢
    apply labelled_options hrep T _ hT hvalid
    apply mem_powerset.mpr
    simpa only [pair_comm] using hMem

/-- Translating the interior and permuting the axes also transports each transverse flip.
This permits the incidence counts to be reindexed by the same layout symmetry. -/
theorem covered_from_interior (C D : Finset (Q 4)) (z : Q 4)
    (hz : z ∈ C) (hn : ∀ i, BalancedCriticalSpectrum.flip z i ∈ C) (hdis : Disjoint C D)
    (hsize : C.card + D.card = 7) (hD : D.Nonempty)
    (hsep : ∀ p ∈ C, ∀ i : Fin 4, BalancedCriticalSpectrum.flip p i ∉ D) :
    ∃ σ : Equiv.Perm (Fin 4),
      let E := normalizeAt z σ
      (C.map E.toEmbedding, D.map E.toEmbedding) ∈ labelledLayouts ∧ E z = 0 ∧
        ∀ p i, E (BalancedCriticalSpectrum.flip p i) = maskFlip (E p) (σ i) := by
  let e₀ := (translation z).trans cubeMask.symm
  have he₀ (p : Q 4) (i : Fin 4) : e₀ (BalancedCriticalSpectrum.flip p i) = maskFlip (e₀ p) i := by
    change cubeMask.symm (translate z (BalancedCriticalSpectrum.flip p i)) = _
    rw [translate_flip, encode_flip]
    rfl
  have hz₀ : e₀ z = 0 := by
    apply cubeMask.injective
    change cubeMask (cubeMask.symm (translate z z)) = cubeMask 0
    rw [Equiv.apply_symm_apply]
    funext i
    change Bool.xor (z i) (z i) = (0 : ℕ).testBit i.val
    cases z i <;> simp
  let S := C.map e₀.toEmbedding
  let T := D.map e₀.toEmbedding
  have hstar : closedStar ⊆ S := by
    rw [star_eq]
    apply insert_subset
    · exact hz₀ ▸ mem_map_of_mem _ hz
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      have hi := mem_map_of_mem e₀.toEmbedding (hn i)
      change e₀ (BalancedCriticalSpectrum.flip z i) ∈ S at hi
      rwa [he₀, hz₀] at hi
  have hST : Disjoint S T := (Finset.disjoint_map _).2 hdis
  have hsizeST : S.card + T.card = 7 := by simpa only [S, T, card_map] using hsize
  have hsepST : noOppositeEdge S T := by
    intro p hp i hi
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
    change maskFlip (e₀ x) i ∈ T at hi
    rw [← he₀] at hi
    obtain ⟨y, hy, he⟩ := mem_map.mp hi
    exact hsep x hx i (e₀.injective he ▸ hy)
  obtain ⟨σ, hσ⟩ := covered S T hstar hST hsizeST hD.map hsepST
  refine ⟨σ, ?_, ?_, ?_⟩
  · change (C.map (e₀.toEmbedding.trans (relabel σ).toEmbedding),
        D.map (e₀.toEmbedding.trans (relabel σ).toEmbedding)) ∈ labelledLayouts
    simpa only [S, T, map_map] using hσ
  · change relabel σ (e₀ z) = 0
    rw [hz₀, relabel_zero]
  · intro p i
    change relabel σ (e₀ (BalancedCriticalSpectrum.flip p i)) = _
    rw [he₀, relabel_flip]
    rfl

set_option maxHeartbeats 2200000 in
/-- The three two-step paths fit inside the deficit budget only if the star
has weighted deficit at most nine. The path lists may repeat an outside vertex. -/
theorem star_deficit_le_nine {C D : Finset Mask} (h : (C, D) ∈ labelledLayouts)
    (d : Mask → ℕ) (htotal : (∑ p : Mask, d p) = 6)
    (hpath : ∀ (m : Mask) (i j : Fin 4), maskFlip m i ∈ C → maskFlip m j ∈ D →
      m ∉ C ∪ D → 3 ≤ d (maskFlip m i) + d m + d (maskFlip m j)) :
    3 * d 0 + 2 * (d 1 + d 2 + d 4 + d 8) ≤ 9 := by
  have hs : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7 +
      d 8 + d 9 + d 10 + d 11 + d 12 + d 13 + d 14 + d 15 = 6 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at htotal
    simpa only [add_assoc] using! htotal
  simp only [labelledLayouts, mem_insert, mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : 3 ≤ d 1 + d 5 + d 13 := hpath 5 2 3 (by decide) (by decide) (by decide)
    have h2 : 3 ≤ d 4 + d 12 + d 13 := hpath 12 3 0 (by decide) (by decide) (by decide)
    have h3 : 3 ≤ d 8 + d 9 + d 13 := hpath 9 0 2 (by decide) (by decide) (by decide)
    omega
  · have h1 : 3 ≤ d 3 + d 7 + d 15 := hpath 7 2 3 (by decide) (by decide) (by decide)
    omega
  · have h1 : 3 ≤ d 1 + d 3 + d 11 := hpath 3 1 3 (by decide) (by decide) (by decide)
    have h2 : 3 ≤ d 2 + d 10 + d 11 := hpath 10 3 0 (by decide) (by decide) (by decide)
    have h3 : 3 ≤ d 8 + d 9 + d 11 := hpath 9 0 1 (by decide) (by decide) (by decide)
    omega
  all_goals
    have h1 : 3 ≤ d 1 + d 3 + d 7 := hpath 3 1 2 (by decide) (by decide) (by decide)
    have h2 : 3 ≤ d 2 + d 6 + d 7 := hpath 6 2 0 (by decide) (by decide) (by decide)
    have h3 : 3 ≤ d 4 + d 5 + d 7 := hpath 5 0 1 (by decide) (by decide) (by decide)
    omega

/-- Centre incidence and the receiver bound from each of the four leaves give
the reverse deficit inequality. -/
theorem ten_le_star_deficit (d : Mask → ℕ) (receive : Fin 4 → ℕ)
    (hcenter : 27 ≤ (∑ i : Fin 4, receive i) + 6 * d 0)
    (hleaf : ∀ i, receive i ≤ 2 + 4 * d (maskFlip 0 i)) :
    10 ≤ 3 * d 0 + 2 * (d 1 + d 2 + d 4 + d 8) := by
  have h0 : receive 0 ≤ 2 + 4 * d 1 := hleaf 0
  have h1 : receive 1 ≤ 2 + 4 * d 2 := hleaf 1
  have h2 : receive 2 ≤ 2 + 4 * d 4 := hleaf 2
  have h3 : receive 3 ≤ 2 + 4 * d 8 := hleaf 3
  rw [Fin.sum_univ_four] at hcenter
  omega

/-- Three short opposite-colour paths and the central cubic incidence bound
are incompatible in every bichromatic seven-pure layout with an interior. -/
theorem interior_contradiction (C D : Finset (Q 4)) (z : Q 4)
    (hz : z ∈ C) (hn : ∀ i, BalancedCriticalSpectrum.flip z i ∈ C) (hdis : Disjoint C D)
    (hsize : C.card + D.card = 7) (hD : D.Nonempty)
    (hsep : ∀ p ∈ C, ∀ i : Fin 4, BalancedCriticalSpectrum.flip p i ∉ D)
    (d : Q 4 → ℕ) (receive : Fin 4 → ℕ) (htotal : (∑ p : Q 4, d p) = 6)
    (hpath : ∀ (m : Q 4) (i j : Fin 4), BalancedCriticalSpectrum.flip m i ∈ C → BalancedCriticalSpectrum.flip m j ∈ D →
      m ∉ C ∪ D → 3 ≤ d (BalancedCriticalSpectrum.flip m i) + d m + d (BalancedCriticalSpectrum.flip m j))
    (hcenter : 27 ≤ (∑ i : Fin 4, receive i) + 6 * d z)
    (hleaf : ∀ i, receive i ≤ 2 + 4 * d (BalancedCriticalSpectrum.flip z i)) : False := by
  obtain ⟨σ, hl, hz₀, he⟩ := covered_from_interior C D z hz hn hdis hsize hD hsep
  let E := normalizeAt z σ
  let defect : Mask → ℕ := d ∘ E.symm
  have htransport (m : Mask) (i : Fin 4) :
      E.symm (maskFlip m i) = BalancedCriticalSpectrum.flip (E.symm m) (σ.symm i) := by
    apply E.injective
    rw [E.apply_symm_apply, he, E.apply_symm_apply, σ.apply_symm_apply]
  have hcenterMask : E.symm 0 = z := by rw [← hz₀, E.symm_apply_apply]
  have ht : (∑ p : Mask, defect p) = 6 := by
    have hsum : (∑ p : Mask, defect p) = ∑ q : Q 4, d q :=
      Fintype.sum_equiv E.symm defect d (fun _ => rfl)
    exact hsum.trans htotal
  have hsmall := star_deficit_le_nine hl defect ht (by
    intro m i j hi hj hm
    have hi' := mem_map_equiv.mp hi
    have hj' := mem_map_equiv.mp hj
    rw [htransport] at hi' hj'
    have hm' : E.symm m ∉ C ∪ D := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hm (mem_union_left _ (mem_map_equiv.mpr h))
      · exact hm (mem_union_right _ (mem_map_equiv.mpr h))
    simpa only [defect, Function.comp_apply, htransport] using
      hpath (E.symm m) (σ.symm i) (σ.symm j) hi' hj' hm')
  have hsum : (∑ i : Fin 4, receive (σ.symm i)) = ∑ i : Fin 4, receive i :=
    Fintype.sum_equiv σ.symm _ receive (fun _ => rfl)
  have hbig := ten_le_star_deficit defect (receive ∘ σ.symm)
    (by simpa only [Function.comp_apply, hsum, defect, hcenterMask] using hcenter)
    (by
      intro i
      simpa only [Function.comp_apply, defect, htransport, hcenterMask] using hleaf (σ.symm i))
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InteriorBichromaticOrbits
