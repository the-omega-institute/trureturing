/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9SevenPureEmptyExclusion
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Closed stars in the transverse cube reduce the supply of an empty fibre. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.Translation.HuangTranslationObstruction

/-! The one-empty branch of the seven-pure-fibre exclusion, from the
weighted edge budget and the transported endpoint supply bounds. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureEmptyExclusion

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open private closedPattern from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private two_closed_patterns_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity
open private translate translate_translate translate_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.Translation.HuangTranslationObstruction

local notation "flip" => BalancedCriticalSpectrum.flip

private def zeroPattern : Q 4 := fun _ => false

private theorem image_closedPattern (a p : Q 4) :
    (closedPattern p).image (translate a) = closedPattern (translate a p) := by
  simp only [closedPattern, image_insert, image_image, Function.comp_def, translate_flip]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem normalized_two_stars :
    ∀ q : Q 4, (closedPattern zeroPattern ∪ closedPattern q).card = 8 →
      (hammingDist zeroPattern q = 1 ∨ hammingDist zeroPattern q = 2) ∧
      ∀ z : Q 4, z ∈ closedPattern zeroPattern ∪ closedPattern q →
        z ≠ zeroPattern → z ≠ q →
        2 ≤ (univ.filter fun i : Fin 4 =>
          flip z i ∉ closedPattern zeroPattern ∪ closedPattern q).card := by decide

/-- Two distinct closed flip stars in an eight-element set exhaust that set.
Their centres have distance one or two and every other site in the set
has at least two flip neighbours outside it. -/
theorem closed_star_rigidity {N : Finset (Q 4)} {p q : Q 4}
    (hN : N.card = 8) (hpq : p ≠ q)
    (hp : closedPattern p ⊆ N) (hq : closedPattern q ⊆ N) :
    closedPattern p ∪ closedPattern q = N ∧
    (hammingDist p q = 1 ∨ hammingDist p q = 2) ∧
    ∀ z ∈ N, z ≠ p → z ≠ q →
      2 ≤ (univ.filter fun i : Fin 4 => flip z i ∉ N).card := by
  have hU : closedPattern p ∪ closedPattern q = N := by
    apply eq_of_subset_of_card_le (union_subset hp hq)
    rw [hN]
    exact two_closed_patterns_card p q hpq
  have hzero : translate p p = zeroPattern := by
    funext i
    cases hi : p i <;> simp [translate, zeroPattern, hi]
  have hinj : Function.Injective (translate p) :=
    (show Function.Involutive (translate p) from translate_translate p).injective
  have himage : N.image (translate p) = closedPattern zeroPattern ∪
      closedPattern (translate p q) := by
    rw [← hU, image_union, image_closedPattern, image_closedPattern, hzero]
  have hnormCard : (closedPattern zeroPattern ∪ closedPattern (translate p q)).card = 8 := by
    rw [← himage, card_image_of_injective _ hinj, hN]
  have hnorm := normalized_two_stars (translate p q) hnormCard
  have hdist : hammingDist (translate p p) (translate p q) = hammingDist p q := by
    unfold hammingDist
    apply congrArg (fun S : Finset (Fin 4) => S.card)
    apply filter_congr
    intro i _
    cases hpi : p i <;> cases hqi : q i <;> simp [translate, hpi, hqi]
  rw [hzero] at hdist
  refine ⟨hU, ?_, ?_⟩
  · simpa only [hdist] using hnorm.1
  · intro z hz hzp hzq
    have hzImage : translate p z ∈ closedPattern zeroPattern ∪ closedPattern (translate p q) := by
      rw [← himage]
      exact mem_image_of_mem _ hz
    have haway := hnorm.2 (translate p z) hzImage
      (fun h => hzp (hinj (h.trans hzero.symm))) (fun h => hzq (hinj h))
    rw [← himage] at haway
    have hfilter : (univ.filter fun i : Fin 4 =>
        flip (translate p z) i ∉ N.image (translate p)) =
        (univ.filter fun i : Fin 4 => flip z i ∉ N) := by
      apply filter_congr
      intro i _
      rw [← translate_flip]
      constructor
      · exact fun h hi => h (mem_image_of_mem _ hi)
      · intro h hi
        obtain ⟨y, hy, he⟩ := mem_image.mp hi
        exact h (hinj he ▸ hy)
    rwa [hfilter] at haway

private theorem sum_supply_of_single_empty {α : Type*} [DecidableEq α] [Fintype α]
    (P M : Finset α) (supply : α → ℕ) (hdis : Disjoint P M) {z : α}
    (hz : univ \ (P ∪ M) = {z}) :
    (∑ p : α, supply p) = (∑ p ∈ P, supply p) + (∑ p ∈ M, supply p) + supply z := by
  have hdisEmpty : Disjoint (P ∪ M) (univ \ (P ∪ M)) := disjoint_sdiff
  have hspace : (P ∪ M) ∪ (univ \ (P ∪ M)) = univ :=
    union_sdiff_of_subset (subset_univ _)
  rw [← hspace, sum_union hdisEmpty, sum_union hdis, hz, sum_singleton]

/-- Under the transported endpoint caps, seven pure fibres force nine mixed
fibres. The signed five-cube bound `t ≤ h + 1` gives the gross pure cap by
summing `3 * (h + 1)` over seven pure fibres with `31 - d` holes. The mixed
count and weighted edge budget come from `seven_pure_fibre_capacity`. -/
theorem nine_mixed_of_seven_pure (P M : Finset (Q 4)) (supply : Q 4 → ℕ)
    (d loss a : ℕ) (hP : P.card = 7) (hdis : Disjoint P M) (hM : 8 ≤ M.card)
    (hweighted : M.card = 8 →
      let I := P.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M)
      I.card ≤ 2 ∧ 5 * d + loss + 21 * a ≤ 18 + 7 * I.card)
    (hdemand : M.card = 8 → 243 + 3 * d ≤ ∑ p : Q 4, supply p)
    (hpure : M.card = 8 → (∑ p ∈ P, supply p) + 3 * d ≤ 114)
    (hmixed : M.card = 8 → (∑ p ∈ M, supply p) ≤ 48 + 12 * d + 12 * a)
    (hempty : ∀ z : Q 4, univ \ (P ∪ M) = {z} →
      supply z ≤ 48 ∧
        (2 ≤ (univ.filter fun i : Fin 4 => flip z i ∈ M).card → supply z ≤ 32)) :
    M.card = 9 := by
  have hQ : (univ : Finset (Q 4)).card = 16 := by decide
  have htotal : (univ \ (P ∪ M)).card + (P.card + M.card) = 16 := by
    rw [← card_union_of_disjoint hdis, card_sdiff_add_card_eq_card (subset_univ _), hQ]
  suffices hne : M.card ≠ 8 by omega
  intro h8
  obtain ⟨z, hz⟩ := card_eq_one.mp (show (univ \ (P ∪ M)).card = 1 by omega)
  let I := P.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M)
  obtain ⟨hi, hw⟩ := hweighted h8
  change I.card ≤ 2 at hi
  change 5 * d + loss + 21 * a ≤ 18 + 7 * I.card at hw
  have hs := hdemand h8
  rw [sum_supply_of_single_empty P M supply hdis hz] at hs
  have hp := hpure h8
  have hm := hmixed h8
  obtain ⟨he, hsharp⟩ := hempty z hz
  have hgap : 33 ≤ 6 * d + 12 * a := by omega
  have ha : a ≤ 1 := by omega
  have ha0 : a = 0 := by
    by_contra hne
    have ha1 : a = 1 := by omega
    have hd2 : d ≤ 2 := by omega
    omega
  have hd : d = 6 := by omega
  have hI : I.card = 2 := by omega

  let N : Finset (Q 4) := univ \ M
  have hN : N.card = 8 := by
    have h : N.card + M.card = 16 :=
      (card_sdiff_add_card_eq_card (subset_univ M)).trans hQ
    omega
  have hstar (p : Q 4) (hpI : p ∈ I) : closedPattern p ⊆ N := by
    obtain ⟨hpP, hpM⟩ := mem_filter.mp hpI
    intro y hy
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact fun hm => disjoint_left.mp hdis hpP hm
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact fun hm => hpM ⟨i, hm⟩
  obtain ⟨p, q, hpI, hqI, hpq⟩ := one_lt_card_iff.mp (show 1 < I.card by omega)
  have hzEmpty : z ∈ univ \ (P ∪ M) := by simp [hz]
  have hzNot : z ∉ P ∪ M := (mem_sdiff.mp hzEmpty).2
  have hzN : z ∈ N := mem_sdiff.mpr ⟨mem_univ _, fun hm => hzNot (mem_union_right P hm)⟩
  have hzNe (r : Q 4) (hr : r ∈ I) : z ≠ r := by
    intro h
    subst r
    exact hzNot (mem_union_left M (mem_filter.mp hr).1)
  have hrigid := closed_star_rigidity hN hpq (hstar p hpI) (hstar q hqI)
  have hneighbours := hrigid.2.2 z hzN (hzNe p hpI) (hzNe q hqI)
  have hfilter : (univ.filter fun i : Fin 4 => flip z i ∉ N) =
      (univ.filter fun i : Fin 4 => flip z i ∈ M) := by
    apply filter_congr
    intro i _
    simp only [N, mem_sdiff, mem_univ, true_and, not_not]
  rw [hfilter] at hneighbours
  have he32 := hsharp hneighbours
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureEmptyExclusion
