/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9SmallTransverseNeighbourhood
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Small closed neighbourhoods constrain monochromatic pure fibres. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureEmptyExclusion

/-! Closed neighbourhood bounds for three and four transverse patterns. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SmallTransverseNeighbourhood

open Finset
open BalancedCriticalSpectrum (Q flip flip_flip)
open private closedPattern from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private translate translate_translate from
  D5.S3.Combinatorics.Graph.HypercubeCritical.Translation.HuangTranslationObstruction
open private zeroPattern image_closedPattern from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureEmptyExclusion

/-- The closed one-step neighbourhood in the transverse cube. -/
def neighbourhood (S : Finset (Q 4)) : Finset (Q 4) := S.biUnion closedPattern

private theorem mem_closedPattern_symm {p q : Q 4} (h : p ∈ closedPattern q) :
    q ∈ closedPattern p := by
  rcases mem_insert.mp h with rfl | h
  · exact mem_insert_self _ _
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact mem_insert_of_mem (mem_image.mpr ⟨i, hi, flip_flip q i⟩)

private theorem image_neighbourhood (a : Q 4) (S : Finset (Q 4)) :
    (neighbourhood S).image (translate a) = neighbourhood (S.image (translate a)) := by
  simp only [neighbourhood, image_biUnion, biUnion_image, image_closedPattern]

private theorem translation_zero (p : Q 4) : translate p p = zeroPattern := by
  funext i
  cases hp : p i <;> simp [translate, zeroPattern, hp]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem normalized_three :
    ∀ q r : Q 4, q ≠ zeroPattern → r ≠ zeroPattern → q ≠ r →
      let N := neighbourhood {zeroPattern, q, r}
      10 ≤ N.card ∧ (N.card = 10 → ∃ z : Q 4, Disjoint N (closedPattern z)) := by decide

private def fourCondition (q r s : Q 4) : Prop :=
  q ≠ zeroPattern → r ≠ zeroPattern → s ≠ zeroPattern →
  q ≠ r → q ≠ s → r ≠ s →
  let N := neighbourhood {zeroPattern, q, r, s}
  11 ≤ N.card ∧ (N.card = 11 → ∃ z : Q 4, Disjoint N (closedPattern z))

set_option synthInstance.maxSize 512 in
private instance (q r s : Q 4) : Decidable (fourCondition q r s) := by
  unfold fourCondition
  infer_instance

-- Translation fixes the first point in the sixteen-vertex cube.
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem normalized_four : ∀ q r s : Q 4, fourCondition q r s := by decide

private theorem lift_neighbourhood_bound (k : ℕ) (S : Finset (Q 4)) (p : Q 4)
    (h : k ≤ (neighbourhood (S.image (translate p))).card ∧
      ((neighbourhood (S.image (translate p))).card = k →
        ∃ z : Q 4, Disjoint (neighbourhood (S.image (translate p))) (closedPattern z))) :
    k ≤ (neighbourhood S).card ∧
      ((neighbourhood S).card = k → ∃ z : Q 4, Disjoint (neighbourhood S) (closedPattern z)) := by
  have hinv : Function.Involutive (translate p) := translate_translate p
  have hcard : (neighbourhood (S.image (translate p))).card = (neighbourhood S).card := by
    rw [← image_neighbourhood, card_image_of_injective _ hinv.injective]
  rw [hcard] at h
  refine ⟨h.1, fun hEq => ?_⟩
  obtain ⟨z, hz⟩ := h.2 hEq
  refine ⟨translate p z, disjoint_left.mpr ?_⟩
  intro x hx hstar
  have hx' := mem_image_of_mem (translate p) hx
  rw [image_neighbourhood] at hx'
  have hs' := mem_image_of_mem (translate p) hstar
  rw [image_closedPattern, hinv] at hs'
  exact disjoint_left.mp hz hx' hs'

private theorem three_neighbourhood (S : Finset (Q 4)) (hS : S.card = 3) :
    10 ≤ (neighbourhood S).card ∧
      ((neighbourhood S).card = 10 → ∃ z : Q 4, Disjoint (neighbourhood S) (closedPattern z)) := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.mp hS
  have hinj : Function.Injective (translate p) :=
    (show Function.Involutive (translate p) from translate_translate p).injective
  apply lift_neighbourhood_bound 10 _ p
  simp only [image_insert, image_singleton, translation_zero]
  exact normalized_three _ _ (by simpa only [← translation_zero p] using hinj.ne hpq.symm)
    (by simpa only [← translation_zero p] using hinj.ne hpr.symm) (hinj.ne hqr)

private theorem four_neighbourhood (S : Finset (Q 4)) (hS : S.card = 4) :
    11 ≤ (neighbourhood S).card ∧
      ((neighbourhood S).card = 11 → ∃ z : Q 4, Disjoint (neighbourhood S) (closedPattern z)) := by
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, rfl⟩ := card_eq_four.mp hS
  have hinj : Function.Injective (translate p) :=
    (show Function.Involutive (translate p) from translate_translate p).injective
  apply lift_neighbourhood_bound 11 _ p
  simp only [image_insert, image_singleton, translation_zero]
  exact normalized_four (translate p q) (translate p r) (translate p s) (by simpa only [← translation_zero p] using hinj.ne hpq.symm)
    (by simpa only [← translation_zero p] using hinj.ne hpr.symm)
    (by simpa only [← translation_zero p] using hinj.ne hps.symm)
    (hinj.ne hqr) (hinj.ne hqs) (hinj.ne hrs)

private theorem four_le_neighbourhood (S : Finset (Q 4)) (hS : 4 ≤ S.card) :
    11 ≤ (neighbourhood S).card := by
  obtain ⟨R, hRS, hR⟩ := exists_subset_card_eq hS
  exact (four_neighbourhood R hR).1.trans
    (card_le_card (biUnion_subset_biUnion_of_subset_left closedPattern hRS))

private theorem large_neighbourhood_le_twelve (S : Finset (Q 4))
    (h : (neighbourhood S).card ≤ 12) : S.card ≤ 5 := by
  classical
  let R := (univ : Finset (Q 4)) \ neighbourhood S
  have hsum : R.card + (neighbourhood S).card = 16 := by
    change ((univ : Finset (Q 4)) \ neighbourhood S).card + (neighbourhood S).card = 16
    rw [card_sdiff_add_card_eq_card (subset_univ _)]
    decide
  have hR : 4 ≤ R.card := by omega
  have hN := four_le_neighbourhood R hR
  have hdis : Disjoint S (neighbourhood R) := by
    apply disjoint_left.mpr
    intro p hp hmem
    obtain ⟨q, hq, hqp⟩ := mem_biUnion.mp hmem
    apply (mem_sdiff.mp hq).2
    exact mem_biUnion.mpr ⟨p, hp, mem_closedPattern_symm hqp⟩
  have hu : (S ∪ neighbourhood R).card ≤ 16 := by
    exact (card_le_card (subset_univ _)).trans_eq (by decide)
  rw [card_union_of_disjoint hdis] at hu
  omega

open scoped BigOperators
open Classical in
private theorem large_bank_pattern_sum_le {P M H A : Finset (Q 4)}
    (hspace : P ∪ M = univ) (hM : M.card = 9)
    (hAH : A ⊆ H)
    (hA : (P ∩ neighbourhood A).card ≤ 1)
    (hbudget : (P ∩ neighbourhood H).card + (P ∩ neighbourhood A).card ≤ 3) :
    H.card + A.card ≤ 8 := by
  have hN (S : Finset (Q 4)) :
      (neighbourhood S).card ≤ 9 + (P ∩ neighbourhood S).card := calc
    _ ≤ (M ∪ (P ∩ neighbourhood S)).card := by
      apply card_le_card
      intro q hq
      have hu : q ∈ P ∪ M := hspace ▸ mem_univ q
      rcases mem_union.mp hu with hP | hM
      · exact mem_union_right _ (mem_inter.mpr ⟨hP, hq⟩)
      · exact mem_union_left _ hM
    _ ≤ _ := by
      simpa only [hM] using card_union_le M (P ∩ neighbourhood S)
  have hH := large_neighbourhood_le_twelve H (by have := hN H; omega)
  have hle := card_le_card hAH
  by_contra! h
  have hA4 : 4 ≤ A.card := by omega
  have hNA := four_le_neighbourhood A hA4
  have := hN A
  omega

open Classical in
private theorem chosen_colour_sum_upper
    (M : Finset (Q 4)) (d : Q 4 → ℕ) (hM : M.card = 9)
    (hcap : ∀ q ∈ M, d q ≤ 5) :
    let H := M.filter (fun q => 4 ≤ d q)
    let A := M.filter (fun q => d q = 5)
    (∑ q ∈ M, d q) ≤ 27 + H.card + A.card := by
  intro H A
  calc
    _ ≤ ∑ q ∈ M, (3 + (if q ∈ H then 1 else 0) + if q ∈ A then 1 else 0) := by
      apply sum_le_sum
      intro q hq
      have hq5 := hcap q hq
      by_cases ha : d q = 5
      · have hqa : q ∈ A := mem_filter.mpr ⟨hq, ha⟩
        have hqh : q ∈ H := mem_filter.mpr ⟨hq, by omega⟩
        simp [hqa, hqh, ha]
      · by_cases hh : 4 ≤ d q
        · have hqh : q ∈ H := mem_filter.mpr ⟨hq, hh⟩
          have hqa : q ∉ A := fun h => ha (mem_filter.mp h).2
          simp only [hqa, hqh, ite_true, ite_false]
          omega
        · have hqh : q ∉ H := fun h => hh (mem_filter.mp h).2
          have hqa : q ∉ A := fun h => ha (mem_filter.mp h).2
          simp only [hqa, hqh, ite_false]
          omega
    _ = _ := by
      have hHM : H ⊆ M := filter_subset _ _
      have hAM : A ⊆ M := filter_subset _ _
      simp only [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hHM, inter_eq_right.mpr hAM,
        sum_const, Nat.nsmul_eq_mul, hM]
      omega

open Classical in
private theorem no_interior_large_bank_pattern_sum_le {P M H A : Finset (Q 4)}
    (hspace : P ∪ M = univ) (hdis : Disjoint P M) (hM : M.card = 9)
    (hAH : A ⊆ H) (hA : (P ∩ neighbourhood A).card ≤ 1)
    (hbudget : (P ∩ neighbourhood H).card + (P ∩ neighbourhood A).card ≤ 2)
    (hNoInt : ∀ p ∈ P, ∃ i : Fin 4, flip p i ∈ M) :
    H.card + A.card ≤ 5 := by
  let E (S : Finset (Q 4)) := P ∩ neighbourhood S
  have hsub (S : Finset (Q 4)) : neighbourhood S ⊆ M ∪ E S := by
    intro x hx
    have hu : x ∈ P ∪ M := hspace ▸ mem_univ x
    rcases mem_union.mp hu with h | h
    · exact mem_union_right _ (mem_inter.mpr ⟨h, hx⟩)
    · exact mem_union_left _ h
  have hdisS (S : Finset (Q 4)) : Disjoint M (E S) :=
    hdis.symm.mono_right inter_subset_left
  have hsize (S : Finset (Q 4)) : (M ∪ E S).card = 9 + (E S).card := by
    rw [card_union_of_disjoint (hdisS S), hM]
  have hN (S : Finset (Q 4)) : (neighbourhood S).card ≤ 9 + (E S).card :=
    (card_le_card (hsub S)).trans_eq (hsize S)
  have hforce (S : Finset (Q 4)) (hEq : (neighbourhood S).card = 9 + (E S).card)
      (z : Q 4) (hz : Disjoint (neighbourhood S) (closedPattern z)) : False := by
    have he : neighbourhood S = M ∪ E S :=
      eq_of_subset_of_card_le (hsub S) ((hsize S).trans hEq.symm).le
    have hzP : closedPattern z ⊆ P := by
      intro x hx
      have hu : x ∈ P ∪ M := hspace ▸ mem_univ x
      exact (mem_union.mp hu).resolve_right (fun hm =>
        disjoint_left.mp hz (he ▸ mem_union_left (E S) hm) hx)
    obtain ⟨i, hi⟩ := hNoInt z (hzP (mem_insert_self _ _))
    have hiP : flip z i ∈ P := hzP (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
    exact disjoint_left.mp hdis hiP hi
  change (E H).card + (E A).card ≤ 2 at hbudget
  change (E A).card ≤ 1 at hA
  have hH := large_neighbourhood_le_twelve H (by have := hN H; omega)
  have hAHc := card_le_card hAH
  by_contra! ht
  by_cases ha : (E A).card = 0
  · have hAc : A.card ≤ 2 := by
      by_contra! h
      obtain ⟨T, hTA, hT⟩ := exists_subset_card_eq (show 3 ≤ A.card by omega)
      have h1 := (three_neighbourhood T hT).1
      have h2 := card_le_card (biUnion_subset_biUnion_of_subset_left closedPattern hTA)
      have h3 := hN A
      change (neighbourhood T).card ≤ (neighbourhood A).card at h2
      omega
    have hH4 : 4 ≤ H.card := by omega
    obtain ⟨T, hTH, hT⟩ := exists_subset_card_eq hH4
    have hmono : neighbourhood T ⊆ neighbourhood H :=
      biUnion_subset_biUnion_of_subset_left closedPattern hTH
    have hTN := (four_neighbourhood T hT).1
    have hHC := hN H
    have hTC := card_le_card hmono
    have hTeq : (neighbourhood T).card = 11 := by omega
    have hHeq : (neighbourhood H).card = 9 + (E H).card := by omega
    have hsame := eq_of_subset_of_card_le hmono (show (neighbourhood H).card ≤
      (neighbourhood T).card by omega)
    obtain ⟨z, hz⟩ := (four_neighbourhood T hT).2 hTeq
    rw [hsame] at hz
    exact hforce H hHeq z hz
  · have hH3 : H.card ≤ 3 := by
      by_contra! h
      have h1 := four_le_neighbourhood H h
      have h2 := hN H
      omega
    have hHC : H.card = 3 := by omega
    have hmin := (three_neighbourhood H hHC).1
    have hmax := hN H
    have hEq : (neighbourhood H).card = 10 := by omega
    obtain ⟨z, hz⟩ := (three_neighbourhood H hHC).2 hEq
    exact hforce H (by omega) z hz

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SmallTransverseNeighbourhood
