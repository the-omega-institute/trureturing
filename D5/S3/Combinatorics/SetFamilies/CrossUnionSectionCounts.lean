/- GID: D5/S3/Combinatorics/SetFamilies/CrossUnionSectionCounts
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cross-union restrictions bound sums of section densities by their prefix sizes. -/

import D5.S3.Combinatorics.SetFamilies.CrossUnionPrefixSections

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct

open _root_.D5.S3.Combinatorics.SetFamilies.FourWiseDeficit (Family covering)


theorem empty_and_pair_density_sum {m n t : ℕ} {F : Family (m+n)}
    (hC : covering F) (hF : CrossOmit t (fun _ => F)) (ht : 1 ≤ t) (hm : m = t+2)
    {Q : Finset (Fin m)} (hQ : Q.card=2) :
    density (sectionAt F ∅) + density (sectionAt F Q) ≤ 1 := by
  let E := sectionAt F (∅ : Finset (Fin m))
  let D := sectionAt F Q
  have hsub : ¬ (univ : Finset (Fin m)) ⊆ Q := by
    intro h
    have hc := card_le_card h
    rw [card_univ,Fintype.card_fin,hQ] at hc
    omega
  obtain ⟨y,_,hy⟩ := not_subset.mp hsub
  obtain ⟨C,hC',hyC⟩ := hC (headEmb m n y)
  let e : Finset (Fin n) ↪ Finset (Fin n) := ⟨compl,compl_injective⟩
  have hDis : Disjoint E (D.map e) := by
    apply disjoint_left.mpr
    intro A hA hMap
    obtain ⟨B,hB,hAB⟩ := mem_map.mp hMap
    change Bᶜ=A at hAB
    subst A
    let G : Fin 3 → Finset (Fin (m+n)) := ![glue ∅ Bᶜ,glue Q B,C]
    have hG (j : Fin 3) : G j ∈ F := by
      fin_cases j
      · exact mem_sectionAt.mp hA
      · exact mem_sectionAt.mp hB
      · exact hC'
    have hs : glue (insert y Q) (univ : Finset (Fin n)) ⊆ univ.biUnion G := by
      intro x hx
      revert hx
      refine Fin.addCases ?_ ?_ x
      · intro i hi
        change headEmb m n i ∈ _ at hi ⊢
        rcases mem_insert.mp (head_mem_glue.mp hi) with rfl | hQ'
        · exact mem_biUnion.mpr ⟨2,mem_univ _,hyC⟩
        · exact mem_biUnion.mpr ⟨1,mem_univ _,head_mem_glue.mpr hQ'⟩
      · intro i _
        change tailEmb m n i ∈ _
        by_cases hi : i ∈ B
        · exact mem_biUnion.mpr ⟨1,mem_univ _,tail_mem_glue.mpr hi⟩
        · exact mem_biUnion.mpr ⟨0,mem_univ _,tail_mem_glue.mpr (mem_compl.mpr hi)⟩
    have hSize := card_le_card hs
    rw [glue_card,card_insert_of_notMem hy,hQ,card_univ,Fintype.card_fin] at hSize
    have hCross := hF G hG
    omega
  have hCard := card_le_univ (E ∪ D.map e)
  rw [card_union_of_disjoint hDis,card_map,Fintype.card_finset,Fintype.card_fin] at hCard
  change density E + density D ≤ 1
  unfold density
  rw [← add_div,div_le_iff₀ (by positivity),one_mul,← Nat.cast_add]
  exact_mod_cast hCard

theorem large_sections_empty_of_big_empty {m n t : ℕ} {F : Family (m+n)}
    (hR : RightClosed F) (hF : CrossOmit t (fun _ => F)) (ht : 1 ≤ t)
    (hm : m = t+2) (hLarge : 1/2 < density (sectionAt F ∅))
    {P : Finset (Fin m)} (hP : 3 ≤ P.card) : sectionAt F P = ∅ := by
  let E := sectionAt F (∅ : Finset (Fin m))
  let V := sectionAt F P
  by_contra h
  have hv : V.Nonempty := nonempty_iff_ne_empty.mpr h
  have he : E.Nonempty := by
    by_contra! hEmpty
    have hZero : density E = 0 := by simp [hEmpty,density]
    linarith
  let B : Fin 3 → Finset (Fin m) := ![∅,∅,P]
  have hEq : univ.biUnion B = P := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i <;> simp_all [B]
    · intro hp
      exact ⟨2,hp⟩
  have hCross := crossOmit_sections ht (fun _ => hR) hF B (by rw [hEq]; omega)
  have hLower : 1 ≤ t + (∑ j : Fin 3, (B j).card) - m := by
    rw [Fin.sum_univ_three]
    change 1 ≤ t+(0+0+P.card)-m
    omega
  have hOne : CrossOmit 1 (![E,E,V]) := by
    have ho := cross_deficit_mono hLower hCross
    convert ho using 1
    funext j
    fin_cases j <;> rfl
  have hN (j : Fin 3) : ((![E,E,V] : Fin 3 → Family n) j).Nonempty := by
    fin_cases j
    · exact he
    · exact he
    · exact hv
  have hPair := crossOne_pair_density hOne hN (i := 0) (j := 1) (by decide)
  change density E + density E ≤ 1 at hPair
  linarith

private theorem singleton_section_nonempty {m n : ℕ} {F : Family (m+n)}
    (hD : SubsetClosed F) (hC : covering F) (j : Fin m) :
    (sectionAt F {j}).Nonempty := by
  obtain ⟨A,hA,hj⟩ := hC (headEmb m n j)
  refine ⟨∅, mem_sectionAt.mpr (hD A hA _ ?_)⟩
  simpa [glue] using singleton_subset_iff.mpr hj

theorem five_singleton_density_sum {n : ℕ} {F : Family (5+n)}
    (hD : SubsetClosed F) (hR : RightClosed F) (hC : covering F)
    (hF : CrossOmit 3 (fun _ => F))
    (hLinks : ∀ j : Fin 5, covering (sectionAt F {j})) :
    ∑ j : Fin 5, density (sectionAt F {j}) ≤ 5/3 := by
  have hSum (p : Fin 3 → Fin 5) (hp : Function.Injective p) :=
    three_distinct_singleton_density_sum hD hR hF (by decide) (by decide) hp
      (fun j => covering_missingSupport (hLinks (p j)))
      (fun j => singleton_section_nonempty hD hC (p j))
  let d (j : Fin 5) := density (sectionAt F {j})
  have h₀ := hSum ![0,1,2] (by decide)
  have h₁ := hSum ![1,2,3] (by decide)
  have h₂ := hSum ![2,3,4] (by decide)
  have h₃ := hSum ![3,4,0] (by decide)
  have h₄ := hSum ![4,0,1] (by decide)
  simp only [Fin.sum_univ_three] at h₀ h₁ h₂ h₃ h₄
  change d 0+d 1+d 2 ≤ 1 at h₀
  change d 1+d 2+d 3 ≤ 1 at h₁
  change d 2+d 3+d 4 ≤ 1 at h₂
  change d 3+d 4+d 0 ≤ 1 at h₃
  change d 4+d 0+d 1 ≤ 1 at h₄
  have hdecomp : (∑ j : Fin 5, d j) = d 0+d 1+d 2+d 3+d 4 := by
    repeat rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero]
    change d 0 + (d 1 + (d 2 + (d 3 + (d 4 + (0))))) = _
    ring
  change (∑ j : Fin 5, d j) ≤ _
  rw [hdecomp]
  linarith only [h₀,h₁,h₂,h₃,h₄]

theorem six_singleton_density_sum {n : ℕ} {F : Family (6+n)}
    (hD : SubsetClosed F) (hR : RightClosed F) (hC : covering F)
    (hF : CrossOmit 4 (fun _ => F))
    (hLinks : ∀ j : Fin 6, covering (sectionAt F {j})) :
    ∑ j : Fin 6, density (sectionAt F {j}) ≤ 2 := by
  have hSum (p : Fin 3 → Fin 6) (hp : Function.Injective p) :=
    three_distinct_singleton_density_sum hD hR hF (by decide) (by decide) hp
      (fun j => covering_missingSupport (hLinks (p j)))
      (fun j => singleton_section_nonempty hD hC (p j))
  let d (j : Fin 6) := density (sectionAt F {j})
  have h₀ := hSum ![0,1,2] (by decide)
  have h₁ := hSum ![3,4,5] (by decide)
  simp only [Fin.sum_univ_three] at h₀ h₁
  change d 0+d 1+d 2 ≤ 1 at h₀
  change d 3+d 4+d 5 ≤ 1 at h₁
  have hdecomp : (∑ j : Fin 6, d j) = d 0+d 1+d 2+d 3+d 4+d 5 := by
    repeat rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_zero]
    change d 0 + (d 1 + (d 2 + (d 3 + (d 4 + (d 5 + (0)))))) = _
    ring
  change (∑ j : Fin 6, d j) ≤ _
  rw [hdecomp]
  linarith only [h₀,h₁]

noncomputable def sectionDensityAtCard {m n : ℕ} (F : Family (m+n)) (k : ℕ) : ℝ :=
  ∑ P ∈ (univ : Finset (Finset (Fin m))).filter (fun P => P.card = k), density (sectionAt F P)

theorem sectionDensityAtCard_partition {m n : ℕ} (F : Family (m+n)) :
    (2:ℝ)^m * density F = ∑ k ∈ range (m+1), sectionDensityAtCard F k := by
  rw [density_by_sections]
  symm
  apply sum_fiberwise_of_maps_to (g := Finset.card)
  intro P _
  have h : P.card ≤ m := by simpa using card_le_univ P
  exact mem_range.mpr (by omega)

theorem sectionDensityAtCard_zero {m n : ℕ} (F : Family (m+n)) :
    sectionDensityAtCard F 0 = density (sectionAt F ∅) := by
  have he : (univ : Finset (Finset (Fin m))).filter (fun P => P.card=0) = {∅} := by
    ext P
    simp [card_eq_zero]
  rw [sectionDensityAtCard,he,sum_singleton]

theorem sectionDensityAtCard_one {m n : ℕ} (F : Family (m+n)) :
    sectionDensityAtCard F 1 = ∑ i : Fin m, density (sectionAt F {i}) := by
  have he : (univ : Finset (Finset (Fin m))).filter (fun P => P.card=1) =
      univ.image (fun i : Fin m => ({i} : Finset (Fin m))) := by
    ext P
    simp [card_eq_one]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,hi.symm⟩,fun ⟨i,hi⟩ => ⟨i,hi.symm⟩⟩
  unfold sectionDensityAtCard
  rw [he,Finset.sum_image]
  intro i hi j hj h
  exact singleton_inj.mp h

private theorem section_pattern_count (m k : ℕ) :
    ((univ : Finset (Finset (Fin m))).filter (fun P => P.card=k)).card = m.choose k := by
  have he : (univ : Finset (Finset (Fin m))).filter (fun P => P.card=k) =
      (univ : Finset (Fin m)).powersetCard k := by
    ext P
    simp [mem_powersetCard]
  rw [he,card_powersetCard,card_univ,Fintype.card_fin]

theorem sectionDensityAtCard_le {m n : ℕ} (F : Family (m+n)) (k : ℕ) (c : ℝ)
    (h : ∀ P : Finset (Fin m), P.card=k → density (sectionAt F P) ≤ c) :
    sectionDensityAtCard F k ≤ (m.choose k : ℝ)*c := by
  unfold sectionDensityAtCard
  have hs := sum_le_card_nsmul (univ.filter (fun P : Finset (Fin m) => P.card=k))
    (fun P => density (sectionAt F P)) c (fun P hp => h P (mem_filter.mp hp).2)
  rwa [section_pattern_count,nsmul_eq_mul] at hs

theorem sectionDensityAtCard_two_le {m n : ℕ} (F : Family (m+n))
    {Q : Finset (Fin m)} (hQ : Q.card=2) (c : ℝ)
    (h : ∀ P : Finset (Fin m), P.card=2 → P ≠ Q → density (sectionAt F P) ≤ c) :
    sectionDensityAtCard F 2 ≤ density (sectionAt F Q) + ((m.choose 2-1 : ℕ) : ℝ)*c := by
  let E := (univ : Finset (Finset (Fin m))).filter (fun P => P.card=2)
  have hQE : Q ∈ E := by simp [E,hQ]
  have he := sum_erase_add E (fun P => density (sectionAt F P)) hQE
  have hs := sum_le_card_nsmul (E.erase Q) (fun P => density (sectionAt F P)) c (by
    intro P hp
    obtain ⟨hne,hP⟩ := mem_erase.mp hp
    exact h P (mem_filter.mp hP).2 hne)
  rw [card_erase_of_mem hQE,show E.card=m.choose 2 from section_pattern_count m 2,
    nsmul_eq_mul] at hs
  change _ = sectionDensityAtCard F 2 at he
  linarith

end D5.S3.Combinatorics.SetFamilies.CrossTwoUnionProduct
