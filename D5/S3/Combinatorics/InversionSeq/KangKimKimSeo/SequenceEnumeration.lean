/- GID: D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration
   generality: G
   mirror-B: D5/B/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequenceEnumeration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/kang2026avoiding]
   utility: none
   digest: Marked avoiding inversion sequences have unsigned binomial labels and the two counts follow by cardinality. -/

import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.UnsignedFibres
import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SequencePathStatistics
import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.RecursivePaths

/-! Marked avoiding inversion sequences have unsigned binomial labels and the two counts follow by cardinality. -/

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
open Finset BigOperators Inversion

noncomputable def rankedSequenceLabels (n m t : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (h2 : n ≤ 2*m) (ht : t ≤ n-m) :
    Sequences n m (some t) × Fin (m+1) ≃ LabelFibres m (n-m+1) (some t) :=
  (Equiv.prodCongr (sequencePathEquiv n m _ hm hmn) (Equiv.refl _)).trans
    (rankedPathLabels n m t hm hmn h2 ht)

noncomputable def unrankedSequenceLabels (n m : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (h2 : n ≤ 2*m) :
    Sequences n m none × Fin (m+1) ≃ LabelFibres m (n-m+1) none :=
  (Equiv.prodCongr (sequencePathEquiv n m _ hm hmn) (Equiv.refl _)).trans
    (unrankedPathLabels n m hm hmn h2)

/-- Binomial labels for all lengths, distinct-entry counts and optional ranks.
At length zero there is one mark and one empty subset in the eligible fibers. -/
def SequenceLabels (n m : ℕ) (r : Option ℕ) : Type :=
  if m ≤ n ∧ n ≤ 2*m ∧ targetHeight r ≤ n-m+1 then
    if 0 < m then LabelFibres m (n-m+1) r
    else SurvivingLabels 1 (reserved r).card 0 0
  else Empty

/-- The unsigned bijection with the cyclic position carried explicitly.
The forward map and inverse restrict to every specified statistic fiber. -/
noncomputable def sequenceLabelsEquiv (n m : ℕ) (r : Option ℕ) :
    Sequences n m r × Fin (m+1) ≃ SequenceLabels n m r := by
  unfold SequenceLabels
  by_cases h : m ≤ n ∧ n ≤ 2*m ∧ targetHeight r ≤ n-m+1
  · rw [ite_eq_left h]
    by_cases hm : 0 < m
    · rw [ite_eq_left hm]
      cases r with
      | none => exact unrankedSequenceLabels n m hm h.1 h.2.1
      | some t =>
        exact rankedSequenceLabels n m t hm h.1 h.2.1 (by simpa [targetHeight] using h.2.2)
    · rw [ite_eq_right hm]
      obtain rfl : m = 0 := by omega
      obtain rfl : n = 0 := by have := h.2.1; omega
      have hr : r = none ∨ r = some 0 := by
        cases r with
        | none => exact Or.inl rfl
        | some t =>
          have hh := h.2.2
          simp [targetHeight] at hh
          exact Or.inr (congrArg some (by omega))
      let dropPosition : Sequences 0 0 r × Fin 1 ≃ Sequences 0 0 r :=
        { toFun := Prod.fst
          invFun := fun e => (e,0)
          left_inv := fun e => Prod.ext rfl (Subsingleton.elim _ _)
          right_inv := fun _ => rfl }
      exact dropPosition.trans (emptySequenceLabels r hr)
  · rw [ite_eq_right h]
    have ha : IsEmpty (Sequences n m r) := impossibleSequences (by
      rintro ⟨hm,h2,ht⟩
      apply h
      refine ⟨hm,h2,?_⟩
      cases r with
      | none => simp [targetHeight]
      | some t => exact Nat.succ_le_succ (ht t (by simp)))
    letI : IsEmpty (Sequences n m r × Fin (m+1)) := ⟨fun p => ha.false p.1⟩
    exact Equiv.equivOfIsEmpty _ _

/-- Choose the vertical positions, then choose which of them are south steps. -/
private theorem tagsCard (N K j : ℕ) :
    Fintype.card (Tags N K j) = N.choose K * K.choose j := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_coe, card_powersetCard, (mem_powersetCard.mp (Subtype.property _)).2]
  simp [card_powersetCard]

private theorem chooseVertical (n m : ℕ) (hm : m ≤ n) (h2 : n ≤ 2*m) :
    (m+1).choose (n-m+1) = (m+1).choose (2*m-n) := by
  have he : m+1-(n-m+1) = 2*m-n := by omega
  rw [← he, Nat.choose_symm (by omega : n-m+1 ≤ m+1)]

private theorem rankedLabelsCard (n m t : ℕ) (hm : 0 < m) (hmn : m ≤ n) (h2 : n ≤ 2*m)
    (ht : t ≤ n-m) :
    (Fintype.card (LabelFibres m (n-m+1) (some t)) : ℤ) =
      ((m+1).choose (2*m-n) : ℤ) *
        ∑ j : Fin ((n-m-t)/2+1), ((n-m+1).choose j : ℤ) * rankedBracket n m t j := by
  rw [Fintype.card_sigma, Nat.cast_sum, mul_sum, sum_fin_eq_sum_range, sum_fin_eq_sum_range]
  have he : n-m+1-(t+1) = n-m-t := by omega
  simp only [targetHeight, he]
  apply sum_congr rfl
  intro j hj
  have hJ := mem_range.mp hj
  simp only [dite_eq_left hJ]
  rw [Fintype.card_prod, tagsCard, Nat.cast_mul, Nat.cast_mul]
  rw [survivingLabels_card _ _ _ _ (by omega)
    (by simp only [reserved,card_univ,Fintype.card_bool]; omega)]
  have hb := ranked_bracket n m t j (by omega) hmn h2 ht (by omega)
  simp only [he] at hb
  simp only [reserved,card_univ,Fintype.card_bool]
  rw [hb, chooseVertical n m hmn h2, rankedBracket]
  ring

private theorem unrankedLabelsCard (n m : ℕ) (_hm : 0 < m) (hmn : m ≤ n) (h2 : n ≤ 2*m) :
    (Fintype.card (LabelFibres m (n-m+1) none) : ℤ) =
      ((m+1).choose (2*m-n) : ℤ) *
        ∑ j : Fin ((n-m)/2+1), ((n-m+1).choose j : ℤ) * unrankedBracket n m j := by
  rw [Fintype.card_sigma, Nat.cast_sum, mul_sum, sum_fin_eq_sum_range, sum_fin_eq_sum_range]
  simp only [targetHeight, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro j hj
  have hJ := mem_range.mp hj
  simp only [dite_eq_left hJ, Fintype.card_prod, tagsCard, Nat.cast_mul, reserved,
    card_singleton]
  rw [survivingLabels_card _ _ _ _ (by omega) (by omega)]
  have hb := unranked_bracket n m j hmn h2 (by omega)
  simp only [Nat.add_sub_cancel] at hb
  rw [hb, chooseVertical n m hmn h2, unrankedBracket]
  ring

theorem rankedSequenceCount (n m t : ℕ) (hmn : m ≤ n) (h2 : n ≤ 2*m)
    (ht : t ≤ n-m) [Fintype (Sequences n m (some t))] :
    (Fintype.card (Sequences n m (some t)) : ℤ) =
      (((m+1).choose (2*m-n) : ℤ) *
        ∑ j : Fin ((n-m-t)/2+1), ((n-m+1).choose j : ℤ) * rankedBracket n m t j) /
          ((m : ℤ)+1) := by
  by_cases hm : 0 < m
  · have he := Fintype.card_congr (rankedSequenceLabels n m t hm hmn h2 ht)
    rw [Fintype.card_prod,Fintype.card_fin] at he
    rw [← rankedLabelsCard n m t hm hmn h2 ht]
    symm
    apply Int.ediv_eq_of_eq_mul_right (by omega)
    exact_mod_cast he.symm.trans (Nat.mul_comm _ _)
  · obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    obtain rfl : t = 0 := by omega
    rw [← Fintype.card_congr (emptySequenceEquiv (some 0) (Or.inr rfl))]
    simp [rankedBracket]

theorem unrankedSequenceCount (n m : ℕ) (hmn : m ≤ n) (h2 : n ≤ 2*m)
    [Fintype (Sequences n m none)] :
    (Fintype.card (Sequences n m none) : ℤ) =
      (((m+1).choose (2*m-n) : ℤ) *
        ∑ j : Fin ((n-m)/2+1), ((n-m+1).choose j : ℤ) * unrankedBracket n m j) /
          ((m : ℤ)+1) := by
  by_cases hm : 0 < m
  · have he := Fintype.card_congr (unrankedSequenceLabels n m hm hmn h2)
    rw [Fintype.card_prod,Fintype.card_fin] at he
    rw [← unrankedLabelsCard n m hm hmn h2]
    symm
    apply Int.ediv_eq_of_eq_mul_right (by omega)
    exact_mod_cast he.symm.trans (Nat.mul_comm _ _)
  · obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    rw [← Fintype.card_congr (emptySequenceEquiv none (Or.inl rfl))]
    simp [unrankedBracket]

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
