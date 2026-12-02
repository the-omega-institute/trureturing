/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9OneFourMixedSlack
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset]
   utility: none
   digest: A singleton and four points on its distance-four sphere bound transverse supply. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The `1+4` case of the local mixed-fibre transverse slack bound. -/

set_option autoImplicit false

namespace Q9OneFourMixedSlack

open Finset Q9MixedOppositeBank
open scoped BigOperators
open private agreement agreementLayer mem_agreementLayer card_agreementLayer
  card_agreement_add_hammingDist adj_iff_agreement_subset neighborCount_agreementLayer_one
  from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MixedOppositeBank

/-- In one five-cube fibre, the minority component has chosen bank `{x}` and
opposite bank `M`. The majority component has chosen bank `L` of size four
on the radius-four shell and opposite bank `R`. The transverse slack caps
are six and twelve, with at most three and eight opposite points. -/
theorem one_four_mixed_slack_bounds (x : Q5) (L M R : Finset Q5)
    (hLcard : L.card = 4)
    (hLdist : ∀ y ∈ L, hammingDist x y = 4)
    (hOdd : ∀ r ∈ M ∪ R, Odd (hammingDist x r))
    (hSep : ∀ u ∈ insert x M, ∀ v ∈ L ∪ R, 2 ≤ hammingDist u v)
    (hDegreeX : neighborCount M x ≤ 3)
    (hDegreeL : ∀ y ∈ L, neighborCount R y ≤ 3)
    (hDegreeR : ∀ r ∈ R, neighborCount L r ≤ 3) :
    (∑ r ∈ M, (3 - neighborCount {x} r)) ≤ 6 ∧
      (∑ r ∈ R, (3 - neighborCount L r)) ≤ 12 ∧ M.card ≤ 3 ∧ R.card ≤ 8 := by
  have hLsub : L ⊆ agreementLayer x 1 := by
    intro y hy
    apply (mem_agreementLayer x y 1).mpr
    have h := card_agreement_add_hammingDist x y
    rw [hLdist y hy] at h
    omega
  have hLayerCard : (agreementLayer x 1).card = 5 := by
    rw [card_agreementLayer] <;> decide
  obtain ⟨w, hw, hwL⟩ :=
    exists_mem_notMem_of_card_lt_card (s := L) (t := agreementLayer x 1) (by omega)
  have hInsert : insert w L = agreementLayer x 1 :=
    eq_of_subset_of_card_le (insert_subset hw hLsub) (by
      rw [hLayerCard, card_insert_of_notMem hwL, hLcard] <;> decide)
  have hwcard := (mem_agreementLayer x w 1).mp hw
  obtain ⟨i, hwi⟩ := card_eq_one.mp hwcard

  have hAgreeTwo (r : Q5) (hr : hammingDist x r = 3) : (agreement x r).card = 2 := by
    have h := card_agreement_add_hammingDist x r
    rw [hr] at h
    omega
  -- A radius-three word loses one of its two shell neighbours exactly when
  -- its agreement pair contains the coordinate of the omitted word.
  have hDegreeThree (r : Q5) (hr : hammingDist x r = 3) :
      neighborCount L r + (if i ∈ agreement x r then 1 else 0) = 2 := by
    have hadj : hammingDist r w = 1 ↔ i ∈ agreement x r := by
      rw [adj_iff_agreement_subset (hAgreeTwo r hr) hwcard, hwi, singleton_subset_iff]
    have hfull := neighborCount_agreementLayer_one (hAgreeTwo r hr)
    rw [← hInsert, neighborCount, filter_insert] at hfull
    by_cases hi : i ∈ agreement x r
    · have hnot : w ∉ L.filter (fun y => hammingDist r y = 1) :=
        fun hm => hwL (mem_filter.mp hm).1
      simpa only [if_pos (hadj.mpr hi), card_insert_of_notMem hnot, if_pos hi,
        neighborCount] using hfull
    · have hnot : hammingDist r w ≠ 1 := fun h => hi (hadj.mp h)
      simpa only [if_neg hnot, if_neg hi, Nat.add_zero, neighborCount] using hfull

  have hRthree : ∀ r ∈ R, hammingDist x r = 3 :=
    (mixed_opposite_bank x L R (by omega) hLdist
      (fun r hr => hOdd r (mem_union_right M hr))
      (fun r hr => hSep x (mem_insert_self x M) r (mem_union_right L hr))
      hDegreeR).1
  let B := R.filter fun r => i ∈ agreement x r
  have hBcard : B.card ≤ 4 := by
    calc
      B.card ≤ (((univ : Finset (Fin 5)).erase i).powersetCard 1).card := by
        apply card_le_card_of_injOn (fun r => (agreement x r).erase i)
        · intro r hr
          obtain ⟨hrR, hi⟩ := mem_filter.mp (show r ∈ B from hr)
          apply mem_powersetCard.mpr
          refine ⟨?_, ?_⟩
          · intro j hj
            exact mem_erase.mpr ⟨(mem_erase.mp hj).1, mem_univ j⟩
          · rw [card_erase_of_mem hi, hAgreeTwo r (hRthree r hrR)]
        · intro r hr s hs heq
          have hir := (mem_filter.mp (show r ∈ B from hr)).2
          have his := (mem_filter.mp (show s ∈ B from hs)).2
          apply (agreement x).injective
          simpa only [insert_erase hir, insert_erase his] using
            congrArg (fun a : Finset (Fin 5) => insert i a) heq
      _ = 4 := by
        rw [card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] <;>
          decide
  have hRfree : (∑ r ∈ R, neighborCount L r) ≤ 12 := by
    calc
      _ = ∑ y ∈ L, neighborCount R y := by
        simp only [neighborCount, card_eq_sum_ones, sum_filter]
        rw [sum_comm (s := R) (t := L)]
        refine sum_congr rfl fun y _ => sum_congr rfl fun r _ => ?_
        rw [hammingDist_comm r y]
      _ ≤ ∑ _ ∈ L, 3 := sum_le_sum hDegreeL
      _ = L.card * 3 := sum_const_nat (fun _ _ => rfl)
      _ = 12 := by rw [hLcard] <;> decide
  have hBsum : (∑ r ∈ R, (if i ∈ agreement x r then 1 else 0 : ℕ)) = B.card := by
    simp only [B, card_eq_sum_ones, sum_filter]
  have hRincidence : (∑ r ∈ R, neighborCount L r) + B.card = R.card * 2 := by
    rw [← hBsum, ← sum_add_distrib]
    exact sum_const_nat fun r hr => hDegreeThree r (hRthree r hr)
  have hRcard : R.card ≤ 8 := by omega
  have hRslack : (∑ r ∈ R, (3 - neighborCount L r)) ≤ 12 := by
    have hsum :
        2 * (∑ r ∈ R, (3 - neighborCount L r)) =
          (∑ r ∈ R, neighborCount L r) + 3 * B.card := by
      rw [← hBsum, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      have hdeg := hDegreeThree r (hRthree r hr)
      by_cases hi : i ∈ agreement x r
      · simp only [if_pos hi] at hdeg ⊢
        omega
      · simp only [if_neg hi] at hdeg ⊢
        omega
    omega

  have hMdist : ∀ r ∈ M, hammingDist x r = 1 := by
    intro r hr
    have hzero : neighborCount L r = 0 := by
      unfold neighborCount
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro y hy hadj
      have h := hSep r (mem_insert_of_mem hr) y (mem_union_left R hy)
      omega
    have hodd := hOdd r (mem_union_left R hr)
    by_contra hne
    have hsep : 2 ≤ hammingDist x r := by
      have h := Nat.odd_iff.mp hodd
      omega
    have hthree : hammingDist x r = 3 :=
      (mixed_opposite_bank x L {r} (by omega) hLdist
        (by simpa using hodd) (by simpa using hsep) (by simp [hzero])).1
        r (mem_singleton_self r)
    have hdeg := hDegreeThree r hthree
    rw [hzero] at hdeg
    split at hdeg <;> omega
  have hMcard : M.card ≤ 3 := by
    simpa only [neighborCount, filter_eq_self.mpr hMdist] using hDegreeX
  have hMslack : (∑ r ∈ M, (3 - neighborCount {x} r)) ≤ 6 := by
    calc
      _ = M.card * 2 := by
        apply sum_const_nat
        intro r hr
        have hadj := (hammingDist_comm r x).trans (hMdist r hr)
        have hf : ({x} : Finset Q5).filter (fun z => hammingDist r z = 1) = {x} :=
          filter_eq_self.mpr fun z hz => mem_singleton.mp hz ▸ hadj
        simp only [neighborCount, hf, card_singleton]
      _ ≤ 6 := by omega
  exact ⟨hMslack, hRslack, hMcard, hRcard⟩

/-- Total transverse slack in the `1+4` split is at most eighteen. -/
theorem one_four_mixed_slack_le_eighteen (x : Q5) (L M R : Finset Q5)
    (hLcard : L.card = 4)
    (hLdist : ∀ y ∈ L, hammingDist x y = 4)
    (hOdd : ∀ r ∈ M ∪ R, Odd (hammingDist x r))
    (hSep : ∀ u ∈ insert x M, ∀ v ∈ L ∪ R, 2 ≤ hammingDist u v)
    (hDegreeX : neighborCount M x ≤ 3)
    (hDegreeL : ∀ y ∈ L, neighborCount R y ≤ 3)
    (hDegreeR : ∀ r ∈ R, neighborCount L r ≤ 3) :
    (∑ r ∈ M, (3 - neighborCount {x} r)) +
      (∑ r ∈ R, (3 - neighborCount L r)) ≤ 18 := by
  have h := one_four_mixed_slack_bounds x L M R hLcard hLdist hOdd hSep hDegreeX hDegreeL hDegreeR
  exact Nat.add_le_add h.1 h.2.1

end Q9OneFourMixedSlack
