/- GID: D5/S3/Combinatorics/PerfectMatchings/HollomSwap/DeficitCounting
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/HollomSwap/DeficitCounting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The deficit colour count excludes positive strict discrepancy in balanced hosts with at most three colours. -/

import D5.S3.Combinatorics.PerfectMatchings.HollomSwap.Core

/-!
The deficit colour count excludes positive strict discrepancy in balanced hosts with at most three colours.

The score and swap are from Lawrence Hollom, arXiv:2410.07993v1, equation (1.2)
and Claim 2.2. Question 4.1 appears as Question 12 in the journal version,
*Electronic Journal of Combinatorics* 32(4), #P4.50, DOI 10.37236/13491.
-/

namespace D5.S3.Combinatorics.PerfectMatchings.HollomSwap

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]

section HostCounting

variable [Fintype V] [Fintype (Sym2 V)]

private def orderedColor (c : Sym2 V → C) (d : C) : Finset (V × V) :=
  univ.offDiag.filter fun p => c (s(p.1,p.2)) = d

private theorem orderedColor_mem (c : Sym2 V → C) (d : C) (p : V × V) :
    p ∈ orderedColor c d ↔ p.1 ≠ p.2 ∧ c (s(p.1,p.2)) = d := by
  simp [orderedColor, mem_offDiag]

private theorem card_orderedColor (c : Sym2 V → C) (d : C) :
    (orderedColor c d).card = 2 * edges host c d := by
  let S := host.filter (fun e : Sym2 V => c e = d)
  have hmap : (↑(orderedColor c d) : Set (V × V)).MapsTo (fun p : V × V => s(p.1,p.2)) S := by
    rintro ⟨a,b⟩ h
    have H := (orderedColor_mem c d (a,b)).mp h
    simp [S, host, Sym2.mk_isDiag_iff, H.1, H.2]
  rw [card_eq_sum_card_fiberwise hmap]
  have H (e : Sym2 V) (he : e ∈ S) :
      ((orderedColor c d).filter fun p => s(p.1,p.2) = e).card = 2 := by
    induction e using Sym2.inductionOn with
    | hf a b =>
      have hs : a ≠ b ∧ c s(a,b) = d := by
        simpa only [S, host, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff] using he
      have F : ((orderedColor c d).filter fun p => s(p.1,p.2) = s(a,b)) = {(a,b),(b,a)} := by
        ext p
        rcases p with ⟨u,v⟩
        simp only [mem_filter, orderedColor_mem, Sym2.eq_iff, mem_insert,
          mem_singleton, Prod.mk.injEq]
        constructor
        · exact And.right
        · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
          · exact ⟨hs, Or.inl ⟨rfl,rfl⟩⟩
          · have hc : c s(u,v) = d := by rw [Sym2.eq_swap]; exact hs.2
            exact ⟨⟨hs.1.symm, hc⟩, Or.inr ⟨rfl,rfl⟩⟩
      rw [F]
      simp [hs.1]
  change ∑ e ∈ S, _ = 2 * S.card
  rw [sum_congr rfl H, sum_const_nat (fun _ _ => rfl), Nat.mul_comm]

private noncomputable def owner {M : Finset (Sym2 V)} (hM : Perfect M) (v : V) : Sym2 V :=
  Classical.choose (hM.2 v)

private theorem owner_spec {M : Finset (Sym2 V)} (hM : Perfect M) (v : V) :
    owner hM v ∈ M ∧ v ∈ owner hM v :=
  (Classical.choose_spec (hM.2 v)).1

private theorem owner_eq_iff {M : Finset (Sym2 V)} (hM : Perfect M) {e : Sym2 V}
    (he : e ∈ M) (v : V) : owner hM v = e ↔ v ∈ e := by
  constructor
  · intro h
    rw [← h]
    exact (owner_spec hM v).2
  · intro h
    exact unique_edge hM (owner_spec hM v).1 he (owner_spec hM v).2 h

private def between (c : Sym2 V → C) (d : C) (e f : Sym2 V) : Finset (V × V) :=
  (e.toFinset ×ˢ f.toFinset).filter fun p => p.1 ≠ p.2 ∧ c (s(p.1,p.2)) = d

private theorem between_mem (c : Sym2 V → C) (d : C) (e f : Sym2 V) (p : V × V) :
    p ∈ between c d e f ↔ (p.1 ∈ e ∧ p.2 ∈ f) ∧
      (p.1 ≠ p.2 ∧ c (s(p.1,p.2)) = d) := by
  simp [between, Sym2.mem_toFinset]

private theorem card_between (c : Sym2 V → C) (d : C) {e f : Sym2 V}
    (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) : (between c d e f).card ≤ 4 := by
  unfold between
  refine (card_filter_le _ _).trans ?_
  rw [card_product, Sym2.card_toFinset_of_not_isDiag _ he,
    Sym2.card_toFinset_of_not_isDiag _ hf]

private theorem card_between_self (c : Sym2 V → C) (d : C) {e : Sym2 V}
    (he : ¬ e.IsDiag) :
    (between c d e e).card = if c e = d then 2 else 0 := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    rw [Sym2.mk_isDiag_iff] at he
    have F : between c d s(a,b) s(a,b) = ({(a,b),(b,a)} : Finset (V × V)).filter
        (fun p => c (s(p.1,p.2)) = d) := by
      ext p
      rcases p with ⟨u,v⟩
      simp only [between_mem, Sym2.mem_iff, mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hne, hc⟩
        · exact (hne rfl).elim
        · exact ⟨Or.inl ⟨rfl,rfl⟩, hc⟩
        · exact ⟨Or.inr ⟨rfl,rfl⟩, hc⟩
        · exact (hne rfl).elim
      · rintro ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), hc⟩
        · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, he, hc⟩
        · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, (Ne.symm he), hc⟩
    have hswap : c s(b,a) = c s(a,b) := congrArg c Sym2.eq_swap
    rw [F]
    by_cases hd : c s(a,b) = d
    · have hrev : c s(b,a) = d := hswap.trans hd
      have H : ({(b,a)} : Finset (V × V)).filter
          (fun p => c s(p.1,p.2) = d) = {(b,a)} := by
        apply filter_eq_self.mpr
        intro p hp
        obtain rfl := mem_singleton.mp hp
        exact hrev
      rw [filter_insert, ite_eq_left hd, H, ite_eq_left hd]
      simp [he]
    · rw [ite_eq_right hd]
      apply card_eq_zero.mpr
      ext p
      simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), h⟩
      · exact hd h
      · exact hd (by rw [Sym2.eq_swap]; exact h)

private theorem card_between_comm (c : Sym2 V → C) (d : C) (e f : Sym2 V) :
    (between c d e f).card = (between c d f e).card := by
  apply card_bij (fun p _ => p.swap)
  · rintro ⟨a,b⟩ h
    rw [between_mem] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, by
      change c s(b,a) = d
      rw [Sym2.eq_swap]
      exact h.2.2⟩
  · intro a _ b _ h
    exact Prod.swap_injective h
  · rintro ⟨a,b⟩ h
    refine ⟨(b,a), ?_, rfl⟩
    rw [between_mem] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.1.symm, by
      change c s(b,a) = d
      rw [Sym2.eq_swap]
      exact h.2.2⟩

private theorem card_between_no_surplus {M : Finset (Sym2 V)} {c : Sym2 V → C}
    {n : ℕ} {s d : C} {e f : Sym2 V} (hM : Perfect M)
    (hcard : M.card = Fintype.card C * n) (hstrict : Strict n M c) (h2 : score n M c = 2)
    (hprof : ∀ i, dev n M c i = (if i = s then 1 else 0) - (if i = d then 1 else 0))
    (he : e ∈ M) (hf : f ∈ M) (hne : e ≠ f) (hs : c e = s) :
    (between c d e f).card = 0 := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    induction f using Sym2.inductionOn with
    | hf x y =>
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v⟩ hp
      rw [between_mem] at hp
      simp only [Sym2.mem_iff] at hp
      have h₁ := cross_no_deficit_of_surplus hM hcard hstrict h2 hprof he hf hne hs
      have hne' : s(a,b) ≠ s(y,x) := by rwa [(Sym2.eq_swap : s(y,x) = s(x,y))]
      have hf' : s(y,x) ∈ M := by rwa [(Sym2.eq_swap : s(y,x) = s(x,y))]
      have h₂ := cross_no_deficit_of_surplus hM hcard hstrict h2 hprof he hf' hne' hs
      have he' : s(b,a) ∈ M := by rwa [(Sym2.eq_swap : s(b,a) = s(a,b))]
      have hcs : c s(b,a) = s := by rwa [(Sym2.eq_swap : s(b,a) = s(a,b))]
      have hne₃ : s(b,a) ≠ s(x,y) := by rwa [(Sym2.eq_swap : s(b,a) = s(a,b))]
      have hne₄ : s(b,a) ≠ s(y,x) := by rwa [(Sym2.eq_swap : s(b,a) = s(a,b)), (Sym2.eq_swap : s(y,x) = s(x,y))]
      have h₃ := cross_no_deficit_of_surplus hM hcard hstrict h2 hprof he' hf hne₃ hcs
      have h₄ := cross_no_deficit_of_surplus hM hcard hstrict h2 hprof he' hf' hne₄ hcs
      rcases hp with ⟨⟨rfl | rfl, rfl | rfl⟩, _, hc⟩
      · exact h₁ hc
      · exact h₂ hc
      · exact h₃ hc
      · exact h₄ hc

private theorem card_between_deficit {M : Finset (Sym2 V)} {c : Sym2 V → C}
    {n : ℕ} {s d : C} {e f : Sym2 V} (hM : Perfect M)
    (hcard : M.card = Fintype.card C * n) (hstrict : Strict n M c) (h2 : score n M c = 2)
    (hprof : ∀ i, dev n M c i = (if i = s then 1 else 0) - (if i = d then 1 else 0))
    (he : e ∈ M) (hf : f ∈ M) (hne : e ≠ f) (hd : c e = d) :
    (between c d e f).card ≤ 2 := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    induction f using Sym2.inductionOn with
    | hf x y =>
      let A : Finset (V × V) := {(a,x),(b,y)}
      let B : Finset (V × V) := {(a,y),(b,x)}
      let P := fun p : V × V => p.1 ≠ p.2 ∧ c (s(p.1,p.2)) = d
      have H : between c d s(a,b) s(x,y) ⊆ A.filter P ∪ B.filter P := by
        rintro ⟨u,v⟩ hp
        rw [between_mem] at hp
        simp only [Sym2.mem_iff] at hp
        rcases hp with ⟨⟨rfl | rfl, rfl | rfl⟩, hp⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨by simp [A], hp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨by simp [B], hp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨by simp [B], hp⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨by simp [A], hp⟩)
      have hf' : s(y,x) ∈ M := by rwa [(Sym2.eq_swap : s(y,x) = s(x,y))]
      have hn' : s(a,b) ≠ s(y,x) := by rwa [(Sym2.eq_swap : s(y,x) = s(x,y))]
      have hA := cross_not_both_deficit_of_deficit hM hcard hstrict h2 hprof he hf hne hd
      have hB := cross_not_both_deficit_of_deficit hM hcard hstrict h2 hprof he hf' hn' hd
      have bound (p q : V × V) (h : ¬(P p ∧ P q)) :
          (({p,q} : Finset (V × V)).filter P).card ≤ 1 := by
        by_cases hp : P p
        · have hq : ¬ P q := fun hq => h ⟨hp,hq⟩
          have Hq : ({q} : Finset (V × V)).filter P = ∅ := by
            ext x
            simp only [mem_filter, mem_singleton, notMem_empty, iff_false]
            rintro ⟨rfl, hx⟩
            exact hq hx
          rw [filter_insert, ite_eq_left hp, Hq]
          simp
        · simp only [filter_insert, ite_eq_right hp]
          exact (card_filter_le _ _).trans (by simp)
      have ha : (A.filter P).card ≤ 1 := bound _ _ (fun h => hA ⟨h.1.2,h.2.2⟩)
      have hb : (B.filter P).card ≤ 1 := bound _ _ (fun h => hB ⟨h.1.2,h.2.2⟩)
      have hsum := (card_le_card H).trans (card_union_le _ _)
      omega

private theorem sum_between (M : Finset (Sym2 V)) (hM : Perfect M)
    (c : Sym2 V → C) (d : C) :
    2 * edges host c d = ∑ e ∈ M, ∑ f ∈ M, (between c d e f).card := by
  classical
  let pmap := fun p : V × V => (owner hM p.1, owner hM p.2)
  have hmap : (↑(orderedColor c d) : Set (V × V)).MapsTo pmap (↑(M ×ˢ M) : Set _) := by
    intro p _
    exact mem_product.mpr ⟨(owner_spec hM p.1).1, (owner_spec hM p.2).1⟩
  rw [← card_orderedColor, card_eq_sum_card_fiberwise hmap, sum_product]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro f hf
  congr 1
  ext p
  simp only [mem_filter, orderedColor_mem, pmap, Prod.mk.injEq, between_mem,
    owner_eq_iff hM he, owner_eq_iff hM hf]
  tauto

end HostCounting


private theorem deficit_count_bound [Fintype V] [Fintype (Sym2 V)]
    {M : Finset (Sym2 V)} {c : Sym2 V → C} {n : ℕ} {s d : C}
    (hM : Perfect M) (hcard : M.card = Fintype.card C * n) (hn : 0 < n)
    (hstrict : Strict n M c) (h2 : score n M c = 2) (hsd : s ≠ d)
    (hprof : ∀ i, dev n M c i = (if i = s then 1 else 0) - (if i = d then 1 else 0)) :
    let t := M.card - 2*n
    2 * edges host c d ≤ 2 * (n-1) * (n-1+t) + t * (2*(n-1)+4*t) := by
  classical
  let S := M.filter fun e => c e = s
  let D := M.filter fun e => c e = d
  let T := M.filter fun e => c e ≠ s ∧ c e ≠ d
  have hsplit (f : Sym2 V → ℕ) :
      ∑ e ∈ M, f e = (∑ e ∈ S, f e) + (∑ e ∈ D, f e) + ∑ e ∈ T, f e := by
    have HS := sum_filter_add_sum_filter_not M (fun e => c e = s) f
    have HD := sum_filter_add_sum_filter_not (M.filter fun e => c e ≠ s) (fun e => c e = d) f
    have HSD : ((M.filter fun e => c e ≠ s).filter fun e => c e = d) = D := by
      ext e
      simp only [D, mem_filter]
      have h (hd : c e = d) : c e ≠ s := hd ▸ Ne.symm hsd
      tauto
    rw [HSD, filter_filter] at HD
    have H : (M.filter fun e => ¬c e = s ∧ ¬c e = d) = T := rfl
    rw [H] at HD
    change (∑ e ∈ S, f e) + (∑ e ∈ M.filter (fun e => c e ≠ s), f e) = _ at HS
    omega
  have hS : S.card = n+1 := by
    have H := hprof s
    rw [ite_eq_left rfl, ite_eq_right hsd] at H
    change (S.card : ℤ) - n = _ at H
    omega
  have hD : D.card = n-1 := by
    have H := hprof d
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hsd)] at H
    change (D.card : ℤ) - n = _ at H
    omega
  have hT : T.card = M.card - 2*n := by
    have H := hsplit (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at H
    omega
  have zero_row {e f : Sym2 V} (he : e ∈ M) (hf : f ∈ M) (hs : c e = s) :
      (between c d e f).card = 0 := by
    by_cases h : e = f
    · subst f
      rw [card_between_self c d (hM.1 _ he), hs, ite_eq_right hsd]
    · exact card_between_no_surplus hM hcard hstrict h2 hprof he hf h hs
  have deficit_row {e f : Sym2 V} (he : e ∈ M) (hf : f ∈ M) (hd : c e = d) :
      (between c d e f).card ≤ 2 := by
    by_cases h : e = f
    · subst f
      rw [card_between_self c d (hM.1 _ he), ite_eq_left hd]
    · exact card_between_deficit hM hcard hstrict h2 hprof he hf h hd
  have boundS : ∑ e ∈ S, ∑ f ∈ M, (between c d e f).card = 0 := by
    apply sum_eq_zero
    intro e he
    apply sum_eq_zero
    intro f hf
    exact zero_row (mem_filter.mp he).1 hf (mem_filter.mp he).2
  have boundD : ∑ e ∈ D, ∑ f ∈ M, (between c d e f).card ≤
      D.card * (2 * D.card + 2 * T.card) := calc
    _ ≤ ∑ _ ∈ D, (2 * D.card + 2 * T.card) := by
      apply sum_le_sum
      intro e he
      obtain ⟨heM, hed⟩ := mem_filter.mp he
      rw [hsplit]
      have zs : ∑ f ∈ S, (between c d e f).card = 0 := by
        apply sum_eq_zero
        intro f hf
        rw [card_between_comm]
        exact zero_row (mem_filter.mp hf).1 heM (mem_filter.mp hf).2
      have bd : ∑ f ∈ D, (between c d e f).card ≤ D.card * 2 := by
        rw [← sum_const_nat (fun _ _ => rfl)]
        exact sum_le_sum fun f hf => deficit_row heM (mem_filter.mp hf).1 hed
      have bt : ∑ f ∈ T, (between c d e f).card ≤ T.card * 2 := by
        rw [← sum_const_nat (fun _ _ => rfl)]
        exact sum_le_sum fun f hf => deficit_row heM (mem_filter.mp hf).1 hed
      omega
    _ = _ := sum_const_nat (fun _ _ => rfl)
  have boundT : ∑ e ∈ T, ∑ f ∈ M, (between c d e f).card ≤
      T.card * (2 * D.card + 4 * T.card) := calc
    _ ≤ ∑ _ ∈ T, (2 * D.card + 4 * T.card) := by
      apply sum_le_sum
      intro e he
      have heM := (mem_filter.mp he).1
      rw [hsplit]
      have zs : ∑ f ∈ S, (between c d e f).card = 0 := by
        apply sum_eq_zero
        intro f hf
        rw [card_between_comm]
        exact zero_row (mem_filter.mp hf).1 heM (mem_filter.mp hf).2
      have bd : ∑ f ∈ D, (between c d e f).card ≤ D.card * 2 := by
        rw [← sum_const_nat (fun _ _ => rfl)]
        apply sum_le_sum
        intro f hf
        rw [card_between_comm]
        exact deficit_row (mem_filter.mp hf).1 heM (mem_filter.mp hf).2
      have bt : ∑ f ∈ T, (between c d e f).card ≤ T.card * 4 := by
        rw [← sum_const_nat (fun _ _ => rfl)]
        exact sum_le_sum fun f hf => card_between c d (hM.1 _ heM) (hM.1 _ (mem_filter.mp hf).1)
      omega
    _ = _ := sum_const_nat (fun _ _ => rfl)
  dsimp
  rw [sum_between M hM, hsplit, boundS, zero_add]
  apply (Nat.add_le_add boundD boundT).trans
  rw [hD, hT]
  ring_nf
  rfl

/-- In colour-balanced hosts with at most three colours, strict local minima have score zero. -/
theorem balanced_upper [Fintype V] [Fintype (Sym2 V)] (n : ℕ) (hn : 0 < n)
    (hV : Fintype.card V = 2 * (Fintype.card C * n)) (M : Finset (Sym2 V))
    (c : Sym2 V → C) (hM : Perfect M) (hs : Strict n M c) (hbal : Balanced n c) :
    score n M c ≤ if Fintype.card C ≤ 3 then 0 else 2 := by
  have upper := unrestricted_upper n hn hV M c hM hs
  have hcard : M.card = Fintype.card C * n := by
    have H := perfect_card hM
    omega
  split_ifs with h3
  · by_cases h2 : Fintype.card C ≤ 2
    · simpa [h2] using upper
    have hk : Fintype.card C = 3 := by omega
    by_contra! hpos
    have hscore : score n M c = 2 := by
      rw [ite_eq_right h2] at upper
      have H := score_eq_twice n M c hcard
      omega
    obtain ⟨s,d,hsd,hprof⟩ := score_two_profile hcard hscore
    have H := deficit_count_bound hM hcard hn hs hscore hsd hprof
    have Hc : M.card = 3*n := by simpa only [hk] using hcard
    have hT : M.card - 2*n = n := by omega
    have hV' : Fintype.card V - 1 = 6*n - 1 := by rw [hV, hk]; omega
    dsimp only at H
    rw [hT, hbal d, hV'] at H
    have Hn : 1 ≤ n := hn
    zify [Hn, (show 1 ≤ 6*n by omega)] at H
    have hsq : 0 ≤ (n : ℤ)^2 := sq_nonneg _
    nlinarith
  · split_ifs at upper <;> omega

end D5.S3.Combinatorics.PerfectMatchings.HollomSwap
