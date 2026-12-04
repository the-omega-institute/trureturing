/- GID: D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/HollomSwap/Core
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-edge swaps preserve perfect matchings and bound the strict local discrepancy. -/

import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
Two-edge swaps preserve perfect matchings and bound the strict local discrepancy.

The score and swap are from Lawrence Hollom, arXiv:2410.07993v1, equation (1.2)
and Claim 2.2. Question 4.1 appears as Question 12 in the journal version,
*Electronic Journal of Combinatorics* 32(4), #P4.50, DOI 10.37236/13491.
-/

namespace D5.S3.Combinatorics.PerfectMatchings.HollomSwap

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]

/-- A perfect matching as a set of nonloop edges covering each vertex exactly once. -/
def Perfect (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ v : V, ∃! e : Sym2 V, e ∈ M ∧ v ∈ e

def edges (M : Finset (Sym2 V)) (c : Sym2 V → C) (i : C) : ℕ :=
  (M.filter fun e => c e = i).card

def dev (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C) (i : C) : ℤ :=
  (edges M c i : ℤ) - n

def score (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C) : ℤ :=
  ∑ i, |dev n M c i|

def swap (M : Finset (Sym2 V)) (a b x y : V) : Finset (Sym2 V) :=
  insert s(a,x) (insert s(b,y) ((M.erase s(a,b)).erase s(x,y)))

def Strict (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C) : Prop :=
  ∀ a b x y : V, s(a,b) ∈ M → s(x,y) ∈ M → s(a,b) ≠ s(x,y) →
    score n M c < score n (swap M a b x y) c

theorem unique_edge {M : Finset (Sym2 V)} (hM : Perfect M)
    {e f : Sym2 V} {v : V} (he : e ∈ M) (hf : f ∈ M)
    (hve : v ∈ e) (hvf : v ∈ f) : e = f := by
  obtain ⟨g, _, hg⟩ := hM.2 v
  exact (hg e ⟨he, hve⟩).trans (hg f ⟨hf, hvf⟩).symm

private theorem distinct_endpoints {M : Finset (Sym2 V)} (hM : Perfect M)
    {a b x y : V} (hab : s(a,b) ∈ M) (hxy : s(x,y) ∈ M)
    (hne : s(a,b) ≠ s(x,y)) :
    a ≠ b ∧ x ≠ y ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y := by
  refine ⟨fun h => hM.1 _ hab (Sym2.mk_isDiag_iff.mpr h),
    fun h => hM.1 _ hxy (Sym2.mk_isDiag_iff.mpr h), ?_, ?_, ?_, ?_⟩
  · intro h
    subst a
    exact hne (unique_edge hM hab hxy (v := x) (by simp) (by simp))
  · intro h
    subst a
    exact hne (unique_edge hM hab hxy (v := y) (by simp) (by simp))
  · intro h
    subst b
    exact hne (unique_edge hM hab hxy (v := x) (by simp) (by simp))
  · intro h
    subst b
    exact hne (unique_edge hM hab hxy (v := y) (by simp) (by simp))

private theorem new_edges {M : Finset (Sym2 V)} (hM : Perfect M)
    {a b x y : V} (hab : s(a,b) ∈ M) (hxy : s(x,y) ∈ M)
    (hne : s(a,b) ≠ s(x,y)) :
    s(a,x) ∉ M ∧ s(b,y) ∉ M ∧ s(a,x) ≠ s(b,y) := by
  obtain ⟨hab', hxy', hax, hay, hbx, hby⟩ := distinct_endpoints hM hab hxy hne
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have H := unique_edge hM hab h (v := a) (by simp [Sym2.mem_iff]) (by simp [Sym2.mem_iff])
    simp [hax, hbx] at H
  · intro h
    have H := unique_edge hM hab h (v := b) (by simp [Sym2.mem_iff]) (by simp [Sym2.mem_iff])
    simp [hab', hay] at H
  · simp [hab', hay]

theorem score_eq_twice (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C)
    (hcard : M.card = Fintype.card C * n) :
    score n M c = 2 * ∑ i, max (dev n M c i) 0 := by
  have hc : ∑ i, edges M c i = M.card := by
    symm
    exact card_eq_sum_card_fiberwise (t := univ) (by simp)
  have hz : ∑ i, dev n M c i = 0 := by
    simp only [dev, sum_sub_distrib, ← Nat.cast_sum, hc, sum_const, card_univ, nsmul_eq_mul]
    rw [hcard, Nat.cast_mul]
    simp
  have H (z : ℤ) : |z| = 2 * max z 0 - z := by
    by_cases h : 0 ≤ z
    · rw [abs_of_nonneg h, max_eq_left h]
      omega
    · have h' : z ≤ 0 := by omega
      rw [abs_of_nonpos h', max_eq_right h']
      omega
  simp only [score, H, sum_sub_distrib, ← mul_sum, hz, sub_zero]

private theorem dev_erase {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ M)
    (n : ℕ) (c : Sym2 V → C) (i : C) :
    dev n (M.erase e) c i = dev n M c i - if i = c e then 1 else 0 := by
  classical
  have H : M = insert e (M.erase e) := (insert_erase he).symm
  have hn : e ∉ (M.erase e).filter fun u => c u = i :=
    fun h => notMem_erase e M (mem_filter.mp h).1
  have E : edges M c i = edges (M.erase e) c i + if i = c e then 1 else 0 := by
    unfold edges
    conv_lhs => rw [H]
    rw [filter_insert]
    by_cases hi : i = c e
    · rw [ite_eq_left hi, ite_eq_left hi.symm, card_insert_of_notMem hn]
    · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi), add_zero]
  simp [dev, E, apply_ite (fun x : ℕ => (x : ℤ))]
  omega

private theorem dev_insert {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ M)
    (n : ℕ) (c : Sym2 V → C) (i : C) :
    dev n (insert e M) c i = dev n M c i + if i = c e then 1 else 0 := by
  have H := dev_erase (M := insert e M) (e := e) (mem_insert_self _ _) n c i
  rw [erase_insert he] at H
  omega

private theorem score_erase_pos {M : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ M) (n : ℕ) (c : Sym2 V → C) (hp : 0 < dev n M c (c e)) :
    score n (M.erase e) c = score n M c - 1 := by
  unfold score
  have h : c e ∈ (univ : Finset C) := mem_univ _
  rw [← sum_erase_add _ _ h, ← sum_erase_add _ _ h]
  have H : ∑ i ∈ univ.erase (c e), |dev n (M.erase e) c i| =
      ∑ i ∈ univ.erase (c e), |dev n M c i| := by
    apply sum_congr rfl
    intro i hi
    rw [dev_erase he, ite_eq_right (mem_erase.mp hi).1, sub_zero]
  rw [H, dev_erase he, ite_eq_left rfl, abs_of_nonneg (by omega), abs_of_nonneg (le_of_lt hp)]
  omega

private theorem score_insert_le {M : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∉ M) (n : ℕ) (c : Sym2 V → C) :
    score n (insert e M) c ≤ score n M c + 1 := by
  unfold score
  have h : c e ∈ (univ : Finset C) := mem_univ _
  rw [← sum_erase_add _ _ h, ← sum_erase_add _ _ h]
  have H : ∑ i ∈ univ.erase (c e), |dev n (insert e M) c i| =
      ∑ i ∈ univ.erase (c e), |dev n M c i| := by
    apply sum_congr rfl
    intro i hi
    rw [dev_insert he, ite_eq_right (mem_erase.mp hi).1, add_zero]
  rw [H, dev_insert he, ite_eq_left rfl]
  have h' := abs_add_le (dev n M c (c e)) 1
  norm_num at h'
  omega

private theorem exists_color_edge {M : Finset (Sym2 V)} {c : Sym2 V → C} {i : C}
    {n : ℕ} (hi : 0 < dev n M c i) : ∃ e ∈ M, c e = i := by
  have hcard : 0 < edges M c i := by
    unfold dev at hi
    omega
  obtain ⟨e, he⟩ := card_pos.mp hcard
  exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩

private theorem score_le_two_of_card {M : Finset (Sym2 V)} {c : Sym2 V → C} {n : ℕ}
    (hM : Perfect M) (hcard : M.card = Fintype.card C * n) (hstrict : Strict n M c) :
    score n M c ≤ 2 := by
  have hsub (e : Sym2 V) (he : e ∈ M) (hp : 0 < dev n M c (c e))
      (f : Sym2 V) (hf : f ∈ M.erase e) (hq : 0 < dev n (M.erase e) c (c f)) :
      False := by
    induction e using Sym2.inductionOn with
    | hf a b =>
      induction f using Sym2.inductionOn with
      | hf x y =>
        obtain ⟨hne, hfM⟩ := mem_erase.mp hf
        obtain ⟨hax, hby, hnew⟩ := new_edges hM he hfM hne.symm
        have h₁ := score_erase_pos he n c hp
        have h₂ := score_erase_pos hf n c hq
        have h₃ := score_insert_le (M := (M.erase s(a,b)).erase s(x,y))
          (e := s(b,y)) (fun h => hby (mem_of_mem_erase (mem_of_mem_erase h))) n c
        have h₄ := score_insert_le (M := insert s(b,y) ((M.erase s(a,b)).erase s(x,y)))
          (e := s(a,x)) (fun h => (mem_insert.mp h).elim hnew
            fun h => hax (mem_of_mem_erase (mem_of_mem_erase h))) n c
        have h₅ := hstrict a b x y he hfM hne.symm
        unfold swap at h₅
        omega
  rw [score_eq_twice n M c hcard]
  by_contra! h
  have hs : ∃ i, 0 < dev n M c i := by
    by_contra! hn
    have H : ∑ i, max (dev n M c i) 0 = 0 := by
      simp [fun i => max_eq_right (hn i)]
    omega
  obtain ⟨i, hi⟩ := hs
  obtain ⟨e, he, hec⟩ := exists_color_edge hi
  have hpos : 0 < dev n M c (c e) := by simpa [hec] using hi
  have hall (j : C) : dev n (M.erase e) c j ≤ 0 := by
    by_contra! hj
    obtain ⟨f, hf, hfc⟩ := exists_color_edge hj
    exact hsub e he hpos f hf (by simpa [hfc] using hj)
  have heq : ∑ j, max (dev n M c j) 0 = 1 := by
    have hmem : c e ∈ (univ : Finset C) := mem_univ _
    rw [← sum_erase_add _ _ hmem]
    have h0 : ∑ j ∈ univ.erase (c e), max (dev n M c j) 0 = 0 := by
      apply sum_eq_zero
      intro j hj
      have H := hall j
      rwa [dev_erase he, ite_eq_right (mem_erase.mp hj).1, sub_zero, ← max_eq_right_iff] at H
    have H := hall (c e)
    rw [dev_erase he, ite_eq_left rfl] at H
    rw [h0, max_eq_left (le_of_lt hpos)]
    omega
  omega

theorem perfect_card [Fintype V] {M : Finset (Sym2 V)} (hM : Perfect M) :
    Fintype.card V = 2 * M.card := by
  classical
  have hC : M.biUnion Sym2.toFinset = univ := by
    ext v
    obtain ⟨e, he, _⟩ := hM.2 v
    simp only [mem_univ, iff_true, mem_biUnion]
    exact ⟨e, he.1, Sym2.mem_toFinset.mpr he.2⟩
  have hD : (↑M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hn
    apply disjoint_left.mpr
    intro v hvE hvF
    exact hn (unique_edge hM he hf (Sym2.mem_toFinset.mp hvE) (Sym2.mem_toFinset.mp hvF))
  rw [← card_univ, ← hC, card_biUnion hD]
  rw [sum_congr rfl (fun e he => Sym2.card_toFinset_of_not_isDiag _ (hM.1 e he))]
  simp [Nat.mul_comm]

theorem swap_perfect {M : Finset (Sym2 V)} (hM : Perfect M)
    {a b x y : V} (hab : s(a,b) ∈ M) (hxy : s(x,y) ∈ M)
    (hne : s(a,b) ≠ s(x,y)) : Perfect (swap M a b x y) := by
  obtain ⟨hab', hxy', hax, hay, hbx, hby⟩ := distinct_endpoints hM hab hxy hne
  let R := (M.erase s(a,b)).erase s(x,y)
  have hR {v : V} (hv : v = a ∨ v = b ∨ v = x ∨ v = y)
      {e : Sym2 V} (he : e ∈ R) (hm : v ∈ e) : False := by
    rcases mem_erase.mp he with ⟨hex, he⟩
    rcases mem_erase.mp he with ⟨hea, he⟩
    rcases hv with hv | hv | hv | hv <;> subst v
    · exact hea (unique_edge hM he hab hm (by simp))
    · exact hea (unique_edge hM he hab hm (by simp))
    · exact hex (unique_edge hM he hxy hm (by simp))
    · exact hex (unique_edge hM he hxy hm (by simp))
  change Perfect (insert s(a,x) (insert s(b,y) R))
  constructor
  · intro e he
    simp only [mem_insert] at he
    rcases he with rfl | rfl | he
    · exact fun h => hax (Sym2.mk_isDiag_iff.mp h)
    · exact fun h => hby (Sym2.mk_isDiag_iff.mp h)
    · exact hM.1 _ (mem_of_mem_erase (mem_of_mem_erase he))
  · intro v
    by_cases h₁ : v ∈ s(a,x)
    · refine ⟨s(a,x), ⟨by simp, h₁⟩, ?_⟩
      rintro e ⟨he, hv⟩
      simp only [mem_insert] at he
      rcases he with rfl | rfl | he
      · rfl
      · simp only [Sym2.mem_iff] at h₁ hv
        rcases h₁ with rfl | rfl <;> simp_all
      · exact (hR (by simp only [Sym2.mem_iff] at h₁; tauto) he hv).elim
    · by_cases h₂ : v ∈ s(b,y)
      · refine ⟨s(b,y), ⟨by simp, h₂⟩, ?_⟩
        rintro e ⟨he, hv⟩
        simp only [mem_insert] at he
        rcases he with rfl | rfl | he
        · exact (h₁ hv).elim
        · rfl
        · exact (hR (by simp only [Sym2.mem_iff] at h₂; tauto) he hv).elim
      · obtain ⟨e, ⟨he, hve⟩, hu⟩ := hM.2 v
        have hne1 : e ≠ s(a,b) := by
          rintro rfl
          simp only [Sym2.mem_iff] at hve h₁ h₂
          tauto
        have hne2 : e ≠ s(x,y) := by
          rintro rfl
          simp only [Sym2.mem_iff] at hve h₁ h₂
          tauto
        refine ⟨e, ⟨?_, hve⟩, ?_⟩
        · exact mem_insert_of_mem (mem_insert_of_mem
            (mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, he⟩⟩))
        · rintro f ⟨hf, hvf⟩
          simp only [mem_insert] at hf
          rcases hf with rfl | rfl | hf
          · exact (h₁ hvf).elim
          · exact (h₂ hvf).elim
          · exact hu f ⟨mem_of_mem_erase (mem_of_mem_erase hf), hvf⟩

theorem dev_swap {M : Finset (Sym2 V)} (hM : Perfect M)
    {a b x y : V} (hab : s(a,b) ∈ M) (hxy : s(x,y) ∈ M)
    (hne : s(a,b) ≠ s(x,y)) (n : ℕ) (c : Sym2 V → C) (i : C) :
    dev n (swap M a b x y) c i =
      dev n M c i - (if i = c s(a,b) then 1 else 0) - (if i = c s(x,y) then 1 else 0)
        + (if i = c s(b,y) then 1 else 0) + (if i = c s(a,x) then 1 else 0) := by
  obtain ⟨hax, hby, hnew⟩ := new_edges hM hab hxy hne
  have h₁ : s(b,y) ∉ (M.erase s(a,b)).erase s(x,y) :=
    fun h => hby (mem_of_mem_erase (mem_of_mem_erase h))
  have h₂ : s(a,x) ∉ insert s(b,y) ((M.erase s(a,b)).erase s(x,y)) :=
    fun h => (mem_insert.mp h).elim hnew fun h => hax (mem_of_mem_erase (mem_of_mem_erase h))
  rw [swap, dev_insert h₂, dev_insert h₁, dev_erase (mem_erase.mpr ⟨hne.symm, hxy⟩),
    dev_erase hab]


theorem sum_dev (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C)
    (hcard : M.card = Fintype.card C * n) : ∑ i, dev n M c i = 0 := by
  have hc : ∑ i, edges M c i = M.card := by
    symm
    exact card_eq_sum_card_fiberwise (t := univ) (by simp)
  simp only [dev, sum_sub_distrib, ← Nat.cast_sum, hc, sum_const, card_univ, nsmul_eq_mul]
  rw [hcard, Nat.cast_mul]
  simp

private theorem unit_sum {f : C → ℤ} (hn : ∀ i, 0 ≤ f i) (hf : ∑ i, f i = 1) :
    ∃ i, ∀ j, f j = if j = i then 1 else 0 := by
  have H : ∃ i, 0 < f i := by
    by_contra! h
    have : ∑ i, f i = 0 := sum_eq_zero (fun i _ => le_antisymm (h i) (hn i))
    omega
  obtain ⟨i, hi⟩ := H
  refine ⟨i, fun j => ?_⟩
  have he : (∑ l ∈ univ.erase i, f l) + f i = 1 := by
    rwa [sum_erase_add _ _ (mem_univ i)]
  have hs : 0 ≤ ∑ l ∈ univ.erase i, f l := sum_nonneg (fun l _ => hn l)
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl]
    omega
  · rw [ite_eq_right hji]
    have hj : f j ≤ ∑ l ∈ univ.erase i, f l :=
      single_le_sum (fun l _ => hn l) (mem_erase.mpr ⟨hji, mem_univ _⟩)
    have := hn j
    omega

theorem score_two_profile {M : Finset (Sym2 V)} {c : Sym2 V → C} {n : ℕ}
    (hcard : M.card = Fintype.card C * n) (hf : score n M c = 2) :
    ∃ s d : C, s ≠ d ∧ ∀ i, dev n M c i = (if i = s then 1 else 0) - (if i = d then 1 else 0) := by
  have hp : ∑ i, max (dev n M c i) 0 = 1 := by
    rw [score_eq_twice n M c hcard] at hf
    omega
  have point (z : ℤ) : max z 0 - max (-z) 0 = z := by
    by_cases h : 0 ≤ z
    · rw [max_eq_left h, max_eq_right (by omega)]
      omega
    · rw [max_eq_right (by omega), max_eq_left (by omega)]
      omega
  have hdiff : (∑ i, max (dev n M c i) 0) - (∑ i, max (-dev n M c i) 0) = 0 := by
    rw [← sum_sub_distrib]
    simpa only [point] using sum_dev n M c hcard
  obtain ⟨s, hs⟩ := unit_sum (fun i => le_max_right (dev n M c i) 0) hp
  obtain ⟨d, hd⟩ := unit_sum (fun i => le_max_right (-dev n M c i) 0) (by omega)
  refine ⟨s, d, ?_, fun i => ?_⟩
  · intro h
    subst d
    have H := hs s
    have H' := hd s
    simp only [ite_true] at H H'
    omega
  · rw [← point (dev n M c i), hs i, hd i]

private theorem card_erase_two {s : Finset (Sym2 V)} {e f : Sym2 V}
    (he : e ∈ s) (hf : f ∈ s) (h : e ≠ f) :
    ((s.erase e).erase f).card + 2 = s.card := by
  have H₁ := card_erase_add_one he
  have H₂ := card_erase_add_one (mem_erase.mpr ⟨h.symm, hf⟩)
  omega

private theorem exists_two_surplus_edges {M : Finset (Sym2 V)} {c : Sym2 V → C} {n : ℕ}
    (hn : 0 < n) {i : C} (hi : dev n M c i = 1) :
    ∃ e ∈ M, ∃ f ∈ M, e ≠ f ∧ c e = i ∧ c f = i := by
  have H : 1 < edges M c i := by
    unfold dev at hi
    omega
  obtain ⟨e, he, f, hf, hne⟩ := one_lt_card.mp H
  exact ⟨e, (mem_filter.mp he).1, f, (mem_filter.mp hf).1, hne,
    (mem_filter.mp he).2, (mem_filter.mp hf).2⟩

private theorem score_zero_at_most_two_colors {M : Finset (Sym2 V)} {c : Sym2 V → C} {n : ℕ}
    (hn : 0 < n) (hM : Perfect M) (hcard : M.card = Fintype.card C * n)
    (hstrict : Strict n M c) (hk : Fintype.card C ≤ 2) : score n M c = 0 := by
  have hb := score_le_two_of_card hM hcard hstrict
  have hnneg : 0 ≤ score n M c := sum_nonneg fun i _ => abs_nonneg (dev n M c i)
  by_contra h0
  have h2 : score n M c = 2 := by
    have H := score_eq_twice n M c hcard
    omega
  obtain ⟨s, d, hsd, hprof⟩ := score_two_profile hcard h2
  have hall (i : C) : i = s ∨ i = d := by
    by_contra! h
    have H : ({i,s,d} : Finset C) ⊆ univ := subset_univ _
    have H' := card_le_card H
    simp [h.1, h.2, hsd] at H'
    omega
  have hs : dev n M c s = 1 := by simp [hprof, hsd]
  obtain ⟨e, he, f, hf, hne, hce, hcf⟩ := exists_two_surplus_edges hn hs
  induction e using Sym2.inductionOn with
  | hf a b =>
    induction f using Sym2.inductionOn with
    | hf x y =>
      let N := swap M a b x y
      have hp (i : C) : dev n N c i ≤ 1 := by
        have H := dev_swap hM he hf hne n c i
        change dev n N c i = _ at H
        rw [hce, hcf, hprof] at H
        rcases hall i with rfl | rfl <;> simp only [hsd, Ne.symm hsd, ↓reduceIte] at H <;>
          split_ifs at H <;> omega
      have hcross : ¬(0 < dev n N c s ∧ 0 < dev n N c d) := by
        intro H
        have e₁ := dev_swap hM he hf hne n c s
        have e₂ := dev_swap hM he hf hne n c d
        rw [hce, hcf, hprof] at e₁ e₂
        simp only [hsd, Ne.symm hsd, ↓reduceIte] at e₁ e₂
        change dev n N c s = _ at e₁
        change dev n N c d = _ at e₂
        rcases hall (c s(b,y)) with hb | hb <;>
          rcases hall (c s(a,x)) with ha | ha <;>
          simp only [hb, ha, hsd, Ne.symm hsd, ↓reduceIte] at e₁ e₂ <;> omega
      have hcardN : N.card = Fintype.card C * n := by
        obtain ⟨hax, hby, hnew⟩ := new_edges hM he hf hne
        have hy : s(b,y) ∉ (M.erase s(a,b)).erase s(x,y) :=
          fun h => hby (mem_of_mem_erase (mem_of_mem_erase h))
        have hx : s(a,x) ∉ insert s(b,y) ((M.erase s(a,b)).erase s(x,y)) :=
          fun h => (mem_insert.mp h).elim hnew fun h => hax (mem_of_mem_erase (mem_of_mem_erase h))
        change (insert s(a,x) (insert s(b,y) ((M.erase s(a,b)).erase s(x,y)))).card = _
        rw [card_insert_of_notMem hx, card_insert_of_notMem hy, Nat.add_assoc,
          card_erase_two he hf hne, hcard]
      have H : (univ : Finset C) = {s,d} := by
        ext i
        simpa using hall i
      have H' : score n N c ≤ 2 := by
        rw [score_eq_twice n N c hcardN, H, sum_insert (by simp [hsd]), sum_singleton]
        cases le_or_gt (dev n N c s) 0 with
        | inl h =>
          rw [max_eq_right h]
          have H := hp d
          omega
        | inr h =>
          rw [max_eq_right (by omega : dev n N c d ≤ 0)]
          have H := hp s
          omega
      exact (not_lt_of_ge (h2 ▸ H')) (hstrict a b x y he hf hne)


private theorem card_swap {M : Finset (Sym2 V)} (hM : Perfect M) {a b x y : V}
    (he : s(a,b) ∈ M) (hf : s(x,y) ∈ M) (hne : s(a,b) ≠ s(x,y)) :
    (swap M a b x y).card = M.card := by
  obtain ⟨hax, hby, hnew⟩ := new_edges hM he hf hne
  have hy : s(b,y) ∉ (M.erase s(a,b)).erase s(x,y) :=
    fun h => hby (mem_of_mem_erase (mem_of_mem_erase h))
  have hx : s(a,x) ∉ insert s(b,y) ((M.erase s(a,b)).erase s(x,y)) :=
    fun h => (mem_insert.mp h).elim hnew fun h => hax (mem_of_mem_erase (mem_of_mem_erase h))
  rw [swap, card_insert_of_notMem hx, card_insert_of_notMem hy, Nat.add_assoc,
    card_erase_two he hf hne]

private theorem score_le_two_of_single_upper {M : Finset (Sym2 V)} {c : Sym2 V → C}
    {n : ℕ} (hcard : M.card = Fintype.card C * n) (t : C)
    (ht : ∀ i, dev n M c i ≤ if i = t then 1 else 0) :
    score n M c ≤ 2 := by
  rw [score_eq_twice n M c hcard]
  have H : ∑ i, max (dev n M c i) 0 ≤ ∑ i : C, if i = t then (1 : ℤ) else 0 := by
    apply sum_le_sum
    intro i _
    apply max_le (ht i)
    split_ifs <;> omega
  simp at H
  omega

theorem cross_no_deficit_of_surplus {M : Finset (Sym2 V)} {c : Sym2 V → C}
    {n : ℕ} {s d : C} {a b x y : V} (hM : Perfect M)
    (hcard : M.card = Fintype.card C * n) (hstrict : Strict n M c) (h2 : score n M c = 2)
    (hprof : ∀ i, dev n M c i = (if i = s then 1 else 0) - (if i = d then 1 else 0))
    (he : s(a,b) ∈ M) (hf : s(x,y) ∈ M) (hne : s(a,b) ≠ s(x,y)) (hcs : c s(a,b) = s) :
    c s(a,x) ≠ d := by
  intro hd
  have hcard' : (swap M a b x y).card = Fintype.card C * n := (card_swap hM he hf hne).trans hcard
  have H := score_le_two_of_single_upper hcard' (c s(b,y)) (fun i => by
    rw [dev_swap hM he hf hne, hprof, hcs, hd]
    split_ifs <;> omega)
  have S := hstrict a b x y he hf hne
  omega

theorem cross_not_both_deficit_of_deficit {M : Finset (Sym2 V)} {c : Sym2 V → C}
    {n : ℕ} {s d : C} {a b x y : V} (hM : Perfect M)
    (hcard : M.card = Fintype.card C * n) (hstrict : Strict n M c) (h2 : score n M c = 2)
    (hprof : ∀ i, dev n M c i = (if i = s then 1 else 0) - (if i = d then 1 else 0))
    (he : s(a,b) ∈ M) (hf : s(x,y) ∈ M) (hne : s(a,b) ≠ s(x,y)) (hcd : c s(a,b) = d) :
    ¬(c s(a,x) = d ∧ c s(b,y) = d) := by
  rintro ⟨h₁, h₂⟩
  have hcard' : (swap M a b x y).card = Fintype.card C * n := (card_swap hM he hf hne).trans hcard
  have H := score_le_two_of_single_upper hcard' s (fun i => by
    rw [dev_swap hM he hf hne, hprof, hcd, h₁, h₂]
    split_ifs <;> omega)
  have S := hstrict a b x y he hf hne
  omega

/-- The host edges of a complete graph, counted once each. -/
def host [Fintype V] [Fintype (Sym2 V)] : Finset (Sym2 V) :=
  univ.filter fun e => ¬ e.IsDiag

def Balanced [Fintype V] [Fintype (Sym2 V)] (n : ℕ) (c : Sym2 V → C) : Prop :=
  ∀ i, edges host c i = n * (Fintype.card V - 1)

theorem score_nonneg (n : ℕ) (M : Finset (Sym2 V)) (c : Sym2 V → C) :
    0 ≤ score n M c := sum_nonneg fun i _ => abs_nonneg (dev n M c i)

/-- For every host of the printed size, every strict local minimum satisfies the stated bound. -/
theorem unrestricted_upper [Fintype V] (n : ℕ) (hn : 0 < n)
    (hV : Fintype.card V = 2 * (Fintype.card C * n)) (M : Finset (Sym2 V))
    (c : Sym2 V → C) (hM : Perfect M) (hs : Strict n M c) :
    score n M c ≤ if Fintype.card C ≤ 2 then 0 else 2 := by
  have hcard : M.card = Fintype.card C * n := by
    have H := perfect_card hM
    omega
  split_ifs with hk
  · rw [score_zero_at_most_two_colors hn hM hcard hs hk]
  · exact score_le_two_of_card hM hcard hs

/-- The difference from any comparison matching, and hence the optimum, is at most two. -/
theorem gap_upper [Fintype V] (n : ℕ) (hn : 0 < n)
    (hV : Fintype.card V = 2 * (Fintype.card C * n)) (M N : Finset (Sym2 V))
    (c : Sym2 V → C) (hM : Perfect M) (hs : Strict n M c) :
    score n M c - score n N c ≤ 2 := by
  have H := unrestricted_upper n hn hV M c hM hs
  have := score_nonneg n N c
  split_ifs at H <;> omega

end D5.S3.Combinatorics.PerfectMatchings.HollomSwap
