/- GID: D5/S3/Combinatorics/PermutationArrays/PairCoverGridErrors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PermutationArrays/PairCoverGridErrors
   mirror-E: none(waiver:symbolic-grid-error-bound)
   anchors: [mathlib/module/Mathlib.Data.Finset.SymmDiff]
   utility: none
   digest: Exact zero- and one-error classification for matching reports on a grid. -/

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Matching reports at zero and one total symmetric-difference error. -/

open Finset
open scoped BigOperators symmDiff

set_option autoImplicit false

namespace D5.S3.Combinatorics.PermutationArrays.PairCoverGridErrors

variable {R C B : Type*} [DecidableEq (R × C)] [Fintype B]

/-- Two cells use different rows and different columns. -/
def Apart (x y : R × C) : Prop := x.1 ≠ y.1 ∧ x.2 ≠ y.2

/-- All selected cells share one coordinate. The empty family lies in one line vacuously. -/
def OneLine (S : Finset (R × C)) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x.1 = y.1) ∨ (∀ x ∈ S, ∀ y ∈ S, x.2 = y.2)

/-- An indexed collection of reports with at most one marked cell in each matching. -/
def HasReport (S : Finset (R × C)) (G : B → Finset (R × C)) (budget : ℕ) : Prop :=
  ∃ M : B → Finset (R × C), (∀ b, M b ⊆ G b ∧ (M b).card ≤ 1) ∧
    ∑ b, ((S ∩ G b) ∆ M b).card ≤ budget

omit [DecidableEq (R × C)] in
private theorem line_iff (S : Finset (R × C)) :
    OneLine S ↔ ∀ x ∈ S, ∀ y ∈ S, ¬Apart x y := by
  classical
  refine ⟨?_, ?_⟩
  · intro h x hx y hy hxy
    exact h.elim (fun hr => hxy.1 (hr x hx y hy)) (fun hc => hxy.2 (hc x hx y hy))
  · intro h
    by_cases hc : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2
    · exact Or.inr hc
    · push Not at hc
      obtain ⟨a, ha, b, hb, hab⟩ := hc
      have hrow : a.1 = b.1 := by
        by_contra hr
        exact h a ha b hb ⟨hr, hab⟩
      left
      have hfix (x : R × C) (hx : x ∈ S) : x.1 = a.1 := by
        by_contra hxa
        have hxb : x.1 ≠ b.1 := hrow ▸ hxa
        have hca : x.2 = a.2 := by
          by_contra he
          exact h x hx a ha ⟨hxa, he⟩
        have hcb : x.2 = b.2 := by
          by_contra he
          exact h x hx b hb ⟨hxb, he⟩
        exact hab (hca.symm.trans hcb)
      exact fun x hx y hy => (hfix x hx).trans (hfix y hy).symm

private theorem one_pair_card (S : Finset (R × C)) {x y : R × C}
    (hsx : x ∈ S) (hsy : y ∈ S) (hxy : Apart x y)
    (only : ∀ p ∈ S, ∀ q ∈ S, Apart p q → (p = x ∧ q = y) ∨ (p = y ∧ q = x)) :
    S.card ≤ 3 := by
  classical
  let p : R × C := (x.1, y.2)
  let q : R × C := (y.1, x.2)
  have hsep : Apart p q := ⟨hxy.1, hxy.2.symm⟩
  have hx : p ≠ x := fun e => hxy.2 (congrArg Prod.snd e).symm
  have hy : p ≠ y := by
    intro e
    have h : p.1 = y.1 := congrArg Prod.fst e
    exact hxy.1 h
  have hcorners (z : R × C) (hz : z ∈ S) :
      z = x ∨ z = y ∨ z = p ∨ z = q := by
    by_cases hzx : z = x
    · exact Or.inl hzx
    by_cases hzy : z = y
    · exact Or.inr (Or.inl hzy)
    have hx' : z.1 = x.1 ∨ z.2 = x.2 := by
      by_contra! h
      exact (only z hz x hsx h).elim (fun e => hzx e.1) (fun e => hzy e.1)
    have hy' : z.1 = y.1 ∨ z.2 = y.2 := by
      by_contra! h
      exact (only z hz y hsy h).elim (fun e => hzx e.1) (fun e => hzy e.1)
    rcases hx' with h | h <;> rcases hy' with h' | h'
    · exact (hxy.1 (h.symm.trans h')).elim
    · exact Or.inr (Or.inr (Or.inl (Prod.ext h h')))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext h' h)))
    · exact (hxy.2 (h.symm.trans h')).elim
  have hq (hp : p ∈ S) : q ∉ S := by
    intro hq
    exact (only p hp q hq hsep).elim (fun e => hx e.1) (fun e => hy e.1)
  let extra : R × C := if p ∈ S then p else q
  have hsub : S ⊆ ({x, y} : Finset (R × C)) ∪ {extra} := by
    intro z hz
    rcases hcorners z hz with e | e | e | e
    · simp [e]
    · simp [e]
    · have hp : p ∈ S := e ▸ hz
      simp [e, extra, hp]
    · have hp : p ∉ S := fun h => hq h (e ▸ hz)
      simp [e, extra, hp]
  calc
    _ ≤ (({x, y} : Finset (R × C)) ∪ {extra}).card := card_le_card hsub
    _ ≤ ({x, y} : Finset (R × C)).card + ({extra} : Finset (R × C)).card := card_union_le _ _
    _ ≤ 3 := by have h := card_insert_le x ({y} : Finset (R × C)); simp at h ⊢; omega

private theorem matching_cost_le {T M : Finset (R × C)} (hM : M.card ≤ 1) :
    T.card - 1 ≤ (T ∆ M).card := by
  have hsub : T ⊆ (T ∆ M) ∪ M := by
    intro x hx
    by_cases hm : x ∈ M
    · exact mem_union_right _ hm
    · exact mem_union_left _ (by simp [symmDiff_def, hx, hm])
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  omega

private theorem choose_mark (T : Finset (R × C)) :
    ∃ M ⊆ T, M.card ≤ 1 ∧ (T ∆ M).card = T.card - 1 := by
  classical
  by_cases ht : T.Nonempty
  · obtain ⟨x, hx⟩ := ht
    refine ⟨{x}, singleton_subset_iff.mpr hx, by simp, ?_⟩
    simp only [symmDiff_def, sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hx)]
    rw [Finset.sup_eq_union, union_empty]
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx), card_singleton]
  · obtain rfl := not_nonempty_iff_eq_empty.mp ht
    exact ⟨∅, empty_subset _, by simp, by simp⟩

private theorem report_iff (S : Finset (R × C)) (G : B → Finset (R × C)) (budget : ℕ) :
    HasReport S G budget ↔ ∑ b, ((S ∩ G b).card - 1) ≤ budget := by
  classical
  constructor
  · rintro ⟨M, hm, h⟩
    exact (sum_le_sum fun b _ => matching_cost_le (hm b).2).trans h
  · intro h
    choose M hsub hsize hcard using fun b => choose_mark (S ∩ G b)
    exact ⟨M, fun b => ⟨(hsub b).trans inter_subset_right, hsize b⟩, by simpa only [hcard] using h⟩

/-- A unique pair of cells on distinct rows and columns occurs in a unique indexed matching. -/
def Exceptional (S : Finset (R × C)) (G : B → Finset (R × C)) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, Apart x y ∧
    (∀ p ∈ S, ∀ q ∈ S, Apart p q → (p = x ∧ q = y) ∨ (p = y ∧ q = x)) ∧
    ∃! b, x ∈ G b ∧ y ∈ G b

omit [DecidableEq (R × C)] in
private theorem apart_ne {x y : R × C} (h : Apart x y) : x ≠ y :=
  fun e => h.1 (congrArg Prod.fst e)

private theorem pair_subset {T : Finset (R × C)} {x y : R × C} (hx : x ∈ T) (hy : y ∈ T) :
    ({x, y} : Finset (R × C)) ⊆ T := by
  intro p hp
  rcases mem_insert.mp hp with rfl | he
  · exact hx
  · simpa only [mem_singleton.mp he] using hy

/-- For budgets zero and one, a report exists precisely in the line case or the single
indexed pair case. In the latter case there can be at most three selected cells. -/
theorem low_error_iff (S : Finset (R × C)) (G : B → Finset (R × C)) (budget : ℕ)
    (hbudget : budget ≤ 1)
    (hmatch : ∀ b, ∀ x ∈ S ∩ G b, ∀ y ∈ S ∩ G b, x ≠ y → Apart x y)
    (hcover : ∀ x ∈ S, ∀ y ∈ S, Apart x y → ∃ b, x ∈ G b ∧ y ∈ G b) :
    HasReport S G budget ↔ OneLine S ∨ (budget = 1 ∧ S.card ≤ 3 ∧ Exceptional S G) := by
  classical
  rw [report_iff]
  let count (b : B) := (S ∩ G b).card - 1
  change (∑ b, count b) ≤ budget ↔ _
  have le_count {x y : R × C} {b : B} (hx : x ∈ S ∩ G b) (hy : y ∈ S ∩ G b)
      (hxy : Apart x y) : 1 ≤ count b := by
    have h := card_le_card (pair_subset hx hy)
    rw [card_pair (apart_ne hxy)] at h
    unfold count
    omega
  constructor
  · intro h
    by_cases hs : OneLine S
    · exact Or.inl hs
    · have hn := hs
      rw [line_iff] at hn
      push Not at hn
      obtain ⟨x, hx, y, hy, hab⟩ := hn
      obtain ⟨b, hbx, hby⟩ := hcover x hx y hy hab
      have hb := le_count (mem_inter.mpr ⟨hx, hbx⟩) (mem_inter.mpr ⟨hy, hby⟩) hab
      have hsingle (i : B) : count i ≤ ∑ b, count b :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      have htotal : ∑ b, count b = 1 := by
        have := hsingle b
        omega
      have hbudget' : budget = 1 := by omega
      have hzero (i : B) (hi : i ≠ b) : count i = 0 := by
        have hsum := sum_erase_add (univ : Finset B) count (mem_univ b)
        have hi' : i ∈ (univ : Finset B).erase b := mem_erase.mpr ⟨hi, mem_univ i⟩
        have hle : count i ≤ ∑ j ∈ (univ : Finset B).erase b, count j :=
          single_le_sum (fun _ _ => Nat.zero_le _) hi'
        omega
      have at_b {i : B} (hi : 1 ≤ count i) : i = b := by
        by_contra hn
        have := hzero i hn
        omega
      have hcap : (S ∩ G b).card ≤ 2 := by
        have := hsingle b
        change (S ∩ G b).card - 1 ≤ ∑ j, count j at this
        omega
      have heq := eq_of_subset_of_card_le (pair_subset
        (mem_inter.mpr ⟨hx,hbx⟩) (mem_inter.mpr ⟨hy,hby⟩))
        (by simpa only [card_pair (apart_ne hab)] using hcap)
      have only (p : R × C) (hp : p ∈ S) (q : R × C) (hq : q ∈ S) (hpq : Apart p q) :
          (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
        obtain ⟨i, hip, hiq⟩ := hcover p hp q hq hpq
        have hi := at_b (le_count (mem_inter.mpr ⟨hp, hip⟩) (mem_inter.mpr ⟨hq, hiq⟩) hpq)
        subst i
        have hp' : p ∈ ({x,y} : Finset (R × C)) := heq ▸ mem_inter.mpr ⟨hp,hip⟩
        have hq' : q ∈ ({x,y} : Finset (R × C)) := heq ▸ mem_inter.mpr ⟨hq,hiq⟩
        simp only [mem_insert, mem_singleton] at hp' hq'
        rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
        · exact (apart_ne hpq rfl).elim
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr ⟨rfl,rfl⟩
        · exact (apart_ne hpq rfl).elim
      refine Or.inr ⟨hbudget', one_pair_card S hx hy hab only, x, hx, y, hy, hab, only,
        b, ⟨hbx,hby⟩, ?_⟩
      intro i hi
      exact at_b (le_count (mem_inter.mpr ⟨hx,hi.1⟩) (mem_inter.mpr ⟨hy,hi.2⟩) hab)
  · rintro (hs | ⟨rfl, _, x, hx, y, hy, hab, only, b, hbx, huniq⟩)
    · have hzero (i : B) : count i = 0 := by
        have hcard : (S ∩ G i).card ≤ 1 := card_le_one_iff.mpr fun {p q} hp hq => by
          by_contra hn
          exact (line_iff S).mp hs p (mem_inter.mp hp).1 q (mem_inter.mp hq).1
            (hmatch i p hp q hq hn)
        unfold count
        omega
      simp [hzero]
    · have hother (i : B) (hi : i ≠ b) : count i = 0 := by
        have hcap : (S ∩ G i).card ≤ 1 := card_le_one_iff.mpr fun {p q} hp hq => by
          by_contra hn
          have hpa := mem_inter.mp hp
          have hqa := mem_inter.mp hq
          apply hi
          apply huniq
          rcases only p hpa.1 q hqa.1 (hmatch i p hp q hq hn) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨hpa.2,hqa.2⟩
          · exact ⟨hqa.2,hpa.2⟩
        unfold count
        omega
      have hsubset : S ∩ G b ⊆ ({x,y} : Finset (R × C)) := by
        intro p hp
        by_cases hpx : p = x
        · simp [hpx]
        · have hx' : x ∈ S ∩ G b := mem_inter.mpr ⟨hx,hbx.1⟩
          rcases only p (mem_inter.mp hp).1 x hx (hmatch b p hp x hx' hpx) with he | he
          · exact (hpx he.1).elim
          · simp [he.1]
      have hcap := card_le_card hsubset
      rw [card_pair (apart_ne hab)] at hcap
      rw [sum_eq_single b (fun i _ hi => hother i hi) (fun h => (h (mem_univ _)).elim)]
      unfold count
      omega

end D5.S3.Combinatorics.PermutationArrays.PairCoverGridErrors
