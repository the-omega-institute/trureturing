/- GID: D5/S0/Computability/GuardedRules/FiringSequences
   generality: G
   mirror-B: D5/B/S0/Computability/GuardedRules/FiringSequences
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One capacity per rule decides which words fire iff no rule can affect another guard. -/

import D5.S0.Computability.GuardedRules.Commutation
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.List.Permutation
import Mathlib.Data.Set.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENat
import Mathlib.Tactic.Ring

/-!
# Firing sequences of commuting guarded rules

A word in the names of the rules is firable from a state if each rule is enabled when its turn
comes. Let `maxFirings (r j) s` be the number of times rule `j` can fire from `s` on its own.

* `firable_iff_count_le` decides for which families these numbers describe the firable words, in the
  sense that a word is firable iff no letter occurs more often than its number allows. This holds
  iff the guard of each rule is at most the guard and the numerator of every other rule at each
  register that the other rule changes. By `Commutation.commute_iff` this is pairwise commutation
  when the displacements are nonzero and pairwise different.
* `maximal_firing_sequences` describes all maximal firing sequences of such a family.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.GuardedRules.FiringSequences

open D5.S0.Computability.GuardedRules.Commutation
open D5.S0.Computability.GuardedRules.Commutation.Rule

variable {I J : Type*}

/-- A finite word is firable from `s` if each letter in turn is enabled when it is reached. -/
def Firable (r : J → Rule I) : List J → (I →₀ ℕ) → Prop
  | [], _ => True
  | j :: w, s => (r j).d ≤ s ∧ Firable r w ((r j).T s)

/-- Apply the total maps along a finite word, from left to right. On a firable word this is the
state reached by firing the word. -/
noncomputable def run (r : J → Rule I) (w : List J) (s : I →₀ ℕ) : I →₀ ℕ :=
  w.foldl (fun t j => (r j).T t) s

/-- No rule is enabled at `s`. -/
def Halted (r : J → Rule I) (s : I →₀ ℕ) : Prop := ∀ j, ¬ (r j).d ≤ s

/-- A finite maximal firing sequence: a firable word after which no rule is enabled. -/
def IsMaximalWord (r : J → Rule I) (s : I →₀ ℕ) (w : List J) : Prop :=
  Firable r w s ∧ Halted r (run r w s)

/-- An infinite firing sequence: all its finite prefixes are firable. -/
def IsInfiniteFiring (r : J → Rule I) (s : I →₀ ℕ) (σ : ℕ → J) : Prop :=
  ∀ n, Firable r ((List.range n).map σ) s

open Classical in
/-- The number of times a rule can fire from `s` when nothing else happens: `0` if the rule is
disabled at `s`, `∞` if it is enabled and its displacement is nonnegative, and otherwise one more
than the minimum of `⌊(s i - d i) / (d i - a i)⌋` over the registers with `a i < d i`. -/
noncomputable def maxFirings (r : Rule I) (s : I →₀ ℕ) : ℕ∞ :=
  if ¬ r.d ≤ s then 0
  else if ∀ i, 0 ≤ r.disp i then ⊤
  else 1 + ⨅ i ∈ {i | r.disp i < 0}, (((s i - r.d i) / (-r.disp i).toNat : ℕ) : ℕ∞)

/-- The smallest quotient `⌊s i / d i⌋` over the registers `i` with `d i ≠ 0`. -/
noncomputable def firingCount (r : Rule I) (s : I →₀ ℕ) : ℕ :=
  ⨅ i : r.d.support, s i / r.d i

/-- **State equation.** The state reached by a firable word depends only on the letter counts:
it is the initial state plus the sum of the displacements, each taken as often as its rule
occurs. -/
theorem run_of_firable [DecidableEq J] {r : J → Rule I} {w : List J} {s : I →₀ ℕ}
    (hw : Firable r w s) (i : I) :
    (run r w s i : ℤ) = s i + ∑ᶠ j, (w.count j : ℤ) * (r j).disp i := by
  have h1 : (run r w s i : ℤ) = s i + (w.map fun j => (r j).disp i).sum := by
    induction w generalizing s with
    | nil => simp [run]
    | cons j w ih =>
      have h2 : run r (j :: w) s = run r w ((r j).T s) := rfl
      have h3 := hw.1 i
      have h4 : (r j).T s i = s i - (r j).d i + (r j).a i := by simp [T, hw.1]
      rw [h2, ih hw.2, h4, List.map_cons, List.sum_cons, disp]
      push_cast [Nat.cast_sub h3]
      ring
  rw [h1, Finset.sum_list_map_count, finsum_eq_sum_of_support_subset (s := w.toFinset)]
  · simp
  · intro j hj
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or, Nat.cast_eq_zero,
      List.count_eq_zero, not_not] at hj
    simpa using hj.1

/-! ### One rule at a time -/

private theorem exists_d_ne {r : Rule I} (hd : r.d ≠ 0) : ∃ i, r.d i ≠ 0 := by
  by_contra h
  push Not at h
  exact hd (Finsupp.ext h)

/-- For a nonzero guard, `firingCount r s` is the largest `n` with `n • d ≤ s`: a number `n` is at
most `firingCount r s` iff `n * d i ≤ s i` at every register. -/
theorem le_firingCount {r : Rule I} (hd : r.d ≠ 0) {s : I →₀ ℕ} {n : ℕ} :
    n ≤ firingCount r s ↔ ∀ i, n * r.d i ≤ s i := by
  obtain ⟨i0, hi0⟩ := exists_d_ne hd
  have : Nonempty r.d.support := ⟨⟨i0, Finsupp.mem_support_iff.2 hi0⟩⟩
  rw [firingCount, le_ciInf_iff (OrderBot.bddBelow _)]
  constructor
  · intro h i
    by_cases hi : r.d i = 0
    · simp [hi]
    · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hi)).1
        (h ⟨i, Finsupp.mem_support_iff.2 hi⟩)
  · rintro h ⟨i, hi⟩
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))).2 (h i)

private theorem succ_le_maxFirings {r : Rule I} {s : I →₀ ℕ} {n : ℕ} :
    ((n + 1 : ℕ) : ℕ∞) ≤ maxFirings r s ↔
      r.d ≤ s ∧ ∀ i, r.a i < r.d i → r.d i + n * (r.d i - r.a i) ≤ s i := by
  unfold maxFirings
  by_cases hs : r.d ≤ s
  · rw [ite_eq_right (not_not.2 hs)]
    by_cases h0 : ∀ i, 0 ≤ r.disp i
    · rw [ite_eq_left h0]
      simp only [le_top, true_iff]
      refine ⟨hs, fun i hi => ?_⟩
      have := h0 i
      simp only [disp] at this
      omega
    · rw [ite_eq_right h0, Nat.cast_add, Nat.cast_one, add_comm,
        ENat.add_le_add_iff_left ENat.one_ne_top]
      simp only [Set.mem_ofPred_eq, le_iInf_iff, Nat.cast_le, hs, true_and]
      refine forall_congr' fun i => ?_
      have e1 : r.disp i < 0 ↔ r.a i < r.d i := by simp only [disp]; omega
      have e2 : (-r.disp i).toNat = r.d i - r.a i := by simp only [disp]; omega
      rw [e1, e2]
      refine imp_congr_right fun hi => ?_
      rw [Nat.le_div_iff_mul_le (by omega)]
      have := hs i
      omega
  · rw [ite_eq_left hs]
    simp [hs]

private theorem one_le_maxFirings {r : Rule I} {s : I →₀ ℕ} :
    1 ≤ maxFirings r s ↔ r.d ≤ s := by
  have h := succ_le_maxFirings (r := r) (s := s) (n := 0)
  simp only [zero_add, Nat.cast_one, zero_mul, add_zero] at h
  rw [h]
  exact ⟨fun h => h.1, fun h => ⟨h, fun i _ => h i⟩⟩

private theorem maxFirings_eq_zero {r : Rule I} {s : I →₀ ℕ} :
    maxFirings r s = 0 ↔ ¬ r.d ≤ s := by
  rw [← one_le_maxFirings, Order.one_le_iff_ne_zero, not_not]

private theorem maxFirings_of_reduced {r : Rule I} (h : r.Reduced) (hd : r.d ≠ 0) (s : I →₀ ℕ) :
    maxFirings r s = (firingCount r s : ℕ∞) := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [Nat.cast_le]
  rcases n with _ | n
  · simp
  · rw [succ_le_maxFirings, le_firingCount hd]
    have e : ∀ i, (n + 1) * r.d i = r.d i + n * r.d i := fun i => by ring
    constructor
    · rintro ⟨h1, h2⟩ i
      rcases Nat.mul_eq_zero.1 (h i) with h3 | h3
      · by_cases h4 : r.d i = 0
        · simp [h4]
        · have := h2 i (by omega)
          rw [h3, Nat.sub_zero] at this
          rw [e]; exact this
      · simp [h3]
    · intro h1
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · have := h1 i
        rw [e] at this
        omega
      · have := h1 i
        rw [(Nat.mul_eq_zero.1 (h i)).resolve_right (by omega), Nat.sub_zero, ← e]
        exact this

/-- The number of possible firings from `s` is the smallest quotient `⌊s i / d i⌋` over the
registers of the guard, for every state `s`, iff the rule is reduced and its guard is nonzero. -/
theorem maxFirings_eq_firingCount (r : Rule I) :
    (∀ s, maxFirings r s = (firingCount r s : ℕ∞)) ↔ r.Reduced ∧ r.d ≠ 0 := by
  refine ⟨fun h => ?_, fun h => maxFirings_of_reduced h.1 h.2⟩
  have hd : r.d ≠ 0 := by
    intro hd
    have h1 : (1 : ℕ∞) ≤ maxFirings r 0 := one_le_maxFirings.2 hd.le
    have h2 : firingCount r 0 = 0 := by simp [firingCount]
    rw [h 0, h2] at h1
    simp at h1
  refine ⟨fun i => ?_, hd⟩
  -- from `d + (d - a)` the rule fires twice
  have h1 : ((1 + 1 : ℕ) : ℕ∞) ≤ maxFirings r (r.d + (r.d - r.a)) :=
    succ_le_maxFirings.2 ⟨le_self_add, fun i _ => by simp⟩
  rw [h, Nat.cast_le, le_firingCount hd] at h1
  have h2 := h1 i
  simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h2
  rw [Nat.mul_eq_zero]
  omega

private theorem maxFirings_self {r : Rule I} {s : I →₀ ℕ} (hs : r.d ≤ s) :
    maxFirings r (r.T s) + 1 = maxFirings r s := by
  have hT : ∀ i, r.T s i = s i - r.d i + r.a i := fun i => by simp [T, hs]
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rcases n with _ | _ | n
  · simp
  · simp [one_le_maxFirings, hs]
  · have e0 : ((n + 1 + 1 : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) + 1 := by push_cast; rfl
    rw [succ_le_maxFirings (n := n + 1), e0, ENat.add_le_add_iff_right ENat.one_ne_top,
      succ_le_maxFirings]
    have e : ∀ i, (n + 1) * (r.d i - r.a i) = n * (r.d i - r.a i) + (r.d i - r.a i) :=
      fun i => by ring
    constructor
    · rintro ⟨-, h2⟩
      refine ⟨hs, fun i hi => ?_⟩
      have := h2 i hi
      have := hs i
      rw [hT] at *
      rw [e]
      omega
    · rintro ⟨-, h2⟩
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · have := hs i
        rw [hT]
        by_cases hi : r.a i < r.d i
        · have := h2 i hi
          rw [e] at this
          omega
        · omega
      · have := h2 i hi
        have := hs i
        rw [hT]
        rw [e] at *
        omega

/-- Neither rule can enable or disable the other. -/
private def Indep (r r' : Rule I) : Prop :=
  (∀ i, r.a i ≠ r.d i → r'.d i ≤ r.a i ∧ r'.d i ≤ r.d i) ∧
    ∀ i, r'.a i ≠ r'.d i → r.d i ≤ r'.a i ∧ r.d i ≤ r'.d i

private theorem pairwise_indep {r : J → Rule I}
    (h : Pairwise fun j t => ∀ i, (r j).disp i ≠ 0 → (r t).d i ≤ min ((r j).a i) ((r j).d i)) :
    Pairwise fun j t => Indep (r j) (r t) := by
  intro j t hjt
  have e1 : ∀ (q : Rule I) (i : I), q.disp i ≠ 0 ↔ q.a i ≠ q.d i := fun q i => by
    simp only [disp]; omega
  have h1 := h hjt
  have h2 := h hjt.symm
  simp only [e1, le_min_iff] at h1 h2
  exact ⟨h1, h2⟩

/-- If firing `r` never changes whether `r'` is enabled, then the guard of `r'` is at most the guard
and the numerator of `r` wherever `r` changes the state. -/
private theorem guard_le_of_stable {r r' : Rule I}
    (h : ∀ s, r.d ≤ s → (r'.d ≤ r.T s ↔ r'.d ≤ s)) (i : I) (hi : r.a i ≠ r.d i) :
    r'.d i ≤ r.a i ∧ r'.d i ≤ r.d i := by
  have hT : ∀ s, r.d ≤ s → ∀ i, r.T s i = s i - r.d i + r.a i := fun s hs i => by simp [T, hs]
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hs : r.d ≤ r.d ⊔ r'.d := le_sup_left
    have h3 := (h _ hs).2 le_sup_right i
    rw [hT _ hs, Finsupp.sup_apply] at h3
    omega
  · have hs : r.d ≤ (r.a ⊔ r'.d) - r.a + r.d := le_add_self
    have h3 := (h _ hs).1 (fun l => by
      rw [hT _ hs]
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply]
      omega) i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.sup_apply] at h3
    omega

private theorem maxFirings_other {r r' : Rule I} (h : Indep r r') {s : I →₀ ℕ} (hs : r.d ≤ s) :
    maxFirings r' (r.T s) = maxFirings r' s := by
  have hT : ∀ i, r.T s i = s i - r.d i + r.a i := fun i => by simp [T, hs]
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rcases n with _ | n
  · simp
  · rw [succ_le_maxFirings, succ_le_maxFirings]
    refine and_congr (forall_congr' fun i => ?_)
      (forall_congr' fun i => imp_congr_right fun hi => ?_)
    all_goals
      have h1 := h.1 i
      have h2 := h.2 i
      have := hs i
      rw [hT]
      omega

/-! ### Words and letter counts -/

section Count

variable [DecidableEq J]

private theorem firable_iff_of_indep {r : J → Rule I}
    (hI : Pairwise fun j t => Indep (r j) (r t)) (w : List J) (s : I →₀ ℕ) :
    Firable r w s ↔ ∀ j, (w.count j : ℕ∞) ≤ maxFirings (r j) s := by
  induction w generalizing s with
  | nil => simp [Firable]
  | cons j w ih =>
    rw [Firable, ih]
    constructor
    · rintro ⟨hs, h⟩ t
      by_cases ht : j = t
      · subst ht
        rw [List.count_cons_self, Nat.cast_add, Nat.cast_one, ← maxFirings_self hs]
        exact add_le_add_left (h _) 1
      · rw [List.count_cons_of_ne ht, ← maxFirings_other (hI ht) hs]
        exact h t
    · intro h
      have hj := h j
      rw [List.count_cons_self, Nat.cast_add, Nat.cast_one] at hj
      have hs : (r j).d ≤ s := one_le_maxFirings.1 (le_trans le_add_self hj)
      refine ⟨hs, fun t => ?_⟩
      by_cases ht : j = t
      · subst ht
        rw [← maxFirings_self hs] at hj
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 hj
      · rw [maxFirings_other (hI ht) hs, ← List.count_cons_of_ne ht]
        exact h t

private theorem maxFirings_run {r : J → Rule I}
    (hI : Pairwise fun j t => Indep (r j) (r t)) (w : List J) (s : I →₀ ℕ)
    (hw : Firable r w s) (t : J) :
    maxFirings (r t) (run r w s) + w.count t = maxFirings (r t) s := by
  induction w generalizing s with
  | nil => simp [run]
  | cons j w ih =>
    have h1 := ih _ hw.2
    have h2 : run r (j :: w) s = run r w ((r j).T s) := rfl
    rw [h2]
    by_cases ht : j = t
    · subst ht
      rw [List.count_cons_self, Nat.cast_add, Nat.cast_one, ← add_assoc, h1, maxFirings_self hw.1]
    · rw [List.count_cons_of_ne ht, h1, maxFirings_other (hI ht) hw.1]

omit [DecidableEq J] in
private theorem halted_iff {r : J → Rule I} {s : I →₀ ℕ} :
    Halted r s ↔ ∀ j, maxFirings (r j) s = 0 :=
  forall_congr' fun _ => maxFirings_eq_zero.symm

private theorem maximal_iff_of_indep {r : J → Rule I}
    (hI : Pairwise fun j t => Indep (r j) (r t)) (w : List J) (s : I →₀ ℕ) :
    IsMaximalWord r s w ↔ ∀ j, (w.count j : ℕ∞) = maxFirings (r j) s := by
  constructor
  · rintro ⟨h1, h2⟩ j
    rw [← maxFirings_run hI w s h1 j, halted_iff.1 h2 j, zero_add]
  · intro h
    have h1 : Firable r w s := (firable_iff_of_indep hI w s).2 fun j => (h j).le
    refine ⟨h1, halted_iff.2 fun j => ?_⟩
    have h2 := maxFirings_run hI w s h1 j
    rw [← h j] at h2
    have h3 : maxFirings (r j) (run r w s) + w.count j ≤ 0 + w.count j := by rw [h2, zero_add]
    exact nonpos_iff_eq_zero.1 ((ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).1 h3)

end Count

/-! ### Words with prescribed letter counts -/

section Words

variable [DecidableEq J]

private noncomputable def wordsOf (m : Multiset J) : Finset (List J) :=
  m.toList.permutations.toFinset

private theorem mem_wordsOf {m : Multiset J} {w : List J} :
    w ∈ wordsOf m ↔ (w : Multiset J) = m := by
  rw [wordsOf, List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, Multiset.coe_toList]

private theorem card_wordsOf (n : ℕ) (m : Multiset J) (hn : m.card = n) (S : Finset J)
    (hS : m.toFinset ⊆ S) :
    (wordsOf m).card * ∏ j ∈ S, (m.count j).factorial = n.factorial := by
  induction n generalizing m with
  | zero =>
    obtain rfl := Multiset.card_eq_zero.1 hn
    have h1 : wordsOf (0 : Multiset J) = {[]} := by
      ext w; simp [mem_wordsOf]
    simp [h1]
  | succ n ih =>
    have hdecomp : wordsOf m =
        m.toFinset.biUnion fun z => (wordsOf (m.erase z)).image (List.cons z) := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_image, mem_wordsOf, Multiset.mem_toFinset]
      constructor
      · rintro rfl
        cases w with
        | nil => simp at hn
        | cons z w => exact ⟨z, by simp, w, by simp, rfl⟩
      · rintro ⟨z, hz, v, hv, rfl⟩
        rw [← Multiset.cons_coe, hv, Multiset.cons_erase hz]
    have hcard : (wordsOf m).card = ∑ z ∈ m.toFinset, (wordsOf (m.erase z)).card := by
      rw [hdecomp, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun z _ =>
          Finset.card_image_of_injective _ (List.cons_injective)
      · intro z _ z' _ hzz
        rw [Function.onFun, Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨v', -, h3⟩ := Finset.mem_image.1 h2
        exact hzz (List.cons.inj h3).1.symm
    have hz : ∀ z ∈ m.toFinset, (wordsOf (m.erase z)).card *
        ∏ j ∈ S, (m.count j).factorial = n.factorial * m.count z := by
      intro z hz
      have hzm := Multiset.mem_toFinset.1 hz
      have h1 := ih (m.erase z) (by rw [Multiset.card_erase_of_mem hzm, hn]; rfl)
        (fun j hj => hS (Multiset.mem_toFinset.2
          (Multiset.mem_of_mem_erase (Multiset.mem_toFinset.1 hj))))
      rw [← h1, mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase S _ (hS hz), ← Finset.mul_prod_erase S _ (hS hz),
        Multiset.count_erase_self]
      have h2 : 0 < m.count z := Multiset.count_pos.2 hzm
      have h3 : ∏ j ∈ S.erase z, ((m.erase z).count j).factorial =
          ∏ j ∈ S.erase z, (m.count j).factorial :=
        Finset.prod_congr rfl fun j hj => by
          rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hj)]
      rw [h3, ← Nat.mul_factorial_pred h2.ne']
      ring
    rw [hcard, Finset.sum_mul, Finset.sum_congr rfl hz, ← Finset.mul_sum,
      Multiset.toFinset_sum_count_eq, hn, Nat.factorial_succ, mul_comm]

end Words

/-! ### Sums of capacities, and existence of maximal sequences -/

open Classical in
private theorem hasSum_enat (f : J → ℕ∞) : HasSum f (⨆ F : Finset J, ∑ j ∈ F, f j) :=
  hasSum_of_isLUB _ isLUB_iSup

private theorem sum_le_tsum_enat (f : J → ℕ∞) (F : Finset J) : ∑ j ∈ F, f j ≤ ∑' j, f j := by
  rw [(hasSum_enat f).tsum_eq]
  exact le_iSup (fun F : Finset J => ∑ j ∈ F, f j) F

private theorem le_tsum_enat (f : J → ℕ∞) (j : J) : f j ≤ ∑' j, f j := by
  simpa using sum_le_tsum_enat f {j}

private theorem finite_of_tsum_enat {f : J → ℕ∞} (h : ∑' j, f j ≠ ⊤) :
    {j | f j ≠ 0}.Finite := by
  by_contra hinf
  apply h
  rw [ENat.eq_top_iff_forall_ge]
  intro m
  obtain ⟨F, hF, hm⟩ := Set.Infinite.exists_subset_card_eq hinf m
  calc (m : ℕ∞) = ∑ j ∈ F, 1 := by simp [hm]
    _ ≤ ∑ j ∈ F, f j := Finset.sum_le_sum fun j hj => Order.one_le_iff_ne_zero.2 (hF hj)
    _ ≤ _ := sum_le_tsum_enat f F

/-- For every family of rules and every state, some maximal firing sequence, finite or infinite,
starts at that state. -/
theorem exists_maximalWord_or_infiniteFiring (r : J → Rule I) (s : I →₀ ℕ) :
    (∃ w, IsMaximalWord r s w) ∨ ∃ σ, IsInfiniteFiring r s σ := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hstep : ∀ w, Firable r w s → ∃ j, (r j).d ≤ run r w s := by
    intro w hw
    by_contra h
    push Not at h
    exact h1 w ⟨hw, h⟩
  have hne : ∀ t : I →₀ ℕ, ∃ j, (∃ j', (r j').d ≤ t) → (r j).d ≤ t := by
    intro t
    by_cases h : ∃ j', (r j').d ≤ t
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · obtain ⟨j, -⟩ := hstep [] trivial
      exact ⟨j, fun h' => absurd h' h⟩
  choose c hc using hne
  let st : ℕ → I →₀ ℕ := fun n => Nat.rec s (fun _ t => (r (c t)).T t) n
  have firable_append : ∀ (w : List J) (j : J) (t : I →₀ ℕ), Firable r w t →
      (r j).d ≤ run r w t → Firable r (w ++ [j]) t := by
    intro w
    induction w with
    | nil => exact fun j t _ h => ⟨h, trivial⟩
    | cons a w ih => exact fun j t h h' => ⟨h.1, ih j _ h.2 h'⟩
  have key : ∀ n, Firable r ((List.range n).map fun m => c (st m)) s ∧
      run r ((List.range n).map fun m => c (st m)) s = st n := by
    intro n
    induction n with
    | zero => exact ⟨trivial, rfl⟩
    | succ n ih =>
      rw [List.range_succ, List.map_append]
      have h3 := hstep _ ih.1
      rw [ih.2] at h3
      refine ⟨firable_append _ _ _ ih.1 ?_, ?_⟩
      · rw [ih.2]
        exact hc _ h3
      · rw [run, List.foldl_append]
        change (r (c (st n))).T (run r _ s) = st (n + 1)
        rw [ih.2]
  exact h2 (fun m => c (st m)) fun n => (key n).1

/-! ### The firing sequences of a commuting family -/

section Family

variable {r : J → Rule I}

/-- For a family of guarded rules, the following are equivalent. A finite word is firable from a
state `s` iff each rule `j` occurs at most `maxFirings (r j) s` times in it, for all words and all
states. For any two different indices `j` and `t`, the guard of rule `t` is at most both the
numerator and the guard of rule `j` at every register that rule `j` changes.

When the displacements are nonzero and pairwise different, `commute_iff` says that the second
condition holds iff the total maps commute pairwise. -/
theorem firable_iff_count_le [DecidableEq J] (r : J → Rule I) :
    (∀ s w, Firable r w s ↔ ∀ j, (w.count j : ℕ∞) ≤ maxFirings (r j) s) ↔
      Pairwise fun j t => ∀ i, (r j).disp i ≠ 0 → (r t).d i ≤ min ((r j).a i) ((r j).d i) := by
  refine ⟨fun h j t hjt i hi => ?_, fun h s w => firable_iff_of_indep (pairwise_indep h) w s⟩
  rw [le_min_iff]
  refine guard_le_of_stable (r := r j) (r' := r t) (fun s hs => ?_) i
    (by simp only [disp] at hi; omega)
  -- compare the words `j t` and `t`
  have h1 : Firable r [j, t] s ↔ (r t).d ≤ (r j).T s := by simp [Firable, hs]
  have h2 : Firable r [t] s ↔ (r t).d ≤ s := by simp [Firable]
  rw [← h1, ← h2, h s, h s]
  refine forall_congr' fun l => ?_
  by_cases hl : l = j
  · subst hl
    have h3 : (1 : ℕ∞) ≤ maxFirings (r l) s := one_le_maxFirings.2 hs
    simp [hjt.symm, h3]
  · simp [List.count_cons, Ne.symm hl]

open Nat in
/-- For any two different indices `j` and `t`, let the guard of rule `t` be at most both the
numerator and the guard of rule `j` at every register that rule `j` changes. Pairwise commuting
rules with nonzero, pairwise different displacements have this property by `commute_iff`. Let `K` be
the sum of the capacities `k_j = maxFirings (r j) s`.

If `K` is finite, no firing sequence from `s` is infinite, the maximal ones are exactly the words in
which each `j` occurs `k_j` times, there are `K! / ∏ k_j!` of them (stated without division), and
each has length `K` and ends in the state `s + ∑ k_j (a_j - d_j)`.

If `K` is infinite, no finite firing sequence from `s` is maximal, and an infinite one exists. -/
theorem maximal_firing_sequences [DecidableEq J]
    (h : Pairwise fun j t => ∀ i, (r j).disp i ≠ 0 → (r t).d i ≤ min ((r j).a i) ((r j).d i))
    (s : I →₀ ℕ) :
    (∑' j, maxFirings (r j) s ≠ ⊤ →
      (¬ ∃ σ, IsInfiniteFiring r s σ) ∧
      (∀ w, IsMaximalWord r s w ↔ ∀ j, (w.count j : ℕ∞) = maxFirings (r j) s) ∧
      {w | IsMaximalWord r s w}.ncard * ∏ᶠ j, (maxFirings (r j) s).toNat ! =
        (∑' j, maxFirings (r j) s).toNat ! ∧
      ∀ w, IsMaximalWord r s w → (w.length : ℕ∞) = ∑' j, maxFirings (r j) s ∧
        ∀ i, (run r w s i : ℤ) =
          s i + ∑ᶠ j, ((maxFirings (r j) s).toNat : ℤ) * (r j).disp i) ∧
    (∑' j, maxFirings (r j) s = ⊤ →
      (∀ w, ¬ IsMaximalWord r s w) ∧ ∃ σ, IsInfiniteFiring r s σ) := by
  have hI := pairwise_indep h
  clear h
  refine ⟨fun hK => ?_, fun hK => ?_⟩
  · have hmax := fun w => maximal_iff_of_indep hI w s
    have hfin := finite_of_tsum_enat hK
    have hk : ∀ j, maxFirings (r j) s ≠ ⊤ := fun j h =>
      hK (top_le_iff.1 (h ▸ le_tsum_enat (fun j => maxFirings (r j) s) j))
    have hk' : ∀ j, (((maxFirings (r j) s).toNat : ℕ) : ℕ∞) = maxFirings (r j) s := fun j =>
      ENat.natCast_toNat_eq_self.2 (hk j)
    have hlen : ∀ w : List J, (w.length : ℕ∞) = ∑ j ∈ w.toFinset, (w.count j : ℕ∞) := fun w => by
      rw [← List.sum_toFinset_count_eq_length, Nat.cast_sum]
    -- the multiset with the prescribed counts
    let κ : J →₀ ℕ := ⟨hfin.toFinset, fun j => (maxFirings (r j) s).toNat, fun j => by
      simp [ENat.toNat_eq_zero, hk j]⟩
    have hκ : ∀ j, κ j = (maxFirings (r j) s).toNat := fun _ => rfl
    let m : Multiset J := Finsupp.toMultiset κ
    have hm : ∀ j, m.count j = (maxFirings (r j) s).toNat := fun j => by
      rw [Finsupp.count_toMultiset, hκ]
    have hset : {w | IsMaximalWord r s w} = (wordsOf m : Set (List J)) := by
      ext w
      rw [Set.mem_ofPred_eq, hmax, Finset.mem_coe, mem_wordsOf, Multiset.ext]
      refine forall_congr' fun j => ?_
      rw [Multiset.coe_count, hm, ← hk' j, Nat.cast_inj, ENat.toNat_natCast]
    have hsum : ∑' j, maxFirings (r j) s = ((m.card : ℕ) : ℕ∞) := by
      rw [tsum_eq_sum (s := hfin.toFinset) (fun j hj => by simpa using hj),
        Finsupp.card_toMultiset, Finsupp.sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => (hk' j).symm
    refine ⟨?_, hmax, ?_, fun w hw => ⟨?_, fun i => ?_⟩⟩
    · rintro ⟨σ, hσ⟩
      have h1 := (firable_iff_of_indep hI _ s).1 (hσ (m.card + 1))
      have h2 : ((m.card + 1 : ℕ) : ℕ∞) ≤ m.card := by
        calc ((m.card + 1 : ℕ) : ℕ∞) = (((List.range (m.card + 1)).map σ).length : ℕ∞) := by simp
          _ ≤ ∑ j ∈ ((List.range (m.card + 1)).map σ).toFinset, maxFirings (r j) s := by
            rw [hlen]; exact Finset.sum_le_sum fun j _ => h1 j
          _ ≤ ∑' j, maxFirings (r j) s := sum_le_tsum_enat _ _
          _ = m.card := hsum
      have h3 : m.card + 1 ≤ m.card := by exact_mod_cast h2
      omega
    · rw [hset, Set.ncard_coe_finset, hsum, ENat.toNat_natCast,
        finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
      · rw [← card_wordsOf m.card m rfl hfin.toFinset]
        · simp only [hm]
        · intro j hj
          have h1 := Multiset.count_ne_zero.2 (Multiset.mem_toFinset.1 hj)
          rw [hm] at h1
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          intro h2
          exact h1 (by simp [h2])
      · intro j hj
        simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
        intro h2
        exact hj (by simp [h2])
    · have h1 := (hmax w).1 hw
      rw [hlen, tsum_eq_sum (s := w.toFinset)]
      · exact Finset.sum_congr rfl fun j _ => h1 j
      · intro j hj
        rw [← h1 j, List.count_eq_zero_of_not_mem (fun h => hj (List.mem_toFinset.2 h)),
          Nat.cast_zero]
    · have h1 := (hmax w).1 hw
      rw [run_of_firable hw.1]
      simp only [← h1, ENat.toNat_natCast]
  · have h : ∀ w, ¬ IsMaximalWord r s w := by
      intro w hw
      have h1 := (maximal_iff_of_indep hI w s).1 hw
      rw [tsum_eq_sum (s := w.toFinset)] at hK
      · simp only [← h1, ← Nat.cast_sum] at hK
        exact ENat.natCast_ne_top _ hK
      · intro j hj
        rw [← h1 j, List.count_eq_zero_of_not_mem (fun h => hj (List.mem_toFinset.2 h)),
          Nat.cast_zero]
    exact ⟨h, (exists_maximalWord_or_infiniteFiring r s).resolve_left fun ⟨w, hw⟩ => h w hw⟩

end Family

end D5.S0.Computability.GuardedRules.FiringSequences
