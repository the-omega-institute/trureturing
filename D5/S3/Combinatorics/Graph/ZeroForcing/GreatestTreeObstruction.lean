/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.BigOperators]
   utility: none
   digest: Coefficientwise domination among trees with a fixed order and leaf count. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation
import D5.S3.Combinatorics.Graph.ZeroForcing.SpiderAndDoubleCenter
import D5.S3.Combinatorics.Graph.ZeroForcing.SpiderConnectedForcing
import D5.S3.Combinatorics.Graph.ZeroForcing.TreeBranchCore
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import OmegaBuild.Commands

/-! Coefficientwise domination for the connected zero forcing polynomial of a tree. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction

open SimpleGraph Finset Polynomial
open ConnectedForcingCrossingRefutation

/-- At the stated threshold, every tree admits a competitor with a larger coefficient. -/
def claim : Prop :=
  ∀ (p n : ℕ), 5 ≤ p → p * p.choose 2 + 1 ≤ n →
    ∀ (V : Type) [Fintype V] (T : SimpleGraph V),
      T.IsTree → Fintype.card V = n → leafCount T = p →
      ∃ (W : Type) (_ : Fintype W) (U : SimpleGraph W),
        U.IsTree ∧ Fintype.card W = n ∧ leafCount U = p ∧
          ∃ i : ℕ, coefficient T i < coefficient U i

private theorem sum_split_two {p : ℕ} (a : Fin p → ℕ) {i j : Fin p} (hij : i ≠ j) :
    (∑ t, a t) = a i + a j + ∑ t ∈ (univ.erase i).erase j, a t := by
  rw [add_assoc, add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩),
    add_sum_erase _ _ (mem_univ i)]

private theorem prod_split_two {p : ℕ} (a : Fin p → ℕ) {i j : Fin p} (hij : i ≠ j) :
    (∏ t, a t) = a i * a j * ∏ t ∈ (univ.erase i).erase j, a t := by
  rw [mul_assoc, mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩),
    mul_prod_erase _ _ (mem_univ i)]

/-- A maximal positive integer product under a sum budget uses the full budget,
and its factors differ by at most one. -/
private theorem exists_balanced_product {p L : ℕ} (hp : 0 < p) (hL : p ≤ L) :
    ∃ a : Fin p → ℕ, (∀ i, 0 < a i) ∧ (∑ i, a i) = L ∧
      (∀ i j, a i ≤ a j + 1) ∧
      ∀ b : Fin p → ℕ, (∀ i, 0 < b i) → (∑ i, b i) ≤ L → (∏ i, b i) ≤ ∏ i, a i := by
  classical
  let budget := (Fintype.piFinset fun _ : Fin p => range (L + 1)).filter
    fun a => (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ L
  have hb (a : Fin p → ℕ) :
      a ∈ budget ↔ (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ L := by
    simp only [budget, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨And.right, fun ha => ⟨fun i => ?_, ha⟩⟩
    have hi := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hnonempty : budget.Nonempty := ⟨fun _ => 1, (hb _).mpr ⟨by simp, by simpa⟩⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image budget (fun a => ∏ i, a i) hnonempty
  have hapos := ((hb a).mp ha).1
  have hasum := ((hb a).mp ha).2
  refine ⟨a, hapos, le_antisymm hasum ?_, ?_, fun b hbp hbs => hmax b ((hb b).mpr ⟨hbp, hbs⟩)⟩
  · by_contra! hlt
    let i : Fin p := ⟨0, hp⟩
    let b := Function.update a i (a i + 1)
    have hb0 : b i = a i + 1 := by simp [b]
    have hbrest : ∀ t ∈ univ.erase i, b t = a t := by
      intro t ht
      simp [b, (mem_erase.mp ht).1]
    have hbp (t : Fin p) : 0 < b t := by
      by_cases hti : t = i
      · subst t
        omega
      · rw [hbrest t (mem_erase.mpr ⟨hti, mem_univ t⟩)]
        exact hapos t
    have hbs : (∑ t, b t) ≤ L := by
      have hsum : (∑ t, b t) = (∑ t, a t) + 1 := by
        rw [← sum_erase_add univ b (mem_univ i), sum_congr rfl hbrest, hb0, ← add_assoc,
          sum_erase_add univ a (mem_univ i)]
      omega
    have hle := hmax b ((hb b).mpr ⟨hbp, hbs⟩)
    have hprod : 0 < ∏ t ∈ univ.erase i, a t := prod_pos fun t _ => hapos t
    rw [← mul_prod_erase univ b (mem_univ i), ← mul_prod_erase univ a (mem_univ i),
      prod_congr rfl hbrest, hb0] at hle
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (a i)) hprod)) hle
  · intro i j
    by_contra! hgap
    have hij : i ≠ j := by rintro rfl; omega
    let b := Function.update (Function.update a i (a i - 1)) j (a j + 1)
    have hbi : b i = a i - 1 := by simp [b, hij]
    have hbj : b j = a j + 1 := by simp [b]
    have hbrest : ∀ t ∈ (univ.erase i).erase j, b t = a t := by
      intro t ht
      simp [b, (mem_erase.mp ht).1, (mem_erase.mp (mem_erase.mp ht).2).1]
    have hbp (t : Fin p) : 0 < b t := by
      by_cases hti : t = i
      · subst t
        omega
      by_cases htj : t = j
      · subst t
        omega
      rw [hbrest t (mem_erase.mpr ⟨htj, mem_erase.mpr ⟨hti, mem_univ t⟩⟩)]
      exact hapos t
    have hbs : (∑ t, b t) ≤ L := by
      calc
        (∑ t, b t) = ∑ t, a t := by
          rw [sum_split_two b hij, sum_split_two a hij, sum_congr rfl hbrest, hbi, hbj]
          have hsum : a i - 1 + (a j + 1) = a i + a j := by omega
          rw [hsum]
        _ ≤ L := hasum
    have hle := hmax b ((hb b).mpr ⟨hbp, hbs⟩)
    rw [prod_split_two b hij, prod_split_two a hij, prod_congr rfl hbrest, hbi, hbj] at hle
    have hprod : 0 < ∏ t ∈ (univ.erase i).erase j, a t := prod_pos fun t _ => hapos t
    have hmul : a i * a j < (a i - 1) * (a j + 1) := by
      have hs : a i - 1 + 1 = a i := by omega
      calc
        a i * a j = (a i - 1) * a j + a j := by
          conv_lhs => rw [← hs]
          rw [add_mul, one_mul]
        _ < (a i - 1) * a j + (a i - 1) := Nat.add_lt_add_left (by omega) _
        _ = (a i - 1) * (a j + 1) := by rw [mul_add, mul_one]
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hmul hprod)) hle

private def PrefixLegal {p : ℕ} (f : Fin p → ℕ) : Prop :=
  ∀ i j, f i = 0 → f j = 0 → i = j

private def prefixChoices {p : ℕ} (c : Fin p → ℕ) : Finset (Fin p → ℕ) :=
  Fintype.piFinset fun i => range (c i)

open Classical in
private theorem prefix_count_bad_mul_le {p s : ℕ} (c : Fin p → ℕ)
    (hc : ∀ i, s ≤ c i) :
    s ^ 2 * ((prefixChoices c).filter fun f => ¬ PrefixLegal f).card ≤
      p.choose 2 * ∏ i, c i := by
  classical
  let pairs := (univ : Finset (Fin p)).powersetCard 2
  let fixed (J : Finset (Fin p)) :=
    Fintype.piFinset fun i => if i ∈ J then ({0} : Finset ℕ) else range (c i)
  have hsub : ((prefixChoices c).filter fun f => ¬ PrefixLegal f) ⊆ pairs.biUnion fixed := by
    intro f hf
    obtain ⟨hf, hn⟩ := mem_filter.mp hf
    unfold PrefixLegal at hn
    push Not at hn
    obtain ⟨i, j, hi, hj, hij⟩ := hn
    refine mem_biUnion.mpr ⟨{i, j}, ?_, ?_⟩
    · simp [pairs, mem_powersetCard, card_pair hij]
    · simp only [fixed, Fintype.mem_piFinset]
      intro t
      by_cases ht : t ∈ ({i, j} : Finset (Fin p))
      · rw [ite_eq_left ht, mem_singleton]
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hi
        · exact hj
      · rw [ite_eq_right ht]
        exact Fintype.mem_piFinset.mp hf t
  have hfixed (J : Finset (Fin p)) (hJ : J ∈ pairs) :
      s ^ 2 * (fixed J).card ≤ ∏ i, c i := by
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hJ).2
    have hcard : (fixed {i, j}).card = ∏ t ∈ (univ.erase i).erase j, c t := by
      rw [Fintype.card_piFinset]
      let d (t : Fin p) := (if t ∈ ({i, j} : Finset (Fin p)) then ({0} : Finset ℕ)
        else range (c t)).card
      change (∏ t, d t) = _
      rw [prod_split_two d hij]
      simp only [d, mem_insert, mem_singleton, true_or, or_true, ite_true, card_singleton,
        one_mul]
      apply prod_congr rfl
      intro t ht
      have htj := (mem_erase.mp ht).1
      have hti := (mem_erase.mp (mem_erase.mp ht).2).1
      simp [hti, htj]
    rw [hcard, prod_split_two c hij, pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hc i) (hc j))
  calc
    _ ≤ s ^ 2 * (pairs.biUnion fixed).card := Nat.mul_le_mul_left _ (card_le_card hsub)
    _ ≤ s ^ 2 * ∑ J ∈ pairs, (fixed J).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ J ∈ pairs, s ^ 2 * (fixed J).card := mul_sum _ _ _
    _ ≤ ∑ _ ∈ pairs, ∏ i, c i := sum_le_sum hfixed
    _ = _ := by simp [pairs, card_powersetCard]

open Classical in
private theorem balanced_prefix_choices_dominate {p n : ℕ} (hp : 5 ≤ p)
    (hn : p * p.choose 2 + 1 ≤ n) :
    ∃ c : Fin p → ℕ, (∀ j, 2 ≤ c j) ∧ (∑ j, c j) = n + p - 1 ∧
      (∀ i j, c i ≤ c j + 1) ∧
      ∀ a : Fin p → ℕ, (∀ j, 0 < a j) → (∑ j, a j) ≤ n + p - 2 →
        (∏ j, a j) < ((prefixChoices c).filter fun f => PrefixLegal f).card := by
  classical
  let B := p.choose 2
  let L := n + p - 2
  change p * B + 1 ≤ n at hn
  have hB : 0 < B := Nat.choose_pos (by omega)
  have hL : p ≤ L := by
    dsimp [L]
    have hBp : p ≤ p * B := Nat.le_mul_of_pos_right p hB
    omega
  obtain ⟨a, ha, hasum, habalance, hamax⟩ := exists_balanced_product (by omega) hL
  obtain ⟨i, -, hi⟩ := exists_min_image (univ : Finset (Fin p)) a
    ⟨⟨0, by omega⟩, mem_univ _⟩
  have hLlarge : p * (B + 1) ≤ L + 1 := by
    dsimp [L]
    rw [mul_add, mul_one]
    omega
  have hiB : B ≤ a i := by
    by_contra! hiB
    have hsum : (∑ j, a j) ≤ p * B := by
      calc
        _ ≤ ∑ _ : Fin p, B := sum_le_sum fun j _ => by have := habalance j i; omega
        _ = _ := by simp
    rw [hasum] at hsum
    change n + p - 2 ≤ p * B at hsum
    omega
  let c := Function.update a i (a i + 1)
  have hci : c i = a i + 1 := by simp [c]
  have hcrest (j : Fin p) (hj : j ≠ i) : c j = a j := by simp [c, hj]
  have hcsum : (∑ j, c j) = L + 1 := by
    have hrest : ∀ j ∈ univ.erase i, c j = a j :=
      fun j hj => hcrest j (mem_erase.mp hj).1
    rw [← sum_erase_add univ c (mem_univ i), sum_congr rfl hrest, hci, ← add_assoc,
      sum_erase_add univ a (mem_univ i), hasum]
  have hbnd (j : Fin p) : a i ≤ c j ∧ c j ≤ a i + 1 := by
    by_cases hj : j = i
    · subst j; omega
    · rw [hcrest j hj]
      exact ⟨hi j (mem_univ _), habalance j i⟩
  have hlarge : ∃ s, B + 1 ≤ s ∧ (∀ j, s ≤ c j) ∧ c i ≤ s + 1 := by
    by_cases hil : B + 1 ≤ a i
    · exact ⟨a i, hil, fun j => (hbnd j).1, (hbnd i).2⟩
    have hieq : a i = B := by omega
    refine ⟨B + 1, le_rfl, ?_, by omega⟩
    intro j
    by_cases hj : j = i
    · subst j; omega
    rw [hcrest j hj]
    by_contra! hjB
    have hb (t : Fin p) : a t ≤ B + 1 := by have := habalance t i; omega
    have hrest : (∑ t ∈ (univ.erase i).erase j, a t) ≤ (p - 2) * (B + 1) := by
      have hcard : ((univ.erase i).erase j).card = p - 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hj, mem_univ j⟩),
          card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
        omega
      calc
        _ ≤ ∑ _ ∈ (univ.erase i).erase j, (B + 1) := sum_le_sum fun t _ => hb t
        _ = _ := by simp [hcard]
    have hsplit := sum_split_two a (Ne.symm hj)
    rw [hasum] at hsplit
    have hmul : p * (B + 1) = (p - 2) * (B + 1) + 2 * (B + 1) := by
      rw [← add_mul, show p - 2 + 2 = p by omega]
    omega
  obtain ⟨s, hs, hsc, hsci⟩ := hlarge
  refine ⟨c, fun j => by have := hsc j; omega, by omega,
    fun j k => (hbnd j).2.trans (Nat.add_le_add_right (hbnd k).1 1), ?_⟩
  intro b hbp hbs
  apply (hamax b hbp hbs).trans_lt
  let R := ∏ j ∈ univ.erase i, c j
  let Q := ∏ j, c j
  let A := ((prefixChoices c).filter fun f => PrefixLegal f).card
  let D := ((prefixChoices c).filter fun f => ¬ PrefixLegal f).card
  have hQ : Q = c i * R := (mul_prod_erase univ c (mem_univ i)).symm
  have hA : A + D = Q := by
    have hcard : A + D = (prefixChoices c).card :=
      card_filter_add_card_filter_not (s := prefixChoices c) PrefixLegal
    rw [hcard]
    simp [prefixChoices, Q]
  have hR : 0 < R := prod_pos fun j _ => by have := hsc j; omega
  have hsmall : B * c i < s ^ 2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    calc
      _ ≤ t * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ < _ := by nlinarith
  have hDR : D < R := by
    by_contra! hDR
    have hd := prefix_count_bad_mul_le c hsc
    change s ^ 2 * D ≤ B * Q at hd
    rw [hQ, ← mul_assoc] at hd
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hDR).trans hd))
      (Nat.mul_lt_mul_of_pos_right hsmall hR)
  have haR : (∏ j, a j) = a i * R := by
    rw [← mul_prod_erase univ a (mem_univ i)]
    congr 1
    exact prod_congr rfl fun j hj => (hcrest j (mem_erase.mp hj).1).symm
  rw [hci, add_mul, one_mul, ← haR] at hQ
  change (∏ j, a j) < A
  omega

open Classical in
/-- The coefficient sum accounts for every forcing set exactly once when the upper index
is at least the vertex count. -/
private theorem sum_coefficients {V : Type*} [Fintype V] (T : SimpleGraph V)
    {n : ℕ} (hn : Fintype.card V ≤ n) :
    (∑ k ∈ range (n + 1), coefficient T k) =
      (univ.filter fun S : Finset V => connectedForcing T S).card := by
  classical
  let F := univ.filter fun S : Finset V => connectedForcing T S
  have hcard (S : Finset V) : S.card ∈ range (n + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (S.card_le_univ.trans hn))
  calc
    _ = ∑ k ∈ range (n + 1), (F.filter fun S => S.card = k).card := by
      apply sum_congr rfl
      intro k _
      unfold coefficient
      simp only [F, filter_filter, and_comm]
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp [hcard, F]

open Classical in
private theorem spider_prefixChoices_card {p : ℕ} (h : Fin p → ℕ)
    (hp : 3 ≤ p) (hpos : ∀ j, 0 < h j) :
    ((prefixChoices fun j => h j + 1).filter fun f => PrefixLegal f).card =
      (univ.filter fun S : Finset (SpiderConnectedForcing.V h) =>
        connectedForcing (SpiderConnectedForcing.spider h) S).card := by
  classical
  have hlegal (f : Fin p → ℕ) : PrefixLegal f ↔ (univ.filter fun j => f j = 0).card ≤ 1 := by
    simp only [PrefixLegal, card_le_one, mem_filter, mem_univ, true_and]
    exact ⟨fun h a ha b hb => h a b ha hb, fun h a b ha hb => h a ha b hb⟩
  refine card_bij (fun f _ => SpiderConnectedForcing.body f) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hf, hl⟩ := mem_filter.mp hf
    simp only [mem_filter, mem_univ, true_and]
    exact (SpiderConnectedForcing.connected_forcing_iff hp hpos _).mpr
      ⟨f, (fun j => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hf j))),
        (hlegal f).mp hl, rfl⟩
  · intro f hf g hg heq
    obtain ⟨hf, _⟩ := mem_filter.mp hf
    obtain ⟨hg, _⟩ := mem_filter.mp hg
    ext j
    have hf' := Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hf j))
    have hg' := Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hg j))
    have restrict (k : ℕ) (hk : k < h j) : k < f j ↔ k < g j := by
      let v : SpiderConnectedForcing.V h := some ⟨j, ⟨k, hk⟩⟩
      have hv (l : Fin p → ℕ) : v ∈ SpiderConnectedForcing.body (h := h) l ↔ k < l j := by
        simp [v, SpiderConnectedForcing.body]
      rw [← hv f, ← hv g, heq]
    rcases lt_trichotomy (f j) (g j) with hlt | he | hgt
    · exact False.elim (lt_irrefl _ ((restrict (f j) (hlt.trans_le hg')).mpr hlt))
    · exact he
    · exact False.elim (lt_irrefl _ ((restrict (g j) (hgt.trans_le hf')).mp hgt))
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    obtain ⟨f, hf, hzero, heq⟩ := (SpiderConnectedForcing.connected_forcing_iff hp hpos _).mp hS
    exact ⟨f, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun j => mem_range.mpr (Nat.lt_succ_of_le (hf j))), (hlegal f).mpr hzero⟩, heq.symm⟩

open Classical in
/-- All coefficients up to the common order cannot dominate when the sum is smaller. -/
private theorem exists_larger_coefficient {V W : Type*} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (U : SimpleGraph W) {n : ℕ}
    (htn : Fintype.card V ≤ n) (hun : Fintype.card W ≤ n)
    (h : (univ.filter fun S : Finset V => connectedForcing T S).card <
      (univ.filter fun S : Finset W => connectedForcing U S).card) :
    ∃ k, coefficient T k < coefficient U k := by
  by_contra! hg
  apply (not_lt_of_ge _) h
  rw [← sum_coefficients T htn, ← sum_coefficients U hun]
  exact sum_le_sum fun k _ => hg k

/-- No tree dominates coefficientwise once the order is at least the stated bound. -/
theorem result : claim := by
  classical
  intro p n hp hn V _ T hT hV hleaf
  have hn' : p + 2 ≤ n := by
    have h3 : 2 ≤ p.choose 2 := by
      have hc : Nat.choose 3 2 ≤ Nat.choose p 2 := Nat.choose_le_choose 2 (by omega)
      norm_num at hc
      omega
    have hmul : p * 2 ≤ p * p.choose 2 := Nat.mul_le_mul_left _ h3
    omega
  rcases tree_coefficient_or_prefix_bound hT (by omega : 3 ≤ p) hV hleaf with he | hbound
  · obtain ⟨W, inst, U, hU, hW, hUL, hcoeff⟩ := exists_double_center (by omega : 4 ≤ p) hn'
    exact ⟨W, inst, U, hU, hW, hUL, p, by rw [he, hcoeff]; omega⟩
  · obtain ⟨lengths, hpos, hbudget, hforce⟩ := hbound
    obtain ⟨a, ha, hasum, -, hseparate⟩ := balanced_prefix_choices_dominate hp hn
    let d (j : Fin p) := a j - 1
    have hdpos (j : Fin p) : 0 < d j := by have := ha j; dsimp [d]; omega
    have hdj (j : Fin p) : d j + 1 = a j := by have := ha j; dsimp [d]; omega
    have hdsum : (∑ j, d j) + 1 = n := by
      have hsum : (∑ j, a j) = (∑ j, d j) + p := by
        simp [← hdj, sum_add_distrib]
      omega
    have hcard : Fintype.card (SpiderConnectedForcing.V d) = n := by
      simpa [SpiderConnectedForcing.V, Fintype.card_sigma] using hdsum
    have hcmp := hseparate lengths hpos hbudget
    rw [show a = (fun j => d j + 1) from funext fun j => (hdj j).symm,
      spider_prefixChoices_card d (by omega) hdpos] at hcmp
    have htotal := hforce.trans_lt hcmp
    exact ⟨_, inferInstance, _, spider_isTree d, hcard, spider_leafCount d (by omega) hdpos,
      exists_larger_coefficient T _ hV.le hcard.le htotal⟩

end D5.S3.Combinatorics.Graph.ZeroForcing.GreatestTreeObstruction
