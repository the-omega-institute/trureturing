/- GID: D5/S3/Combinatorics/FlattenedFubini/RunTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FlattenedFubini/RunTransfer
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.List.SplitBy]
   utility: none
   digest: A maximal-run transfer counts actual words by content and both run statistics. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.SplitBy
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Count
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Maximal-run coefficient transfer

The two order modes in Barrese, Elder, Harris and Simpson, *Enumerating flat Fubini
rankings*, apply independently to adjacent letters within a run and to successive run
leaders. A row is specified by its leader and the multiplicities of its sorted tail.
The transfer records the full content and both run counts of the resulting word.
-/

namespace D5.S3.Combinatorics.FlattenedFubini.RunTransfer

open Finset
open scoped BigOperators

variable {α : Type*} {m n r : ℕ}

inductive OrderMode where
  | strict
  | weak
  deriving DecidableEq

def OrderMode.rel [LinearOrder α] : OrderMode → α → α → Prop
  | .strict => (· < ·)
  | .weak => (· ≤ ·)

instance [LinearOrder α] (c : OrderMode) (a b : α) : Decidable (c.rel a b) := by
  cases c <;> unfold OrderMode.rel <;> infer_instance

def runs [LinearOrder α] (c : OrderMode) (w : List α) : List (List α) :=
  w.splitBy fun a b => decide (c.rel a b)

def Flattened [LinearOrder α] (c d : OrderMode) (w : List α) : Prop :=
  ((runs c w).filterMap List.head?).IsChain (d.rel)

theorem finite_length_words (α : Type*) [Finite α] (n : ℕ) :
    Finite {w : List α // w.length = n} := by
  apply Finite.of_injective (fun w i => w.val.get (Fin.cast w.property.symm i))
  intro u v h
  apply Subtype.ext
  have eu : List.ofFn (fun i => u.val.get (Fin.cast u.property.symm i)) = u.val := by
    apply List.ext_getElem
    · simp [u.property]
    · intro i hi hi'
      simp
  have ev : List.ofFn (fun i => v.val.get (Fin.cast v.property.symm i)) = v.val := by
    apply List.ext_getElem
    · simp [v.property]
    · intro i hi hi'
      simp
  exact eu.symm.trans ((congrArg List.ofFn h).trans ev)

theorem maximal_runs_iff [LinearOrder α] (c : OrderMode) (w : List α)
    (bs : List (List α)) :
    runs c w = bs ↔ w = bs.flatten ∧ [] ∉ bs ∧
      (∀ u ∈ bs, u.IsChain (c.rel)) ∧
      bs.IsChain (fun u v => ∃ hu hv, ¬c.rel (u.getLast hu) (v.head hv)) := by
  rw [runs, List.splitBy_eq_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]

private theorem rel_le [LinearOrder α] {c : OrderMode} {a b : α}
    (h : c.rel a b) : a ≤ b := by
  cases c
  · exact le_of_lt h
  · exact h

private theorem rel_of_le_rel [LinearOrder α] {c : OrderMode} {a b d : α}
    (h : a ≤ b) (h' : c.rel b d) : c.rel a d := by
  cases c
  · exact lt_of_le_of_lt h h'
  · exact le_trans h h'

private theorem chain_iff_pairwise [LinearOrder α] (c : OrderMode) (w : List α) :
    w.IsChain (c.rel) ↔ w.Pairwise (c.rel) := by
  cases c <;> simp only [OrderMode.rel, List.isChain_iff_pairwise]

private theorem chain_strict_iff [LinearOrder α] (w : List α) :
    w.IsChain (· < ·) ↔ w.IsChain (· ≤ ·) ∧ w.Nodup := by
  rw [List.isChain_iff_pairwise, List.isChain_iff_pairwise]
  constructor
  · intro h
    exact ⟨h.imp le_of_lt, h.imp ne_of_lt⟩
  · intro ⟨h, hn⟩
    exact (h.and hn).imp fun p => lt_of_le_of_ne p.1 p.2

private theorem chain_cons_iff [LinearOrder α] (c : OrderMode) (a : α) (w : List α) :
    (a :: w).IsChain (c.rel) ↔ w.IsChain (c.rel) ∧ ∀ b ∈ w, c.rel a b := by
  simp only [chain_iff_pairwise, List.pairwise_cons, and_comm]

private theorem last_le_iff [LinearOrder α] (c : OrderMode) (a b : α) (w : List α)
    (hw : (a :: w).IsChain (· ≤ ·)) :
    c.rel ((a :: w).getLast (by simp)) b ↔ c.rel a b ∧ ∀ i ∈ w, c.rel i b := by
  constructor
  · intro h
    have hsorted : (a :: w).IsChain (· ≤ ·) := hw
    have hle : ∀ i ∈ a :: w, i ≤ (a :: w).getLast (by simp) :=
      fun i hi => hsorted.pairwise.rel_getLast hi
    exact ⟨rel_of_le_rel (hle a (by simp)) h,
      fun i hi => rel_of_le_rel (hle i (by simp [hi])) h⟩
  · intro ⟨ha, ht⟩
    have hm := List.getLast_mem (l := a :: w) (by simp)
    rcases List.mem_cons.mp hm with he | he
    · rwa [he]
    · exact ht _ he

/-- The run starts after the initial letter, indexed by adjacent pairs. -/
def cuts [LinearOrder α] (c : OrderMode) (a : α) : List α → List α
  | [] => []
  | b :: t => (if c.rel a b then [] else [b]) ++ cuts c b t

def leaders [LinearOrder α] (c : OrderMode) : List α → List α
  | [] => []
  | a :: t => a :: cuts c a t

def cutCount [LinearOrder α] (c : OrderMode) (a : α) (t : List α) : ℕ :=
  (cuts c a t).length

def jump [LinearOrder α] (c : OrderMode) (a b : α) : ℕ :=
  if c.rel a b then 0 else 1

private theorem cutCount_cons [LinearOrder α] (c : OrderMode) (a b : α) (t : List α) :
    cutCount c a (b :: t) = jump c a b + cutCount c b t := by
  by_cases h : c.rel a b <;> simp [cutCount, cuts, jump, h, Nat.add_comm]

private theorem cuts_nil_of_chain [LinearOrder α] (c : OrderMode) (a : α) (t : List α)
    (h : (a :: t).IsChain (c.rel)) : cuts c a t = [] := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp h
    simp [cuts, hab, ih b ht]

private theorem cuts_append [LinearOrder α] (c : OrderMode) (a : α) (u v : List α) :
    cuts c a (u ++ v) =
      cuts c a u ++ cuts c ((a :: u).getLast (by simp)) v := by
  induction u generalizing a with
  | nil => simp [cuts]
  | cons b u ih =>
    simp only [List.cons_append, cuts, List.getLast_cons_cons, ih, List.append_assoc]

private theorem leaders_flatten [LinearOrder α] (c : OrderMode) (bs : List (List α))
    (hn : [] ∉ bs) (hc : ∀ b ∈ bs, b.IsChain (c.rel))
    (hb : bs.IsChain (fun u v => ∃ hu hv, ¬c.rel (u.getLast hu) (v.head hv))) :
    leaders c bs.flatten = bs.filterMap List.head? := by
  induction bs with
  | nil => rfl
  | cons row rest ih =>
    have hrow := hc row (by simp)
    have htail := ih (fun hm => hn (List.mem_cons_of_mem _ hm))
      (fun b hm => hc b (List.mem_cons_of_mem _ hm)) hb.tail
    cases row with
    | nil => exact (hn (by simp)).elim
    | cons a tail =>
      have hz := cuts_nil_of_chain c a tail hrow
      cases rest with
      | nil => simp [leaders, hz]
      | cons row' rest' =>
        cases row' with
        | nil => exact (hn (by simp)).elim
        | cons b tail' =>
          obtain ⟨_, _, h⟩ := (List.isChain_cons_cons.mp hb).1
          change ¬c.rel ((a :: tail).getLast (by simp)) b at h
          simp only [List.flatten_cons, List.cons_append, leaders, List.filterMap_cons,
            List.head?_cons] at htail ⊢
          rw [cuts_append, hz, List.nil_append, cuts, ite_eq_right h, List.singleton_append]
          exact congrArg (a :: ·) htail

theorem leaders_eq_run_heads [LinearOrder α] (c : OrderMode) (w : List α) :
    leaders c w = (runs c w).filterMap List.head? := by
  obtain ⟨hw, hn, hc, hb⟩ := (maximal_runs_iff c w _).mp rfl
  conv_lhs => rw [hw]
  exact leaders_flatten c _ hn hc hb

private theorem run_count_eq_leaders_length [LinearOrder α] (c : OrderMode) (w : List α) :
    (runs c w).length = (leaders c w).length := by
  rw [leaders_eq_run_heads]
  have hlength (bs : List (List α)) (hn : [] ∉ bs) :
      bs.length = (bs.filterMap List.head?).length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have htail : [] ∉ bs := fun h => hn (List.mem_cons_of_mem _ h)
      cases b with
      | nil => exact (hn (by simp)).elim
      | cons => simp [ih htail]
  exact hlength _ ((maximal_runs_iff c w _).mp rfl).2.1

private theorem flattened_iff_leaders [LinearOrder α] (c d : OrderMode) (w : List α) :
    Flattened c d w ↔ (leaders c w).IsChain (d.rel) := by
  rw [Flattened, leaders_eq_run_heads]

private theorem weak_cuts_sublist [LinearOrder α] (a : α) (w : List α) :
    (cuts .weak a w).Sublist (cuts .strict a w) := by
  induction w generalizing a with
  | nil => exact List.Sublist.slnil
  | cons b w ih =>
    by_cases hs : a < b
    · simp [cuts, OrderMode.rel, hs, le_of_lt hs, ih b]
    · by_cases hw : a ≤ b
      · simpa [cuts, OrderMode.rel, hs, hw] using (ih b).cons b
      · simpa [cuts, OrderMode.rel, hs, hw] using (ih b).cons_cons b

theorem weak_leaders_sublist [LinearOrder α] (w : List α) :
    (leaders .weak w).Sublist (leaders .strict w) := by
  cases w with
  | nil => exact List.Sublist.slnil
  | cons a t => exact (weak_cuts_sublist a t).cons_cons a

private theorem flattening_relax [LinearOrder α] (c : OrderMode) (w : List α)
    (h : Flattened c .strict w) : Flattened c .weak w :=
  h.imp (fun _ _ => le_of_lt)

private theorem run_relax [LinearOrder α] (d : OrderMode) (w : List α)
    (h : Flattened .strict d w) : Flattened .weak d w := by
  rw [flattened_iff_leaders] at h ⊢
  cases d with
  | strict =>
    simp only [OrderMode.rel] at h ⊢
    exact (h.pairwise.sublist (weak_leaders_sublist w)).isChain
  | weak =>
    simp only [OrderMode.rel] at h ⊢
    exact (h.pairwise.sublist (weak_leaders_sublist w)).isChain

/-- A rule comparison can either keep the order or relax strict to weak. -/
def Relaxes (a b : OrderMode) : Prop := a = b ∨ a = .strict

theorem mem_of_relaxes [LinearOrder α] {c d c' d' : OrderMode}
    (hc : Relaxes c c') (hd : Relaxes d d') {w : List α}
    (h : Flattened c d w) : Flattened c' d' w := by
  have h' : Flattened c' d w := by
    rcases hc with rfl | rfl
    · exact h
    · cases c'
      · exact h
      · exact run_relax d w h
  rcases hd with rfl | rfl
  · exact h'
  · cases d'
    · exact h'
    · exact flattening_relax c' w h'

section Transfer

abbrev Multiplicities (m n : ℕ) := Fin m → Fin (n + 1)

def TailAllowed (c : OrderMode) (a : Fin m) (q : Multiplicities m n) : Prop :=
  ∀ i, (q i).val ≠ 0 → c.rel a i ∧ (c = .strict → (q i).val ≤ 1)

def Forbidden (c : OrderMode) (a b : Fin m) (q : Multiplicities m n) : Prop :=
  c.rel a b ∧ ∀ i, (q i).val ≠ 0 → c.rel i b

instance (c : OrderMode) (a : Fin m) (q : Multiplicities m n) :
    Decidable (TailAllowed c a q) := by unfold TailAllowed; infer_instance

instance (c : OrderMode) (a b : Fin m) (q : Multiplicities m n) :
    Decidable (Forbidden c a b q) := by unfold Forbidden; infer_instance

private def next (i : Fin (r + 1)) (_h : i.val < r) : Fin (r + 1) :=
  ⟨i.val + 1, by omega⟩

abbrev Leaders (m r : ℕ) := Fin r → Fin m
abbrev Rows (m n r : ℕ) := Fin r → Multiplicities m n

def RowOK (c d : OrderMode) (a : Leaders m (r + 1))
    (qs : Rows m n (r + 1)) (i : Fin (r + 1)) : Prop :=
  TailAllowed c (a i) (qs i) ∧
    ∀ h : i.val < r, d.rel (a i) (a (next i h)) ∧ ¬Forbidden c (a i) (a (next i h)) (qs i)

instance (c d : OrderMode) (a : Leaders m (r + 1))
    (qs : Rows m n (r + 1)) (i : Fin (r + 1)) : Decidable (RowOK c d a qs i) := by
  unfold RowOK
  infer_instance

private def sortedTail (q : Multiplicities m n) : List (Fin m) :=
  (∑ b, Multiset.replicate (q b).val b).sort (· ≤ ·)

private theorem count_sortedTail (q : Multiplicities m n) (b : Fin m) :
    (sortedTail q).count b = (q b).val := by
  rw [← Multiset.coe_count]
  simp [sortedTail, Multiset.count_sum', Multiset.count_replicate]

private theorem sorted_sortedTail (q : Multiplicities m n) :
    (sortedTail q).IsChain (· ≤ ·) :=
  List.Pairwise.isChain (Multiset.pairwise_sort _ _)

private theorem eq_sortedTail_of_counts (q : Multiplicities m n) (w : List (Fin m))
    (hw : w.IsChain (· ≤ ·)) (hc : ∀ b, w.count b = (q b).val) :
    w = sortedTail q := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) hw.pairwise
    (sorted_sortedTail q).pairwise ?_
  · apply Multiset.coe_eq_coe.mp
    apply Multiset.ext.mpr
    intro b
    simpa only [Multiset.coe_count] using (hc b).trans (count_sortedTail q b).symm

private def makeRun (a : Fin m) (q : Multiplicities m n) := a :: sortedTail q

private theorem makeRun_chain_iff (c : OrderMode) (a : Fin m) (q : Multiplicities m n) :
    (makeRun a q).IsChain (c.rel) ↔ TailAllowed c a q := by
  have hm (b : Fin m) : b ∈ sortedTail q ↔ (q b).val ≠ 0 := by
    rw [← List.count_pos_iff, count_sortedTail, Nat.pos_iff_ne_zero]
  rw [makeRun, chain_cons_iff]
  simp only [hm, TailAllowed]
  cases c
  · rw [OrderMode.rel, chain_strict_iff]
    simp only [sorted_sortedTail, true_and, List.nodup_iff_count_le_one, count_sortedTail,
      forall_const]
    constructor
    · intro h b hb
      exact ⟨h.2 b hb, h.1 b⟩
    · intro h
      exact ⟨fun b => by by_cases hb : (q b).val = 0
               <;> simp [hb, h], fun b hb => (h b hb).1⟩
  · have hs := sorted_sortedTail q
    change ((sortedTail q).IsChain (· ≤ ·) ∧ _) ↔ _
    simp [hs]

private theorem makeRun_forbidden_iff (c : OrderMode) (a b : Fin m) (q : Multiplicities m n)
    (h : TailAllowed c a q) :
    c.rel ((makeRun a q).getLast (by simp [makeRun])) b ↔ Forbidden c a b q := by
  change c.rel ((a :: sortedTail q).getLast (by simp)) b ↔ Forbidden c a b q
  rw [last_le_iff c a b _ (((makeRun_chain_iff c a q).mpr h).imp (fun _ _ => rel_le)), Forbidden]
  simp only [← List.count_pos_iff, count_sortedTail, Nat.pos_iff_ne_zero]

def blocks (a : Leaders m (r + 1)) (qs : Rows m n (r + 1)) :
    List (List (Fin m)) := List.ofFn (fun i => makeRun (a i) (qs i))

private theorem count_flatten [BEq α] [LawfulBEq α] (z : α) (l : List (List α)) :
    l.flatten.count z = (l.map (List.count z)).sum := by
  induction l <;> simp_all [List.count_append]

private theorem blocks_fit (c d : OrderMode) (a : Leaders m (r + 1))
    (qs : Rows m n (r + 1)) (w : List (Fin m)) :
    (runs c w = blocks a qs ∧ Flattened c d w) ↔
      w = (blocks a qs).flatten ∧ ∀ i, RowOK c d a qs i := by
  have hn : [] ∉ blocks a qs := by simp [blocks, List.mem_ofFn, makeRun]
  have hs : (∀ u ∈ blocks a qs, u.IsChain (c.rel)) ↔
      ∀ i, TailAllowed c (a i) (qs i) := by
    constructor
    · intro hh i
      exact (makeRun_chain_iff c _ _).mp (hh _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · intro hh u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact (makeRun_chain_iff c _ _).mpr (hh i)
  have hf : (blocks a qs).filterMap List.head? = List.ofFn a := by
    have hfilter {k : ℕ} (f : Fin k → Fin m) (g : Fin k → List (Fin m)) :
        (List.ofFn (fun i => f i :: g i)).filterMap List.head? = List.ofFn f := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [List.ofFn_succ, List.filterMap_cons, List.head?_cons,
          ih]
    exact hfilter a (fun i => sortedTail (qs i))
  simp only [Flattened]
  constructor
  · rintro ⟨he, hf'⟩
    rw [he, hf] at hf'
    obtain ⟨hw, _, hsort, hj⟩ := (maximal_runs_iff c w _).mp he
    have ht := hs.mp hsort
    refine ⟨hw, fun i => ⟨ht i, fun hi => ⟨?_, ?_⟩⟩⟩
    · have h := List.isChain_iff_getElem.mp hf' i.val (by simpa only [List.length_ofFn, next] using (next i hi).isLt)
      simpa only [List.getElem_ofFn, next] using h
    · have h := List.isChain_iff_getElem.mp hj i.val (by simpa only [blocks, List.length_ofFn, next] using (next i hi).isLt)
      simp only [blocks, List.getElem_ofFn] at h
      obtain ⟨h₁, h₂, hj'⟩ := h
      exact fun hb => hj' ((makeRun_forbidden_iff c _ _ _ (ht i)).mpr hb)
  · rintro ⟨hw, h⟩
    have he := (maximal_runs_iff c w _).mpr ⟨hw, hn, hs.mpr (fun i => (h i).1), ?_⟩
    · refine ⟨he, ?_⟩
      rw [he, hf, List.isChain_iff_getElem]
      intro i hi
      simp only [List.getElem_ofFn]
      exact ((h ⟨i, by simpa using (show i < (List.ofFn a).length from by omega)⟩).2
        (by simpa using hi)).1
    · apply List.isChain_iff_getElem.mpr
      intro i hi
      simp only [blocks, List.getElem_ofFn]
      have hlt : i + 1 < r + 1 := by simpa [blocks] using hi
      let k : Fin (r + 1) := ⟨i, by omega⟩
      have hk : k.val < r := by dsimp [k]; omega
      refine ⟨by simp [makeRun], by simp [makeRun], ?_⟩
      exact fun hb => ((h k).2 hk).2
        ((makeRun_forbidden_iff c _ _ _ (h k).1).mp hb)

private theorem length_le_of_mem_flatten {u : List α} {bs : List (List α)}
    (h : u ∈ bs) : u.length ≤ bs.flatten.length := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · simp only [List.flatten_cons, List.length_append]
      exact (ih h').trans (Nat.le_add_left ..)

/-- Multiplicity in a row includes its forced leader. -/
def rowContent (a : Fin m) (q : Multiplicities m n) (x : Fin m) : ℕ :=
  (if a = x then 1 else 0) + (q x).val

private theorem count_makeRun (a : Fin m) (q : Multiplicities m n) (x : Fin m) :
    (makeRun a q).count x = rowContent a q x := by
  by_cases h : a = x <;> simp [makeRun, rowContent, count_sortedTail, h, Nat.add_comm]

def pathContent (a : Leaders m r) (qs : Rows m n r) (x : Fin m) : ℕ :=
  ∑ i, rowContent (a i) (qs i) x

theorem block_content (a : Leaders m (r + 1))
    (qs : Rows m n (r + 1)) (x : Fin m) :
    (blocks a qs).flatten.count x = pathContent a qs x := by
  simp only [count_flatten, blocks, pathContent, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, count_makeRun]

theorem length_eq_sum_count (w : List (Fin m)) :
    w.length = ∑ x, w.count x := by
  symm
  simpa only [Multiset.coe_card, Multiset.coe_count] using
    (Multiset.sum_count_eq_card (s := (univ : Finset (Fin m))) (m := (w : Multiset (Fin m)))
      (fun _ _ => mem_univ _))

/-- In a weakly increasing row the strict cuts of label `x` are the
occurrences of `x` after the first one in its consecutive group. -/
private theorem count_cuts_strict (a x : Fin m) (t : List (Fin m))
    (h : (a :: t).IsChain (· ≤ ·)) :
    (cuts .strict a t).count x = (a :: t).count x - 1 := by
  induction t generalizing a with
  | nil => by_cases he : a = x <;> simp [cuts, he]
  | cons b t ih =>
    obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp h
    have hl (y : Fin m) (hy : y ∈ b :: t) : b ≤ y :=
      ht.pairwise.rel_head hy
    rcases lt_or_eq_of_le hab with hab' | rfl
    · have hcut : OrderMode.strict.rel a b := hab'
      rw [cuts, ite_eq_left hcut, List.nil_append, ih b ht]
      by_cases hax : a = x
      · subst x
        have hm : a ∉ b :: t := fun hm => (not_le_of_gt hab') (hl _ hm)
        have hz := List.count_eq_zero.mpr hm
        simp [hz]
      · simp [hax]
    · have hcut : ¬OrderMode.strict.rel a a := lt_irrefl _
      rw [cuts, ite_eq_right hcut, List.singleton_append, List.count_cons, ih a ht]
      by_cases hax : a = x
      · subst x
        have hp : 0 < (a :: t).count a := List.count_pos_iff.mpr (by simp)
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hp ⊢
        omega
      · simp [hax]

/-- Degree of `u` from equal neighbors internal to a row. For a multiplicity
`k > 0`, the corresponding group contributes `k-1` ties. -/
def internalDegree (c : OrderMode) (a : Fin m) (q : Multiplicities m n) : ℕ :=
  match c with
  | .strict => 0
  | .weak => ∑ x, (rowContent a q x - 1)

private theorem row_internal (c : OrderMode) (a : Fin m) (q : Multiplicities m n)
    (h : TailAllowed c a q) :
    cutCount .strict a (sortedTail q) = internalDegree c a q ∧
    cutCount .weak a (sortedTail q) = 0 := by
  have hc := (makeRun_chain_iff c a q).mpr h
  have hw : (a :: sortedTail q).IsChain (· ≤ ·) := hc.imp (fun _ _ => rel_le)
  refine ⟨?_, by simp [cutCount, cuts_nil_of_chain .weak a (sortedTail q) hw]⟩
  cases c with
  | strict => simp [cutCount, internalDegree, cuts_nil_of_chain .strict a (sortedTail q) hc]
  | weak =>
    unfold cutCount internalDegree
    rw [length_eq_sum_count]
    simp_rw [count_cuts_strict a _ _ hw, ← count_makeRun, makeRun]

/-- A transition contributes an exponent for each of the strict and weak
cut tests. A tie has degree `(1,0)` and a descent degree `(1,1)`. -/
def boundaryDegree (test : OrderMode) (a b : Fin m) (q : Multiplicities m n) : ℕ :=
  if Forbidden test a b q then 0 else 1

private theorem row_boundary (test c : OrderMode) (a b : Fin m) (q : Multiplicities m n)
    (h : TailAllowed c a q) :
    jump test ((makeRun a q).getLast (by simp [makeRun])) b = boundaryDegree test a b q := by
  have hc := (makeRun_chain_iff c a q).mpr h
  have hw : (a :: sortedTail q).IsChain (· ≤ ·) := hc.imp (fun _ _ => rel_le)
  unfold jump boundaryDegree
  change (if test.rel ((a :: sortedTail q).getLast (by simp)) b then 0 else 1) = _
  have he : test.rel ((a :: sortedTail q).getLast (by simp)) b ↔ Forbidden test a b q := by
    rw [last_le_iff test a b _ hw, Forbidden]
    simp only [← List.count_pos_iff, count_sortedTail, Nat.pos_iff_ne_zero]
  by_cases hb : Forbidden test a b q
  · simp [hb, he.mpr hb]
  · have hn := mt he.mp hb
    simp [hb, hn]

/-- The internal contribution to either exponent. Only the strict count
receives contributions from within a row. -/
def rowDegree (c test : OrderMode) (a : Fin m) (q : Multiplicities m n) : ℕ :=
  match test with
  | .strict => internalDegree c a q
  | .weak => 0

/-- Degree in the tested run statistic, before marking the first run. -/
def pathDegree (c test : OrderMode) : {r : ℕ} →
    Leaders m (r + 1) → Rows m n (r + 1) → ℕ
  | 0, a, qs => rowDegree c test (a 0) (qs 0)
  | r + 1, a, qs =>
      rowDegree c test (a 0) (qs 0) + boundaryDegree test (a 0) (a 1) (qs 0) +
        pathDegree c test (fun i : Fin (r + 1) => a i.succ) (fun i => qs i.succ)

private theorem first_row (a : Leaders m (r + 1)) (qs : Rows m n (r + 1)) :
    (blocks a qs).flatten =
      makeRun (a 0) (qs 0) ++
        (List.ofFn (fun i : Fin r => makeRun (a i.succ) (qs i.succ))).flatten := by
  simp only [blocks, List.ofFn_succ, List.flatten_cons]

theorem path_degree_eq (c d test : OrderMode) (a : Leaders m (r + 1))
    (qs : Rows m n (r + 1)) (h : ∀ i, RowOK c d a qs i) :
    (runs test (blocks a qs).flatten).length = 1 + pathDegree c test a qs := by
  induction r with
  | zero =>
    have hrow := row_internal c (a 0) (qs 0) (h 0).1
    rw [run_count_eq_leaders_length, first_row]
    have he : (List.ofFn (fun i : Fin 0 => makeRun (a i.succ) (qs i.succ))).flatten = [] := rfl
    rw [he, List.append_nil]
    cases test with
    | strict => simpa [leaders, makeRun, cutCount, pathDegree, rowDegree, Nat.add_comm] using hrow.1
    | weak => simpa [leaders, makeRun, cutCount, pathDegree, rowDegree] using hrow.2
  | succ r ih =>
    let a' : Leaders m (r + 1) := fun i => a i.succ
    let qs' : Rows m n (r + 1) := fun i => qs i.succ
    have hn (i : Fin (r + 1)) (hi : i.val < r) :
        (next i hi).succ = next i.succ (by simp only [Fin.val_succ]; omega) := by
      apply Fin.ext
      simp [next, Fin.val_succ]
    have hs (i : Fin (r + 1)) : RowOK c d a' qs' i := by
      refine ⟨(h i.succ).1, fun hi => ?_⟩
      unfold a' qs'
      rw [hn i hi]
      exact (h i.succ).2 (by simp only [Fin.val_succ]; omega)
    have hr := row_internal c (a 0) (qs 0) (h 0).1
    have hi : cutCount test (a 0) (sortedTail (qs 0)) =
        rowDegree c test (a 0) (qs 0) := by
      cases test
      · exact hr.1
      · exact hr.2
    have ht := ih a' qs' hs
    have hcons : (blocks a' qs').flatten =
        a 1 :: (sortedTail (qs 1) ++
          (List.ofFn (fun i : Fin r => makeRun (a' i.succ) (qs' i.succ))).flatten) := by
      rw [first_row]
      rfl
    rw [run_count_eq_leaders_length, hcons] at ht
    change cutCount test (a 1) _ + 1 = 1 + pathDegree c test a' qs' at ht
    rw [run_count_eq_leaders_length, first_row]
    change (leaders test (makeRun (a 0) (qs 0) ++ (blocks a' qs').flatten)).length = _
    rw [hcons]
    simp only [makeRun, List.cons_append, leaders, List.length_cons]
    rw [cuts_append, List.length_append]
    change cutCount test (a 0) (sortedTail (qs 0)) +
      cutCount test ((makeRun (a 0) (qs 0)).getLast (by simp [makeRun])) (_ :: _) + 1 = _
    rw [cutCount_cons, row_boundary test c _ _ _ (h 0).1, hi]
    rw [pathDegree]
    change _ = 1 + (_ + _ + pathDegree c test a' qs')
    simp only [makeRun] at ht
    omega

/-- A final row supplies one coefficient for each allowable content. -/
def terminal (c : OrderMode) (a : Fin m) (q : Multiplicities m n) : ℕ :=
  if TailAllowed c a q then 1 else 0

/-- The nonleader part of a letter factor has constant term one. A strict
row can take one copy of a higher letter. A weak row can take any positive
number of copies of an allowed letter, including extra copies of the leader. -/
def tailFactor (c : OrderMode) (a x : Fin m) (k : ℕ) : ℕ :=
  if k ≠ 0 → c.rel a x ∧ (c = .strict → k ≤ 1) then 1 else 0

theorem terminal_eq_prod_tailFactor (c : OrderMode) (a : Fin m) (q : Multiplicities m n) :
    terminal c a q = ∏ x, tailFactor c a x (q x).val := by
  by_cases h : TailAllowed c a q
  · rw [terminal, ite_eq_left h]
    symm
    apply Finset.prod_eq_one
    intro x _
    exact ite_eq_left (h x)
  · have hn : ¬∀ x, (q x).val ≠ 0 → c.rel a x ∧ (c = .strict → (q x).val ≤ 1) := h
    obtain ⟨x, hx⟩ := not_forall.mp hn
    rw [terminal, ite_eq_right h, Finset.prod_eq_zero (mem_univ x)]
    exact ite_eq_right hx

/-- The same row coefficient restricted by a bound on the maximum letter.
Strict bounds give `L_a^{<b}` and weak bounds give `L_a^{≤b}`. -/
def restricted (c bound : OrderMode) (a b : Fin m) (q : Multiplicities m n) : ℕ :=
  if TailAllowed c a q ∧ Forbidden bound a b q then 1 else 0

/-- Coefficient at a pair of boundary exponents in the transition entry.
The internal exponent is supplied by `internalDegree`. -/
def transition (c d : OrderMode) (a b : Fin m) (q : Multiplicities m n) (s t : ℕ) : ℕ :=
  if d.rel a b ∧ ¬ Forbidden c a b q ∧
      s = boundaryDegree .strict a b q ∧ t = boundaryDegree .weak a b q then
    terminal c a q
  else 0

private theorem forbidden_mono (a b : Fin m) (q : Multiplicities m n)
    (h : Forbidden .strict a b q) : Forbidden .weak a b q :=
  ⟨le_of_lt h.1, fun x hx => le_of_lt (h.2 x hx)⟩

/-- The strict-run transition has an equality part and a descent part,
each with one strict cut. The weak-run transition has only the descent part. -/
theorem transition_formula (c d : OrderMode) (a b : Fin m) (q : Multiplicities m n)
    (s t : ℕ) :
    transition c d a b q s t =
      if d.rel a b then
        (if c = .strict ∧ s = 1 ∧ t = 0 then
          restricted c .weak a b q - restricted c .strict a b q else 0) +
        (if s = 1 ∧ t = 1 then terminal c a q - restricted c .weak a b q else 0)
      else 0 := by
  have hm := forbidden_mono a b q
  by_cases hd : d.rel a b <;> by_cases ht : TailAllowed c a q <;>
    by_cases hs : Forbidden .strict a b q <;> by_cases hw : Forbidden .weak a b q <;>
    first
    | exact (hw (hm hs)).elim
    | cases c <;> simp [transition, terminal, restricted, boundaryDegree, hd, ht, hs, hw,
        eq_comm (a := s), eq_comm (a := t)]

def weight (c d : OrderMode) (a : Leaders m (r + 1))
    (qs : Rows m n (r + 1)) (i : Fin (r + 1)) : ℕ :=
  if h : i.val < r then
    let b := a (next i h)
    transition c d (a i) b (qs i) (boundaryDegree .strict (a i) b (qs i))
      (boundaryDegree .weak (a i) b (qs i))
  else terminal c (a i) (qs i)

private theorem weight_eq_indicator (c d : OrderMode)
    (a : Leaders m (r + 1)) (qs : Rows m n (r + 1)) (i : Fin (r + 1)) :
    weight c d a qs i = if RowOK c d a qs i then 1 else 0 := by
  by_cases h : i.val < r
  · by_cases ht : TailAllowed c (a i) (qs i) <;>
      by_cases hd : d.rel (a i) (a (next i h)) <;>
      by_cases hf : Forbidden c (a i) (a (next i h)) (qs i) <;>
      simp [weight, RowOK, transition, terminal, h, ht, hd, hf]
  · simp [weight, RowOK, terminal, h]

theorem runs_map {β : Type*} [LinearOrder α] [LinearOrder β] (c : OrderMode)
    (f : α ↪o β) (w : List α) :
    runs c (w.map f) = (runs c w).map (List.map f) := by
  have hrel (a b : α) : c.rel (f a) (f b) ↔ c.rel a b := by
    cases c
    · exact f.lt_iff_lt
    · exact f.le_iff_le
  obtain ⟨hw, hn, hs, hj⟩ := (maximal_runs_iff c w _).mp rfl
  apply (maximal_runs_iff c _ _).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.map_flatten, ← hw]
  · simpa
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact List.isChain_map_of_isChain _ (fun a b => (hrel a b).mpr) (hs _ hv)
  · apply List.isChain_map_of_isChain _ _ hj
    rintro u v ⟨hu, hv, hb⟩
    refine ⟨by simpa, by simpa, ?_⟩
    simpa [List.getLast_map, List.head_map, hrel] using hb

theorem flat_map_iff {β : Type*} [LinearOrder α] [LinearOrder β]
    (c d : OrderMode) (f : α ↪o β) (w : List α) :
    Flattened c d (w.map f) ↔ Flattened c d w := by
  rw [Flattened, Flattened, runs_map, List.filterMap_map]
  have h : (fun u : List α => (u.map f).head?) = fun u => u.head?.map f := by
    funext u
    cases u <;> rfl
  simp only [Function.comp_def, h]
  rw [← List.map_filterMap, List.isChain_map]
  have hr (a b : α) : d.rel (f a) (f b) = d.rel a b := by
    apply propext
    cases d
    · exact f.lt_iff_lt
    · exact f.le_iff_le
  simp only [hr]

theorem run_count_le_length [LinearOrder α] (c : OrderMode) (w : List α) :
    (runs c w).length ≤ w.length := by
  obtain ⟨he, hn, _, _⟩ := (maximal_runs_iff c w _).mp rfl
  have h : ∀ bs : List (List α), [] ∉ bs → bs.length ≤ bs.flatten.length := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      intro h
      have hne : b ≠ [] := fun hh => h (by simp [hh])
      have hb : 0 < b.length := List.length_pos_iff.mpr hne
      have ht := ih (fun hf => h (List.mem_cons_of_mem _ hf))
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      omega
  exact (h _ hn).trans_eq (congrArg List.length he.symm)

theorem run_count_pos [LinearOrder α] (c : OrderMode) {w : List α}
    (hw : w ≠ []) : 0 < (runs c w).length := by
  apply List.length_pos_iff.mpr
  intro h
  exact hw ((maximal_runs_iff c w []).mp h).1

instance [LinearOrder α] (c d : OrderMode) (w : List α) : Decidable (Flattened c d w) :=
  inferInstanceAs (Decidable (((runs c w).filterMap List.head?).IsChain (d.rel)))

/-- At positive run count, a legal row path reconstructs a unique actual word. The
extra predicate on the row path can impose any degree filter that agrees on legal
paths with a predicate on words. -/
theorem pathCoeff_eq_card (c d : OrderMode)
    (P : List (Fin m) → Prop)
    (Q : Leaders m (r + 1) → Rows m n (r + 1) → Prop)
    (decideQ : ∀ a qs, Decidable (Q a qs))
    (hP : ∀ w, P w → w.length ≤ n)
    (hfilter : ∀ a qs, (∀ i, RowOK c d a qs i) →
      (Q a qs ↔ P (blocks a qs).flatten)) :
    (∑ a : Leaders m (r + 1), ∑ qs : Rows m n (r + 1),
      @ite ℕ (Q a qs) (decideQ a qs) (∏ i, weight c d a qs i) 0) =
      Nat.card {w : List (Fin m) // P w ∧ Flattened c d w ∧ (runs c w).length = r + 1} := by
  classical
  let M := {p : Leaders m (r + 1) × Rows m n (r + 1) //
    Q p.1 p.2 ∧ ∀ i, RowOK c d p.1 p.2 i}
  let W := {w : List (Fin m) // P w ∧ Flattened c d w ∧ (runs c w).length = r + 1}
  let fromMatrix (p : M) : W := by
    have h := (blocks_fit c d p.val.1 p.val.2 _).mpr ⟨rfl, p.property.2⟩
    exact ⟨(blocks p.val.1 p.val.2).flatten,
      (hfilter _ _ p.property.2).mp p.property.1, h.2,
      by rw [h.1, blocks, List.length_ofFn]⟩
  have hbij : Function.Bijective fromMatrix := by
    constructor
    · intro p q he
      have hp := ((blocks_fit c d p.val.1 p.val.2 _).mpr ⟨rfl, p.property.2⟩).1
      have hq := ((blocks_fit c d q.val.1 q.val.2 _).mpr ⟨rfl, q.property.2⟩).1
      have h := hp.symm.trans ((congrArg (fun w : W => runs c w.val) he).trans hq)
      have hb (i : Fin (r + 1)) : makeRun (p.val.1 i) (p.val.2 i) =
          makeRun (q.val.1 i) (q.val.2 i) := by
        have hget := congrArg (fun l : List (List (Fin m)) => l[i.val]?) h
        unfold blocks at hget
        simpa only [List.getElem?_ofFn, i.isLt, dite_eq_left, Option.some.injEq] using hget
      apply Subtype.ext
      apply Prod.ext
      · funext i
        simpa [makeRun] using congrArg List.head? (hb i)
      · funext i b
        have ht := congrArg (fun l : List (Fin m) => l.tail.count b) (hb i)
        exact Fin.ext (by simpa [makeRun, count_sortedTail] using ht)
    · intro w
      obtain ⟨hw, hn, hs, _⟩ := (maximal_runs_iff c w.val _).mp rfl
      let u : Fin (r + 1) → List (Fin m) := fun i =>
        (runs c w.val).get (Fin.cast w.property.2.2.symm i)
      have hu (i) : u i ∈ runs c w.val := List.get_mem ..
      have hne (i) : u i ≠ [] := fun he => hn (he ▸ hu i)
      let a : Leaders m (r + 1) := fun i => (u i).head (hne i)
      let qs : Rows m n (r + 1) := fun i b => ⟨(u i).tail.count b, by
        have h₁ : (u i).tail.count b ≤ (u i).tail.length := List.count_le_length
        have h₂ : (u i).tail.length ≤ (u i).length := by rw [List.length_tail]; omega
        have h₃ := length_le_of_mem_flatten (hu i)
        rw [← hw] at h₃
        have h₄ := hP w.val w.property.1
        omega⟩
      have hblock (i) : makeRun (a i) (qs i) = u i := by
        have ht : (u i).tail = sortedTail (qs i) :=
          eq_sortedTail_of_counts _ _ ((hs _ (hu i)).tail.imp (fun _ _ h => rel_le h))
            (fun _ => rfl)
        unfold makeRun a
        rw [← ht, List.cons_head_tail (hne i)]
      have he : runs c w.val = blocks a qs := by
        apply List.ext_getElem
        · simpa [blocks] using w.property.2.2
        · intro i hi hj
          simpa only [blocks, List.getElem_ofFn, u, List.get_eq_getElem, Fin.val_cast] using
            (hblock ⟨i, by simpa only [blocks, List.length_ofFn] using hj⟩).symm
      obtain ⟨he', hrows⟩ := (blocks_fit c d a qs _).mp ⟨he, w.property.2.1⟩
      exact ⟨⟨(a, qs), (hfilter a qs hrows).mpr (he' ▸ w.property.1), hrows⟩,
        Subtype.ext he'.symm⟩
  change _ = Nat.card W
  rw [← Nat.card_congr (Equiv.ofBijective fromMatrix hbij)]
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (univ.filter (fun p : Leaders m (r + 1) × Rows m n (r + 1) =>
      Q p.1 p.2 ∧ ∀ i, RowOK c d p.1 p.2 i)) (fun p => by simp)]
  rw [← Finset.sum_product']
  rw [show (univ : Finset (Leaders m (r + 1) × Rows m n (r + 1))) =
    univ ×ˢ univ from Finset.univ_product_univ.symm]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  rintro ⟨a, qs⟩ _
  by_cases h : Q a qs
  · rw [ite_eq_left h]
    by_cases hrow : ∀ i, RowOK c d a qs i
    · simp [h, hrow, weight_eq_indicator]
    · simp only [h, true_and, hrow, ite_false]
      obtain ⟨i, hi⟩ := not_forall.mp hrow
      exact Finset.prod_eq_zero (mem_univ i) (by simp [weight_eq_indicator, hi])
  · simp [h]

/-- The total degree of a row path includes one forced leader per row. -/
def totalDegree (_a : Leaders m r) (qs : Rows m n r) : ℕ :=
  ∑ i, (1 + ∑ b, (qs i b).val)

private theorem length_sortedTail (q : Multiplicities m n) :
    (sortedTail q).length = ∑ b, (q b).val := by
  rw [length_eq_sum_count]
  simp [count_sortedTail]

theorem block_length (a : Leaders m (r + 1)) (qs : Rows m n (r + 1)) :
    (blocks a qs).flatten.length = totalDegree a qs := by
  simp only [blocks, totalDegree, List.length_flatten, List.map_ofFn, List.sum_ofFn,
    makeRun, Function.comp_apply, List.length_cons, length_sortedTail, Nat.add_comm 1]

end Transfer

end D5.S3.Combinatorics.FlattenedFubini.RunTransfer
