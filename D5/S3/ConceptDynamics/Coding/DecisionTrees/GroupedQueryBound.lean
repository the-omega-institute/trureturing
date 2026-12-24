/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recursive singleton identification bounds for nonrepeating adaptive membership queries with grouped positive slices. -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.GroupedQueryBound
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
variable {Q X : Type*} [DecidableEq Q] [DecidableEq X]

universe u
inductive Tree (Q : Type u) : ℕ → Type u
  | leaf : Tree Q 0
  | node {d : ℕ} (q : Q) (no yes : Tree Q d) : Tree Q (d+1)

def Tree.valid : {d : ℕ} → Tree Q d → Finset Q → Prop
  | _, .leaf, _ => True
  | _, .node q no yes, seen => q ∉ seen ∧ no.valid (insert q seen) ∧ yes.valid (insert q seen)

/-- Count leaves whose surviving candidate set is a singleton. -/
def Tree.solved (P : Q → Finset X) : {d : ℕ} → Tree Q d → Finset X → ℕ
  | _, .leaf, C => if C.card = 1 then 1 else 0
  | _, .node q no yes, C => no.solved P (C \ P q) + yes.solved P (C ∩ P q)

omit [DecidableEq Q] in
theorem Tree.solved_le_card (P : Q → Finset X) {d : ℕ} (t : Tree Q d)
    (C : Finset X) : t.solved P C ≤ C.card := by
  induction t generalizing C with
  | leaf => simp [Tree.solved]; split <;> omega
  | node q no yes ihno ihyes =>
    simp only [Tree.solved]
    have h := card_sdiff_add_card_inter C (P q)
    exact (Nat.add_le_add (ihno _) (ihyes _)).trans h.le

def TripleSparse (P : Q → Finset X) : Prop :=
  ∀ p r q, p ≠ r → p ≠ q → r ≠ q → ((P p ∩ P r) ∩ P q).card ≤ 1

theorem Tree.double_positive (P : Q → Finset X) (hs : TripleSparse P)
    {d : ℕ} (t : Tree Q d) (C : Finset X) (seen : Finset Q) (p r : Q)
    (hpr : p ≠ r) (hp : p ∈ seen) (hr : r ∈ seen)
    (hv : t.valid seen) (hC : C ⊆ P p ∩ P r) :
    t.solved P C ≤ d + 1 ∧ (d + 1 < C.card → t.solved P C ≤ d) := by
  induction t generalizing C seen with
  | leaf =>
    simp [Tree.solved]
    split <;> omega
  | @node d q no yes ihn ihy =>
    obtain ⟨hq, hn, hy⟩ := hv
    have hpq : p ≠ q := fun h => hq (h ▸ hp)
    have hrq : r ≠ q := fun h => hq (h ▸ hr)
    have hyes : (C ∩ P q).card ≤ 1 :=
      (card_le_card (inter_subset_inter hC (Subset.rfl))).trans (hs p r q hpr hpq hrq)
    have hsol := (yes.solved_le_card P _).trans hyes
    have hno := ihn (C \ P q) (insert q seen) (mem_insert_of_mem hp) (mem_insert_of_mem hr)
      hn (sdiff_subset.trans hC)
    have hsplit := card_sdiff_add_card_inter C (P q)
    simp only [Tree.solved]
    constructor
    · omega
    · intro hbig
      have hbig' : d + 1 < (C \ P q).card := by omega
      have := hno.2 hbig'
      omega

noncomputable def remaining (P : Q → Finset X) (C : Finset X) (N : Finset Q) : Finset X :=
  C.filter fun x => ∀ q ∈ N, x ∉ P q

omit [DecidableEq Q] in
private theorem mem_remaining {P : Q → Finset X} {C : Finset X} {N : Finset Q} {x : X} :
    x ∈ remaining P C N ↔ x ∈ C ∧ ∀ q ∈ N, x ∉ P q := by
  classical
  simp [remaining]

private theorem remaining_insert (P : Q → Finset X) (C : Finset X) (N : Finset Q) (q : Q) :
    remaining P C (insert q N) = remaining P C N \ P q := by
  ext x
  simp [mem_remaining, and_left_comm, and_comm]

omit [DecidableEq Q] in
private theorem remaining_subset (P : Q → Finset X) (C : Finset X) (N : Finset Q) :
    remaining P C N ⊆ C := fun _ hx => (mem_remaining.mp hx).1

private theorem card_remaining_add (P : Q → Finset X) (C : Finset X) (N : Finset Q)
    (s : ℕ) (h : ∀ q ∈ N, (C ∩ P q).card ≤ s) :
    C.card ≤ (remaining P C N).card + N.card * s := by
  induction N using Finset.induction_on with
  | empty => simp [remaining]
  | @insert q N hq ih =>
    rw [remaining_insert, card_insert_of_notMem hq, Nat.add_mul]
    have hcard := card_sdiff_add_card_inter (remaining P C N) (P q)
    have hsmall : (remaining P C N ∩ P q).card ≤ s :=
      (card_le_card (inter_subset_inter (remaining_subset P C N) Subset.rfl)).trans
        (h q (mem_insert_self q N))
    have hh := ih (fun r hr => h r (mem_insert_of_mem hr))
    omega


/-- The sets of objects responding positively to each query. Each positive slice is
partitioned into equally sized disjoint groups selected by distinguished queries. -/
structure Profile (P : Q → Finset X) (big : Q → Finset Q) (g b s lo : ℕ) : Prop where
  sparse : TripleSparse P
  big_card : ∀ p, (big p).card = g
  not_big : ∀ p, p ∉ big p
  group_card : ∀ p r, r ∈ big p → (P p ∩ P r).card = b
  group_disjoint : ∀ p r t, r ∈ big p → t ∈ big p → r ≠ t →
    Disjoint (P p ∩ P r) (P p ∩ P t)
  group_cover : ∀ p, (big p).biUnion (fun r => P p ∩ P r) = P p
  small_card : ∀ p r, p ≠ r → r ∉ big p → (P p ∩ P r).card ≤ s
  overlap : ∀ p r, p ≠ r → lo ≤ (P p ∩ P r).card

omit [DecidableEq Q] in
private theorem slice_card {P : Q → Finset X} {big : Q → Finset Q}
    {g b s lo : ℕ} (h : Profile P big g b s lo) (p : Q) :
    (P p).card = g*b := by
  rw [← h.group_cover p, card_biUnion]
  · calc
      _ = ∑ _r ∈ big p, b := sum_congr rfl (fun r hr => h.group_card p r hr)
      _ = _ := by simp [h.big_card]
  · intro r hr t ht hne
    exact h.group_disjoint p r t hr ht hne

private theorem remaining_group_le {P : Q → Finset X} {big : Q → Finset Q}
    {g b s lo : ℕ} (h : Profile P big g b s lo) (p r : Q)
    (N : Finset Q) (hr : r ∈ big p) (hpN : p ∉ N) (hrN : r ∉ N) :
    b ≤ (remaining P (P p ∩ P r) N).card + (N \ big p).card := by
  have heq : remaining P (P p ∩ P r) N =
      remaining P (P p ∩ P r) (N \ big p) := by
    ext x
    simp only [mem_remaining, mem_inter, mem_sdiff]
    constructor
    · rintro ⟨hx, hn⟩
      exact ⟨hx, fun q hq => hn q hq.1⟩
    · rintro ⟨hx, hn⟩
      refine ⟨hx, fun q hq hqx => ?_⟩
      by_cases hqb : q ∈ big p
      · have hqr : r ≠ q := fun eq => hrN (eq ▸ hq)
        exact Finset.disjoint_left.mp (h.group_disjoint p r q hr hqb hqr)
          (mem_inter.mpr hx) (mem_inter.mpr ⟨hx.1,hqx⟩)
      · exact hn q ⟨hq,hqb⟩ hqx
  rw [heq, ← h.group_card p r hr]
  have hb := card_remaining_add P (P p ∩ P r) (N \ big p) 1
    (fun q hq => h.sparse p r q
      (fun e => h.not_big p (e ▸ hr))
      (fun e => hpN (e ▸ (mem_sdiff.mp hq).1))
      (fun e => hrN (e ▸ (mem_sdiff.mp hq).1)))
  simpa using hb

omit [DecidableEq Q] in
private theorem remaining_inter (P : Q → Finset X) (C D : Finset X) (N : Finset Q) :
    remaining P (C ∩ D) N = remaining P C N ∩ D := by
  ext x
  simp [mem_remaining, and_assoc, and_left_comm, and_comm]

private theorem remaining_groups {P : Q → Finset X} {big : Q → Finset Q}
    {g b s lo : ℕ} (h : Profile P big g b s lo) (p : Q) (N : Finset Q) :
    (big p \ N).biUnion (fun r => remaining P (P p ∩ P r) N) =
      remaining P (P p) N := by
  ext x
  simp only [mem_biUnion, mem_sdiff, mem_remaining, mem_inter]
  constructor
  · rintro ⟨r,⟨hr,hn⟩,⟨hx,hxr⟩,hneg⟩
    exact ⟨hx,hneg⟩
  · rintro ⟨hx,hneg⟩
    have hx' : x ∈ (big p).biUnion (fun r => P p ∩ P r) := by
      rwa [h.group_cover p]
    obtain ⟨r,hr,hxr⟩ := mem_biUnion.mp hx'
    refine ⟨r,⟨hr,?_⟩,mem_inter.mp hxr,hneg⟩
    exact fun hn => hneg r hn (mem_inter.mp hxr).2

private theorem remaining_card_sum {P : Q → Finset X} {big : Q → Finset Q}
    {g b s lo : ℕ} (h : Profile P big g b s lo) (p : Q) (N : Finset Q) :
    (remaining P (P p) N).card =
      ∑ r ∈ big p \ N, (remaining P (P p ∩ P r) N).card := by
  rw [← remaining_groups h p N, card_biUnion]
  intro r hr t ht hne
  exact (h.group_disjoint p r t (mem_sdiff.mp hr).1 (mem_sdiff.mp ht).1 hne).mono
    (remaining_subset P _ N) (remaining_subset P _ N)

private theorem small_yes_card {P : Q → Finset X} {big : Q → Finset Q}
    {g b s lo : ℕ} (h : Profile P big g b s lo) (p q : Q) (N : Finset Q)
    (hpq : p ≠ q) (hq : q ∉ big p) :
    (remaining P (P p) N ∩ P q).card ≤ g - (N ∩ big p).card := by
  have heq : (big p \ N).biUnion
      (fun r => remaining P (P p ∩ P r) N ∩ P q) =
      remaining P (P p) N ∩ P q := by
    rw [← remaining_groups h p N]
    ext x
    simp only [mem_biUnion, mem_inter]
    aesop
  rw [← heq]
  calc
    _ ≤ ∑ r ∈ big p \ N, (remaining P (P p ∩ P r) N ∩ P q).card := card_biUnion_le
    _ ≤ ∑ _r ∈ big p \ N, 1 := by
      apply sum_le_sum
      intro r hr
      have hr' := (mem_sdiff.mp hr).1
      exact (card_le_card (inter_subset_inter (remaining_subset P _ N) Subset.rfl)).trans
        (h.sparse p r q (fun e => h.not_big p (e ▸ hr')) hpq (fun e => hq (e ▸ hr')))
    _ = _ := by simp [card_sdiff, h.big_card]


def bound (g s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, m => if g ≤ m then 0 else
    max (d+1 - (if m = 0 then 0 else 1) + bound g s d (m+1))
      (min s (min (g-m) (d+1)) + bound g s d m)

private theorem remaining_lower {P : Q → Finset X} {big : Q → Finset Q}
    {g b s lo : ℕ} (h : Profile P big g b s lo) (p : Q) (N : Finset Q)
    (hp : p ∉ N) :
    (g - (N ∩ big p).card) * (b - (N \ big p).card)
      ≤ (remaining P (P p) N).card := by
  rw [remaining_card_sum h p N]
  have hc : (big p \ N).card = g - (N ∩ big p).card := by
    rw [card_sdiff, h.big_card]
  rw [← hc]
  calc
    _ = ∑ _r ∈ big p \ N, (b - (N \ big p).card) := by simp
    _ ≤ _ := ?_
  apply sum_le_sum
  intro r hr
  have hl := remaining_group_le h p r N (mem_sdiff.mp hr).1 hp (mem_sdiff.mp hr).2
  omega

private theorem remaining_lower_total {P : Q → Finset X} {big : Q → Finset Q}
    {g b s lo : ℕ} (h : Profile P big g b s lo) (p : Q) (N : Finset Q)
    (hp : p ∉ N) :
    g*b ≤ (remaining P (P p) N).card +
      (N ∩ big p).card*b + (N \ big p).card*s := by
  have heq : remaining P (P p) N =
      remaining P (remaining P (P p) (N ∩ big p)) (N \ big p) := by
    ext x
    simp only [mem_remaining, mem_inter, mem_sdiff]
    constructor
    · rintro ⟨hx,hn⟩
      exact ⟨⟨hx,fun q hq => hn q hq.1⟩,fun q hq => hn q hq.1⟩
    · rintro ⟨⟨hx,hbig⟩,hsmall⟩
      exact ⟨hx,fun q hq => by
        by_cases hq' : q ∈ big p
        · exact hbig q ⟨hq,hq'⟩
        · exact hsmall q ⟨hq,hq'⟩⟩
  have h1 := card_remaining_add P (P p) (N ∩ big p) b
    (fun q hq => (h.group_card p q (mem_inter.mp hq).2).le)
  have h2 := card_remaining_add P (remaining P (P p) (N ∩ big p)) (N \ big p) s
    (fun q hq => (card_le_card (inter_subset_inter (remaining_subset P _ _) Subset.rfl)).trans
      (h.small_card p q (fun e => hp (e ▸ (mem_sdiff.mp hq).1)) (mem_sdiff.mp hq).2))
  rw [← heq] at h2
  rw [slice_card h p] at h1
  omega

private theorem one_positive_tail {P : Q → Finset X} {big : Q → Finset Q}
    {g b s lo : ℕ} (h : Profile P big g b s lo)
    (floor : ∀ m < g, 2 ≤ max (g*b - m*b - (b-m)*s) ((g-m)*m))
    (p : Q) (N : Finset Q) (hp : p ∉ N) (hN : N.card = b) :
    (remaining P (P p) N).card ≠ 1 := by
  let m := (N ∩ big p).card
  have hm : m ≤ g := by
    dsimp [m]
    rw [← h.big_card p]
    exact card_le_card inter_subset_right
  have hc := card_sdiff_add_card_inter N (big p)
  have hs : (N \ big p).card = b-m := by omega
  by_cases hmg : m < g
  · have hlo := remaining_lower h p N hp
    have ht := remaining_lower_total h p N hp
    have hf := floor m hmg
    change g*b ≤ _ + m*b + _ at ht
    change (g-m) * (b - _) ≤ _ at hlo
    rw [hs, Nat.sub_sub_self (by omega : m ≤ b)] at hlo
    rw [hs] at ht
    omega
  · have hb : (big p \ N).card = 0 := by rw [card_sdiff, h.big_card]; omega
    have hb' := card_eq_zero.mp hb
    rw [← remaining_groups h p N, hb']
    simp

theorem Tree.one_positive (P : Q → Finset X) (big : Q → Finset Q) {g b s lo : ℕ}
    (h : Profile P big g b s lo)
    (floor : ∀ m < g, 2 ≤ max (g*b - m*b - (b-m)*s) ((g-m)*m))
    {d : ℕ} (t : Tree Q d) (p : Q) (N : Finset Q) (hp : p ∉ N)
    (hN : N.card + d = b) (hv : t.valid (insert p N)) :
    t.solved P (remaining P (P p) N) ≤ bound g s d (N ∩ big p).card := by
  induction t generalizing N with
  | leaf =>
    simp only [Tree.solved, bound, Nat.le_zero]
    rw [ite_eq_right (one_positive_tail h floor p N hp (by omega))]
  | @node d q no yes ihn ihy =>
    obtain ⟨hq, hn, hy⟩ := hv
    have hpq : p ≠ q := fun e => hq (e ▸ mem_insert_self p N)
    have hqN : q ∉ N := fun e => hq (mem_insert_of_mem e)
    have hpN' : p ∉ insert q N := by simp [hp, hpq]
    have hN' : (insert q N).card + d = b := by rw [card_insert_of_notMem hqN]; omega
    have hno := ihn (insert q N) hpN' hN' (by simpa [insert_comm] using hn)
    rw [remaining_insert] at hno
    let m := (N ∩ big p).card
    have hs := card_sdiff_add_card_inter N (big p)
    have hmc : m ≤ g := by
      dsimp [m]
      rw [← h.big_card p]
      exact card_le_card inter_subset_right
    by_cases hmg : g ≤ m
    · have hb : (big p \ N).card = 0 := by rw [card_sdiff, h.big_card]; omega
      have hempty : remaining P (P p) N = ∅ := by
        rw [← remaining_groups h p N, card_eq_zero.mp hb]; simp
      rw [hempty]
      exact (Tree.solved_le_card P (.node q no yes) (∅ : Finset X)).trans (Nat.zero_le _)
    · simp only [Tree.solved, bound, m, ite_eq_right hmg]
      have hyes := yes.double_positive P h.sparse (remaining P (P p) N ∩ P q) (insert q (insert p N)) p q hpq
        (mem_insert_of_mem (mem_insert_self p N)) (mem_insert_self _ _) hy
        (inter_subset_inter (remaining_subset P (P p) N) Subset.rfl)
      by_cases hqb : q ∈ big p
      · have hstep : (insert q N ∩ big p).card = m+1 := by
          rw [insert_inter_of_mem hqb, card_insert_of_notMem (fun e => hqN (mem_inter.mp e).1)]
        rw [hstep] at hno
        have hgroup := remaining_group_le h p q N hqb hp hqN
        rw [remaining_inter] at hgroup
        have hsol : yes.solved P (remaining P (P p) N ∩ P q) ≤
            d+1 - (if m = 0 then 0 else 1) := by
          by_cases hm0 : m = 0
          · simpa [hm0] using hyes.1
          · have hbig : d + 1 < (remaining P (P p) N ∩ P q).card := by omega
            simpa [hm0] using hyes.2 hbig
        exact (Nat.add_le_add hno hsol).trans (by
          rw [Nat.add_comm]
          exact le_max_left _ _)
      · have hstep : (insert q N ∩ big p).card = m := by
          rw [insert_inter_of_notMem hqb]
        rw [hstep] at hno
        have hsmall := small_yes_card h p q N hpq hqb
        have hcard := yes.solved_le_card P (remaining P (P p) N ∩ P q)
        have hmax : (remaining P (P p) N ∩ P q).card ≤ s :=
          (card_le_card (inter_subset_inter (remaining_subset P _ _) Subset.rfl)).trans
            (h.small_card p q hpq hqb)
        have hh : yes.solved P (remaining P (P p) N ∩ P q) ≤
            min s (min (g-m) (d+1)) :=
          le_min (hcard.trans hmax) (le_min (hcard.trans hsmall) hyes.1)
        exact (Nat.add_le_add hno hh).trans (by
          rw [Nat.add_comm]
          exact le_max_right _ _)


/-- The first-positive branch is bounded by relaxing its number of earlier
negative group queries to any count at most the number of earlier queries. -/
def firstBound (g s b d : ℕ) : ℕ :=
  (range (b-d+1)).sup (bound g s d)

/-- Sum the independently maximized first-positive branch bounds. -/
def totalBound (g s b : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => firstBound g s b d + totalBound g s b d

private theorem no_positive_tail {P : Q → Finset X} {big : Q → Finset Q}
    {g b s lo : ℕ} (h : Profile P big g b s lo) (U : Finset X)
    (hU : ∀ q, P q ⊆ U) (large : g*b + b*(g*b-lo) + 1 < U.card)
    (N : Finset Q) (hN : N.card = b+1) :
    (remaining P U N).card ≠ 1 := by
  have hne : N.Nonempty := by
    apply card_pos.mp
    omega
  obtain ⟨p,hp⟩ := hne
  have hN' : (N.erase p).card = b := by rw [card_erase_of_mem hp, hN]; omega
  have heq : remaining P U N = remaining P (U \ P p) (N.erase p) := by
    rw [← insert_erase hp, remaining_insert]
    ext x
    simp only [mem_sdiff, mem_remaining]
    simp [and_assoc, and_left_comm, and_comm]
  have hcut := card_remaining_add P (U \ P p) (N.erase p) (g*b-lo) (by
    intro q hq
    have hpq : p ≠ q := (mem_erase.mp hq).1.symm
    have ht : ((U \ P p) ∩ P q) ⊆ P q \ P p := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2,(mem_sdiff.mp (mem_inter.mp hx).1).2⟩
    apply (card_le_card ht).trans
    rw [card_sdiff, slice_card h q]
    exact Nat.sub_le_sub_left (h.overlap p q hpq) _)
  rw [← heq, hN'] at hcut
  have hcard := card_sdiff_add_card_eq_card (hU p)
  rw [slice_card h p] at hcard
  omega

theorem Tree.all_negative_spine (P : Q → Finset X) (big : Q → Finset Q) {g b s lo : ℕ}
    (h : Profile P big g b s lo)
    (floor : ∀ m < g, 2 ≤ max (g*b - m*b - (b-m)*s) ((g-m)*m))
    (U : Finset X) (hU : ∀ q, P q ⊆ U)
    (large : g*b + b*(g*b-lo) + 1 < U.card)
    {d : ℕ} (t : Tree Q d) (N : Finset Q) (hN : N.card+d = b+1)
    (hv : t.valid N) :
    t.solved P (remaining P U N) ≤ totalBound g s b d := by
  induction t generalizing N with
  | leaf =>
    simp only [Tree.solved, totalBound, Nat.le_zero]
    rw [ite_eq_right (no_positive_tail h U hU large N (by omega))]
  | @node d q no yes ihn ihy =>
    obtain ⟨hq, hn, hy⟩ := hv
    have hN' : (insert q N).card + d = b+1 := by rw [card_insert_of_notMem hq]; omega
    have hno := ihn (insert q N) hN' hn
    rw [remaining_insert] at hno
    have hEq : remaining P U N ∩ P q = remaining P (P q) N := by
      rw [← remaining_inter, inter_eq_right.mpr (hU q)]
    have hyes := yes.one_positive P big h floor q N hq (by omega) hy
    rw [← hEq] at hyes
    have hm : (N ∩ big q).card ∈ range (b-d+1) := by
      rw [mem_range]
      have hle : (N ∩ big q).card ≤ N.card := card_le_card inter_subset_left
      omega
    have hfirst : bound g s d (N ∩ big q).card ≤ firstBound g s b d :=
      le_sup (f := bound g s d) hm
    simp only [Tree.solved, totalBound]
    exact (Nat.add_le_add hno (hyes.trans hfirst)).trans (by omega)

/-- The full-depth singleton identification bound for every non-repeating strategy. -/
private theorem Tree.solved_le_totalBound (P : Q → Finset X) (big : Q → Finset Q) {g b s lo : ℕ}
    (h : Profile P big g b s lo)
    (floor : ∀ m < g, 2 ≤ max (g*b - m*b - (b-m)*s) ((g-m)*m))
    (U : Finset X) (hU : ∀ q, P q ⊆ U)
    (large : g*b + b*(g*b-lo) + 1 < U.card)
    (t : Tree Q (b+1)) (hv : t.valid ∅) :
    t.solved P U ≤ totalBound g s b (b+1) := by
  have ht := t.all_negative_spine P big h floor U hU large ∅ (by simp) hv
  simpa [remaining] using ht


/-- The answer history induced by a target and a fixed adaptive strategy. -/
def Tree.transcript (P : Q → Finset X) : {d : ℕ} → Tree Q d → X → List Bool
  | _, .leaf, _ => []
  | _, .node q no yes, x =>
    if x ∈ P q then true :: yes.transcript P x else false :: no.transcript P x

/-- An object is identified exactly when its history fiber in the candidate set is a singleton. -/
def Tree.identified (P : Q → Finset X) {d : ℕ} (t : Tree Q d) (C : Finset X) : Finset X :=
  C.filter fun x => ∀ y ∈ C, t.transcript P y = t.transcript P x → y = x

omit [DecidableEq Q] in
private theorem eq_leaf_split (P : Q → Finset X) {d : ℕ}
    (q : Q) (no yes : Tree Q d) (C : Finset X) :
    (Tree.node q no yes).identified P C =
      no.identified P (C \ P q) ∪ yes.identified P (C ∩ P q) := by
  ext x
  simp only [Tree.identified, mem_filter, mem_union, mem_sdiff, mem_inter]
  by_cases hx : x ∈ P q
  · simp only [hx, not_true_eq_false, and_false, false_and, false_or, and_true]
    constructor
    · rintro ⟨hC,hid⟩
      exact ⟨hC, fun y hy he => hid y hy.1 (by simp [Tree.transcript, hx, hy.2, he])⟩
    · rintro ⟨hC,hid⟩
      refine ⟨hC, fun y hy he => ?_⟩
      by_cases hy' : y ∈ P q
      · exact hid y ⟨hy,hy'⟩ (by simpa [Tree.transcript,hx,hy'] using he)
      · simp [Tree.transcript,hx,hy'] at he
  · simp only [hx, not_false_eq_true, and_true, and_false, false_and, or_false]
    constructor
    · rintro ⟨hC,hid⟩
      exact ⟨hC, fun y hy he => hid y hy.1 (by simp [Tree.transcript,hx,hy.2,he])⟩
    · rintro ⟨hC,hid⟩
      refine ⟨hC, fun y hy he => ?_⟩
      by_cases hy' : y ∈ P q
      · simp [Tree.transcript,hx,hy'] at he
      · exact hid y ⟨hy,hy'⟩ (by simpa [Tree.transcript,hx,hy'] using he)

omit [DecidableEq Q] in
theorem Tree.solved_eq_card_identified (P : Q → Finset X) {d : ℕ}
    (t : Tree Q d) (C : Finset X) :
    t.solved P C = (t.identified P C).card := by
  induction t generalizing C with
  | leaf =>
    simp only [Tree.solved, Tree.identified, Tree.transcript, forall_true_left]
    by_cases hc : C.card = 1
    · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
      have hfilter : ({x} : Finset X).filter (fun z => ∀ y ∈ ({x} : Finset X), y = z) = {x} := by
        ext z
        simp [eq_comm]
      rw [hfilter]
      simp
    · have hempty : C.filter (fun x => ∀ y ∈ C, y = x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hx,hall⟩ := mem_filter.mp hx
        apply hc
        apply card_eq_one.mpr
        refine ⟨x,?_⟩
        ext y
        simp only [mem_singleton]
        exact ⟨fun hy => hall y hy,fun he => he.symm ▸ hx⟩
      rw [hempty]
      simp [hc]
  | node q no yes ihn ihy =>
    rw [eq_leaf_split, card_union_of_disjoint]
    · simp [Tree.solved, ihn, ihy]
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_inter.mp (mem_filter.mp hy).1).2

/-- Every non-repeating decision tree identifies at most the recursive sum of
the first-positive branch bounds, under the stated incidence and tail hypotheses. -/
theorem Tree.identified_le_totalBound (P : Q → Finset X) (big : Q → Finset Q) {g b s lo : ℕ}
    (h : Profile P big g b s lo)
    (floor : ∀ m < g, 2 ≤ max (g*b - m*b - (b-m)*s) ((g-m)*m))
    (U : Finset X) (hU : ∀ q, P q ⊆ U)
    (large : g*b + b*(g*b-lo) + 1 < U.card)
    (t : Tree Q (b+1)) (hv : t.valid ∅) :
    (t.identified P U).card ≤ totalBound g s b (b+1) := by
  rw [← t.solved_eq_card_identified P]
  exact t.solved_le_totalBound P big h floor U hU large hv

end D5.S3.ConceptDynamics.Coding.DecisionTrees.GroupedQueryBound
