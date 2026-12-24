/- GID: D5/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Permutohedra/RossiGreedyIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A least-label rule produces the unique rising chain above the bottom face. -/
import D5.S3.Combinatorics.Geometry.Permutohedra.RossiCutLocality
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Chain

/-! Strict EL labeling on the intervals of the Rossi face lattice above bottom. -/

namespace Rossi.GreedyIntervals

open Finset CutLocality D5.S3.Combinatorics.Graph.PrefixHamming

noncomputable section
open scoped Classical

variable {n : ℕ}

/-- Ranks of cuts that are present. Cut ranks survive deletion unchanged. -/
abbrev present (p : OrderedPartition n) : Finset (Rank n) := occupied p.toCuts

/-- Cuts that can be deleted on the way to the upper endpoint. -/
def available (p q : OrderedPartition n) : Finset (Rank n) := present p \ present q

private def rightWhere (p : OrderedPartition n) (d : Rank n) (P : Rank n → Prop) :
    Finset (Rank n) := (present p).filter fun e => d < e ∧ P e

private theorem mem_rightWhere {p : OrderedPartition n} {d e : Rank n}
    {P : Rank n → Prop} : e ∈ rightWhere p d P ↔ e ∈ present p ∧ d < e ∧ P e :=
  mem_filter

def badRight (p : OrderedPartition n) (d : Rank n) : Finset (Rank n) :=
  rightWhere p d (BadAtRank p)

def goodRight (p : OrderedPartition n) (d : Rank n) : Finset (Rank n) :=
  rightWhere p d (fun e => ¬ BadAtRank p e)

@[simp] theorem mem_badRight {p : OrderedPartition n} {d e : Rank n} :
    e ∈ badRight p d ↔ e ∈ present p ∧ d < e ∧ BadAtRank p e := mem_filter

@[simp] theorem mem_goodRight {p : OrderedPartition n} {d e : Rank n} :
    e ∈ goodRight p d ↔ e ∈ present p ∧ d < e ∧ ¬ BadAtRank p e := by
  exact mem_rightWhere (P := fun f => ¬ BadAtRank p f)

def sourceRank (p : OrderedPartition n) : ℕ := n - (p.separators + 1)

private theorem separators_succ_le (p : OrderedPartition n) : p.separators + 1 ≤ n := by
  simpa using Fintype.card_le_of_surjective _ p.onto

theorem sourceRank_eq (p : OrderedPartition n) :
    sourceRank p = (rank (p.toCuts : Face n)).toNat := by
  rw [p.rank_toCuts]
  simp only [sourceRank]
  omega

private theorem sourceRank_mergeAt (p : OrderedPartition n) (i : Fin p.separators) :
    sourceRank (mergeAt p i) = sourceRank p + 1 := by
  have hs := separators_succ_le p
  have hi := i.isLt
  simp only [sourceRank, mergeAt]
  omega

private theorem card_present (p : OrderedPartition n) : (present p).card = p.separators := by
  have he : present p = univ.image (cutRank p) := by
    ext d
    simp [mem_occupied_iff_cutRank]
  rw [he, card_image_of_injective _ (cutRank_strictMono p).injective, card_univ,
    Fintype.card_fin]

private theorem cutRank_mem (p : OrderedPartition n) (i : Fin p.separators) :
    cutRank p i ∈ present p := mem_occupied_iff_cutRank.mpr ⟨i, rfl⟩

private theorem rightWhere_card_le {p : OrderedPartition n} {d : Rank n}
    (hd : d ∈ present p) (P : Rank n → Prop) :
    (rightWhere p d P).card ≤ p.separators - 1 := by
  have h : rightWhere p d P ⊆ (present p).erase d := by
    intro e he
    obtain ⟨he, hde, _⟩ := mem_filter.mp he
    exact mem_erase.mpr ⟨ne_of_gt hde, he⟩
  simpa [card_erase_of_mem hd, card_present] using card_le_card h

private theorem sourceRank_add_rightWhere_le {p : OrderedPartition n} {d : Rank n}
    (hd : d ∈ present p) (P : Rank n → Prop) :
    sourceRank p + (rightWhere p d P).card ≤ n - 2 := by
  have hs := separators_succ_le p
  have hsep : 0 < p.separators := by
    obtain ⟨i, _⟩ := mem_occupied_iff_cutRank.mp hd
    exact Nat.zero_lt_of_lt i.isLt
  have hc := rightWhere_card_le hd P
  simp only [sourceRank]
  omega

private theorem choose_gap (hn : 2 ≤ n) : 2 * (n - 2) < n.choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 = (m + 1) + 1 by omega, Nat.choose_succ_succ',
    Nat.choose_one_right, Nat.choose_succ_succ', Nat.choose_one_right]
  omega

/-- The strict merge label counts all cuts of the relevant status to the right. -/
def mergeLabel (p : OrderedPartition n) (d : Rank n) : ℕ :=
  if BadAtRank p d then sourceRank p + (badRight p d).card
  else n.choose 2 - (goodRight p d).card

private theorem bad_label_le {p : OrderedPartition n} {d : Rank n}
    (hd : d ∈ present p) (hb : BadAtRank p d) : mergeLabel p d ≤ n - 2 := by
  rw [mergeLabel, ite_eq_left hb]
  exact sourceRank_add_rightWhere_le hd (BadAtRank p)

private theorem good_label_ge {p : OrderedPartition n} {d : Rank n}
    (hd : d ∈ present p) (hg : ¬ BadAtRank p d) :
    n.choose 2 - (n - 2) ≤ mergeLabel p d := by
  have hs := separators_succ_le p
  have hc := rightWhere_card_le hd (fun e => ¬ BadAtRank p e)
  change (goodRight p d).card ≤ _ at hc
  simp only [mergeLabel, ite_eq_right hg]
  omega

private theorem merge_label_le (hn : 2 ≤ n) {p : OrderedPartition n} {d : Rank n}
    (hd : d ∈ present p) : mergeLabel p d ≤ n.choose 2 := by
  by_cases hb : BadAtRank p d
  · have := bad_label_le hd hb
    have := choose_gap hn
    omega
  · simp [mergeLabel, hb]

private theorem bad_label_lt_good (hn : 2 ≤ n) {p q : OrderedPartition n} {d e : Rank n}
    (hd : d ∈ present p) (he : e ∈ present q)
    (hb : BadAtRank p d) (hg : ¬ BadAtRank q e) :
    mergeLabel p d < mergeLabel q e := by
  have := bad_label_le hd hb
  have := good_label_ge he hg
  have := choose_gap hn
  omega

private theorem rightWhere_card_lt {p : OrderedPartition n} {d e : Rank n}
    (hde : d < e) (he : e ∈ present p) {P : Rank n → Prop} (hp : P e) :
    (rightWhere p e P).card < (rightWhere p d P).card := by
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).mpr
  · exact ⟨e, mem_filter.mpr ⟨he, hde, hp⟩, fun h => (lt_irrefl e) (mem_filter.mp h).2.1⟩
  · intro f hf
    obtain ⟨hf, hef, hpf⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hf, hde.trans hef, hpf⟩

private theorem bad_label_order {p : OrderedPartition n} {d e : Rank n}
    (hde : d < e) (he : e ∈ present p) (hdBad : BadAtRank p d) (heBad : BadAtRank p e) :
    mergeLabel p e < mergeLabel p d := by
  have hc := rightWhere_card_lt hde he heBad
  change (badRight p e).card < (badRight p d).card at hc
  simp only [mergeLabel, ite_eq_left hdBad, ite_eq_left heBad]
  omega

private theorem good_label_order (hn : 2 ≤ n) {p : OrderedPartition n} {d e : Rank n}
    (hde : d < e) (hd : d ∈ present p) (he : e ∈ present p)
    (hdGood : ¬ BadAtRank p d) (heGood : ¬ BadAtRank p e) :
    mergeLabel p d < mergeLabel p e := by
  have hc := rightWhere_card_lt (P := fun f => ¬ BadAtRank p f) hde he heGood
  change (goodRight p e).card < (goodRight p d).card at hc
  have hd' := rightWhere_card_le hd (fun e => ¬ BadAtRank p e)
  change (goodRight p d).card ≤ _ at hd'
  have := separators_succ_le p
  have := choose_gap hn
  simp only [mergeLabel, ite_eq_right hdGood, ite_eq_right heGood]
  omega

/-- Select the largest available bad rank, or the smallest available rank if all are good. -/
private def Greedy (p : OrderedPartition n) (s : Finset (Rank n)) (d : Rank n) : Prop :=
  d ∈ s ∧
    ((BadAtRank p d ∧ ∀ e ∈ s, BadAtRank p e → e ≤ d) ∨
      ((∀ e ∈ s, ¬ BadAtRank p e) ∧ ∀ e ∈ s, d ≤ e))

private theorem exists_greedy (p : OrderedPartition n) {s : Finset (Rank n)} (hs : s.Nonempty) :
    ∃ d, Greedy p s d := by
  let b := s.filter (BadAtRank p)
  by_cases hb : b.Nonempty
  · let d := b.max' hb
    obtain ⟨hd, hdBad⟩ := mem_filter.mp (max'_mem b hb)
    exact ⟨d, hd, Or.inl ⟨hdBad, fun e he heBad => le_max' b e (mem_filter.mpr ⟨he, heBad⟩)⟩⟩
  · let d := s.min' hs
    refine ⟨d, min'_mem s hs, Or.inr ⟨?_, fun e he => min'_le s e he⟩⟩
    exact fun e he heBad => hb ⟨e, mem_filter.mpr ⟨he, heBad⟩⟩

private theorem greedy_label_lt (hn : 2 ≤ n) {p : OrderedPartition n} {s : Finset (Rank n)}
    (hs : s ⊆ present p) {d e : Rank n} (hd : Greedy p s d) (he : e ∈ s) (hne : d ≠ e) :
    mergeLabel p d < mergeLabel p e := by
  rcases hd.2 with ⟨hdBad, hmax⟩ | ⟨hall, hmin⟩
  · by_cases heBad : BadAtRank p e
    · exact bad_label_order (lt_of_le_of_ne (hmax e he heBad) hne.symm) (hs hd.1) heBad hdBad
    · exact bad_label_lt_good hn (hs hd.1) (hs he) hdBad heBad
  · exact good_label_order hn (lt_of_le_of_ne (hmin e he) hne) (hs hd.1) (hs he)
      (hall d hd.1) (hall e he)

private theorem available_mergeAt (p q : OrderedPartition n) (i : Fin p.separators) :
    available (mergeAt p i) q = (available p q).erase (cutRank p i) := by
  ext e
  simp only [available, occupied_mergeAt, mem_sdiff, mem_erase]
  tauto

private theorem merges_of_available {p q : OrderedPartition n} (hpq : MergesAdjacent p q)
    {i : Fin p.separators} (hi : cutRank p i ∈ available p q) :
    MergesAdjacent (mergeAt p i) q := (availableRank_iff hpq i).mp hi

private theorem present_of_available {p q : OrderedPartition n} {d : Rank n}
    (hd : d ∈ available p q) : d ∈ present p := (mem_sdiff.mp hd).1

private theorem mem_after {p : OrderedPartition n} (i : Fin p.separators) {d : Rank n} :
    d ∈ present (mergeAt p i) ↔ d ≠ cutRank p i ∧ d ∈ present p := by
  change d ∈ occupied (mergeAt p i).toCuts ↔ _
  rw [occupied_mergeAt, mem_erase]

private theorem good_status_after {p : OrderedPartition n} {i : Fin p.separators}
    (hi : ¬ BadAtRank p (cutRank p i)) {d : Rank n} (hd : d ∈ present (mergeAt p i)) :
    BadAtRank (mergeAt p i) d ↔ BadAtRank p d :=
  badAtRank_iff_of_good_merge (fun h => hi ((badAtRank_cutRank p i).mpr h)) hd

/-- The count cannot fall on a bad-to-bad greedy step. A newly bad cut to the
right of the deletion has no old cut between it and the deletion. -/
private theorem bad_right_subset_after_greedy {p q : OrderedPartition n}
    {i : Fin p.separators} {e : Rank n}
    (hmax : ∀ f ∈ available p q, BadAtRank p f → f ≤ cutRank p i)
    (he : e ∈ available (mergeAt p i) q) (heBad : BadAtRank (mergeAt p i) e) :
    badRight p (cutRank p i) ⊆ badRight (mergeAt p i) e := by
  intro f hf
  obtain ⟨hf, hif, hfBad⟩ := mem_badRight.mp hf
  have hfAfter : f ∈ present (mergeAt p i) := (mem_after i).mpr ⟨ne_of_gt hif, hf⟩
  have hef : e < f := by
    by_contra! hfe
    have heAfter := present_of_available he
    have hie := hif.trans_le hfe
    have heBefore : e ∈ available p q := by
      rw [available_mergeAt] at he
      exact (mem_erase.mp he).2
    have heGood : ¬ BadAtRank p e := fun h => hie.not_ge (hmax e heBefore h)
    rcases eq_or_lt_of_le hfe with h | h
    · exact heGood (h ▸ hfBad)
    · exact heGood ((badAtRank_iff_of_between i heAfter hf (Or.inr ⟨hif, h⟩)).mp heBad)
  exact mem_badRight.mpr ⟨hfAfter, hef, badAtRank_persists i hfAfter hfBad⟩

/-- A pending bad cut between the old and new deletion forces the bad count down. -/
private theorem bad_right_card_lt_of_crossing {p : OrderedPartition n}
    {i : Fin p.separators} {j e : Rank n}
    (hj : j ∈ present p) (hjBad : BadAtRank p j) (hij : cutRank p i < j) (hje : j ≤ e) :
    (badRight (mergeAt p i) e).card < (badRight p (cutRank p i)).card := by
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).mpr
  · exact ⟨j, mem_badRight.mpr ⟨hj, hij, hjBad⟩,
      fun h => (not_lt_of_ge hje) (mem_badRight.mp h).2.1⟩
  · intro f hf
    obtain ⟨hfAfter, hef, hfBad⟩ := mem_badRight.mp hf
    have hjf := hje.trans_lt hef
    have hfBefore := ((mem_after i).mp hfAfter).2
    exact mem_badRight.mpr ⟨hfBefore, hij.trans hjf,
      (badAtRank_iff_of_between i hfAfter hj (Or.inr ⟨hij, hjf⟩)).mp hfBad⟩

private theorem good_right_card_lt_of_forward {p : OrderedPartition n} {i : Fin p.separators}
    {e : Rank n} (hi : ¬ BadAtRank p (cutRank p i))
    (he : e ∈ present (mergeAt p i)) (heGood : ¬ BadAtRank (mergeAt p i) e)
    (hie : cutRank p i < e) :
    (goodRight (mergeAt p i) e).card < (goodRight p (cutRank p i)).card := by
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).mpr
  · exact ⟨e, mem_goodRight.mpr ⟨((mem_after i).mp he).2, hie,
        heGood ∘ (good_status_after hi he).mpr⟩,
      fun h => (lt_irrefl e) (mem_goodRight.mp h).2.1⟩
  · intro f hf
    obtain ⟨hfAfter, hef, hfGood⟩ := mem_goodRight.mp hf
    exact mem_goodRight.mpr ⟨((mem_after i).mp hfAfter).2, hie.trans hef,
      hfGood ∘ (good_status_after hi hfAfter).mpr⟩

private theorem good_right_subset_of_backward {p : OrderedPartition n} {i : Fin p.separators}
    {e : Rank n} (hi : ¬ BadAtRank p (cutRank p i)) (hei : e < cutRank p i) :
    goodRight p (cutRank p i) ⊆ goodRight (mergeAt p i) e := by
  intro f hf
  obtain ⟨hf, hif, hfGood⟩ := mem_goodRight.mp hf
  have hfAfter : f ∈ present (mergeAt p i) := (mem_after i).mpr ⟨ne_of_gt hif, hf⟩
  exact mem_goodRight.mpr ⟨hfAfter, hei.trans hif, hfGood ∘ (good_status_after hi hfAfter).mp⟩

private theorem after_of_available {p q : OrderedPartition n} {i : Fin p.separators}
    {e : Rank n} (he : e ∈ available (mergeAt p i) q) :
    e ≠ cutRank p i ∧ e ∈ available p q := by
  rw [available_mergeAt, mem_erase] at he
  exact he

private theorem after_greedy_lt (hn : 2 ≤ n) {p q : OrderedPartition n}
    {i : Fin p.separators} {e : Rank n}
    (hi : Greedy p (available p q) (cutRank p i))
    (he : Greedy (mergeAt p i) (available (mergeAt p i) q) e) :
    mergeLabel p (cutRank p i) < mergeLabel (mergeAt p i) e := by
  have hiMem := cutRank_mem p i
  have heMem := present_of_available he.1
  rcases hi.2 with ⟨hiBad, hmax⟩ | ⟨hall, hmin⟩
  · by_cases heBad : BadAtRank (mergeAt p i) e
    · have hc := card_le_card (bad_right_subset_after_greedy hmax he.1 heBad)
      simp only [mergeLabel, ite_eq_left hiBad, ite_eq_left heBad, sourceRank_mergeAt]
      omega
    · exact bad_label_lt_good hn hiMem heMem hiBad heBad
  · obtain ⟨hne, heBefore⟩ := after_of_available he.1
    have hiGood := hall _ hi.1
    have heGood := hall e heBefore ∘ (good_status_after hiGood heMem).mp
    have hie := lt_of_le_of_ne (hmin e heBefore) (Ne.symm hne)
    have hc := good_right_card_lt_of_forward hiGood heMem heGood hie
    have hc' := rightWhere_card_le hiMem (fun f => ¬ BadAtRank p f)
    change (goodRight p (cutRank p i)).card ≤ _ at hc'
    have := separators_succ_le p
    have := choose_gap hn
    simp only [mergeLabel, ite_eq_right hiGood, ite_eq_right heGood]
    omega

/-- If the tail starts greedily, a strictly rising first step is also greedy. -/
private theorem greedy_of_lt_after (hn : 2 ≤ n) {p q : OrderedPartition n}
    {i : Fin p.separators} {e : Rank n} (hi : cutRank p i ∈ available p q)
    (he : Greedy (mergeAt p i) (available (mergeAt p i) q) e)
    (hlt : mergeLabel p (cutRank p i) < mergeLabel (mergeAt p i) e) :
    Greedy p (available p q) (cutRank p i) := by
  have hiMem := cutRank_mem p i
  have heMem := present_of_available he.1
  have heBefore := (after_of_available he.1).2
  have pending {j : Rank n} (hj : j ∈ available p q) (hne : j ≠ cutRank p i) :
      j ∈ available (mergeAt p i) q := by
    rw [available_mergeAt, mem_erase]
    exact ⟨hne, hj⟩
  refine ⟨hi, ?_⟩
  by_cases hiBad : BadAtRank p (cutRank p i)
  · refine Or.inl ⟨hiBad, fun j hj hjBad => ?_⟩
    by_contra! hij
    have hjAfter := pending hj (ne_of_gt hij)
    have hjBadAfter := badAtRank_persists i (present_of_available hjAfter) hjBad
    rcases he.2 with ⟨heBad, hmax⟩ | ⟨hall, _⟩
    · have hc := bad_right_card_lt_of_crossing (present_of_available hj) hjBad hij
        (hmax j hjAfter hjBadAfter)
      simp only [mergeLabel, ite_eq_left hiBad, ite_eq_left heBad, sourceRank_mergeAt] at hlt
      omega
    · exact hall j hjAfter hjBadAfter
  · have hall : ∀ j ∈ available p q, ¬ BadAtRank p j := by
      intro j hj hjBad
      have hne : j ≠ cutRank p i := fun h => hiBad (h ▸ hjBad)
      have hjAfter := pending hj hne
      have hjBadAfter := badAtRank_persists i (present_of_available hjAfter) hjBad
      rcases he.2 with ⟨heBad, _⟩ | ⟨hall, _⟩
      · exact (bad_label_lt_good hn heMem hiMem heBad hiBad).asymm hlt
      · exact hall j hjAfter hjBadAfter
    refine Or.inr ⟨hall, fun j hj => ?_⟩
    by_contra! hji
    have hjAfter := pending hj (ne_of_lt hji)
    have heGood := hall e heBefore ∘ (good_status_after hiBad heMem).mp
    rcases he.2 with ⟨heBad, _⟩ | ⟨_, hmin⟩
    · exact heGood heBad
    · have hc := card_le_card (good_right_subset_of_backward hiBad
        ((hmin j hjAfter).trans_lt hji))
      simp only [mergeLabel, ite_eq_right hiBad, ite_eq_right heGood] at hlt
      omega

/-- All choices of the first cover at an ordered partition are single merges. -/
private theorem mergeCover (p : OrderedPartition n) (i : Fin p.separators) :
    (p.toCuts : Face n) ⋖ ((mergeAt p i).toCuts : Face n) := by
  rw [mergeAt_toCuts]
  exact cover_deleteCut p.toCuts (mem_image_of_mem _ (mem_univ _))

private theorem present_sdiff_merge (p : OrderedPartition n) (i : Fin p.separators) :
    present p \ present (mergeAt p i) = {cutRank p i} := by
  ext d
  change d ∈ occupied p.toCuts \ occupied (mergeAt p i).toCuts ↔ _
  rw [occupied_mergeAt]
  have hi := cutRank_mem p i
  simp only [mem_sdiff, mem_erase, mem_singleton]
  by_cases he : d = cutRank p i <;> simp [he, hi]

/-- Above-bottom labels are functions of the edge endpoints. Zero is the default
at the bottom or when there is no deleted cut. -/
def edgeLabel (hn : 2 ≤ n) (x y : Face n) : ℕ :=
  WithBot.recBotCoe 0 (fun a =>
    WithBot.recBotCoe 0 (fun b =>
      let s := occupied a \ occupied b
      if h : s.Nonempty then
        mergeLabel ((orderedPartitionsEquiv (by omega : 1 ≤ n)).symm a) (s.min' h)
      else 0) y) x

theorem edgeLabel_merge (hn : 2 ≤ n) (p : OrderedPartition n) (i : Fin p.separators) :
    edgeLabel hn p.toCuts (mergeAt p i).toCuts = mergeLabel p (cutRank p i) := by
  have hp : (orderedPartitionsEquiv (by omega : 1 ≤ n)).symm p.toCuts = p :=
    (orderedPartitionsEquiv _).symm_apply_apply p
  simp only [edgeLabel, WithBot.recBotCoe_coe, hp]
  change (if h : (present p \ present (mergeAt p i)).Nonempty then
    mergeLabel p ((present p \ present (mergeAt p i)).min' h) else 0) = _
  have hs : (present p \ present (mergeAt p i)).Nonempty := by
    rw [present_sdiff_merge]
    exact singleton_nonempty _
  rw [dite_eq_left hs]
  congr 1
  have hm (d : Rank n) : d ∈ present p \ present (mergeAt p i) → d = cutRank p i := by
    rw [present_sdiff_merge, mem_singleton]
    exact id
  exact hm _ (min'_mem _ hs)

private theorem exists_partition_of_ne_bot (hn : 2 ≤ n) {x : Face n} (hx : x ≠ ⊥) :
    ∃ p : OrderedPartition n, (p.toCuts : Face n) = x := by
  cases x using WithBot.recBotCoe
  · exact (hx rfl).elim
  rename_i a
  let e := orderedPartitionsEquiv (show 1 ≤ n by omega)
  exact ⟨e.symm a, congrArg (fun c : CutChain n => (c : Face n)) (e.apply_symm_apply a)⟩

private theorem exists_merge_of_cover {p : OrderedPartition n} {z : Face n}
    (h : (p.toCuts : Face n) ⋖ z) :
    ∃ i, z = ((mergeAt p i).toCuts : Face n) := by
  cases z using WithBot.recBotCoe
  · exact (not_lt_bot h.lt).elim
  rename_i z
  obtain ⟨i, hi, _⟩ := cover_iff_existsUnique_mergeAt.mp h
  exact ⟨i, congrArg (fun c : CutChain n => (c : Face n)) hi⟩

theorem edgeLabel_le (hn : 2 ≤ n) (x y : Face n) :
    edgeLabel hn x y ≤ n.choose 2 := by
  cases x using WithBot.recBotCoe
  · simp [edgeLabel]
  rename_i a
  cases y using WithBot.recBotCoe
  · simp [edgeLabel]
  rename_i b
  simp only [edgeLabel, WithBot.recBotCoe_coe]
  split
  · rename_i h
    apply merge_label_le hn
    change (occupied a \ occupied b).min' h ∈
      occupied ((orderedPartitionsEquiv (by omega : 1 ≤ n)).symm a).toCuts
    rw [show ((orderedPartitionsEquiv (by omega : 1 ≤ n)).symm a).toCuts = a from
      (orderedPartitionsEquiv _).apply_symm_apply a]
    exact (mem_sdiff.mp (min'_mem _ h)).1
  · exact Nat.zero_le _

private theorem merge_face_injective (p : OrderedPartition n) :
    Function.Injective (fun i => ((mergeAt p i).toCuts : Face n)) := by
  intro i j h
  have hcuts := WithBot.coe_injective h
  have he : present p \ present (mergeAt p i) = present p \ present (mergeAt p j) :=
    congrArg (fun a : CutChain n => present p \ occupied a) hcuts
  rw [present_sdiff_merge, present_sdiff_merge] at he
  exact (cutRank_strictMono p).injective (singleton_inj.mp he)

private theorem eq_of_available_empty (hn : 2 ≤ n) {p q : OrderedPartition n}
    (hpq : MergesAdjacent p q) (h : available p q = ∅) : p = q := by
  apply (orderedPartitionsEquiv (by omega : 1 ≤ n)).injective
  apply CutChain.ext_cuts
  have hpq' := (mergesAdjacent_iff p q).mp hpq
  refine Subset.antisymm ?_ hpq'
  intro c hc
  obtain ⟨i, _, rfl⟩ := mem_image.mp hc
  by_contra hcut
  have hm := (availableIndex_iff hpq i).mp hcut
  have ha := (availableRank_iff hpq i).mpr hm
  change cutRank p i ∈ available p q at ha
  rw [h] at ha
  exact notMem_empty _ ha

/-- A saturated chain is a finite path of covers between its two endpoints. -/
inductive SaturatedChain : Face n → Face n → Type
  | nil (x : Face n) : SaturatedChain x x
  | cons {x y z : Face n} (cover : x ⋖ y) (tail : SaturatedChain y z) : SaturatedChain x z

namespace SaturatedChain

theorem le {x y : Face n} (c : SaturatedChain x y) : x ≤ y := by
  induction c with
  | nil => exact le_rfl
  | cons h _ ih => exact h.lt.le.trans ih

def word (label : Face n → Face n → ℕ) : {x y : Face n} → SaturatedChain x y → List ℕ
  | _, _, .nil _ => []
  | x, _, .cons (y := y) _ tail => label x y :: tail.word label

private def next : {x y : Face n} → SaturatedChain x y → Option (Face n)
  | _, _, .nil _ => none
  | _, _, .cons (y := y) _ _ => some y

theorem eq_nil (x : Face n) (c : SaturatedChain x x) : c = .nil x := by
  generalize he : x = y at c
  cases c with
  | nil => rfl
  | cons h tail => exact (h.lt.not_ge (he ▸ tail.le)).elim

end SaturatedChain

private theorem available_of_chain_step {p q : OrderedPartition n} (i : Fin p.separators)
    (tail : SaturatedChain ((mergeAt p i).toCuts : Face n) (q.toCuts : Face n)) :
    cutRank p i ∈ available p q := by
  have h := WithBot.coe_le_coe.mp tail.le
  have hpq := (mergesAdjacent_iff p q).mpr
    ((WithBot.coe_le_coe.mp (mergeCover p i).lt.le).trans h)
  exact (availableRank_iff hpq i).mpr ((mergesAdjacent_iff _ _).mpr h)

private theorem chain_eq_nil_or_merge {p q : OrderedPartition n}
    (c : SaturatedChain (p.toCuts : Face n) (q.toCuts : Face n)) :
    p = q ∨ ∃ (i : Fin p.separators)
      (tail : SaturatedChain ((mergeAt p i).toCuts : Face n) (q.toCuts : Face n)),
      c = .cons (mergeCover p i) tail := by
  have result {z : Face n} (d : SaturatedChain (p.toCuts : Face n) z) :
      z = (p.toCuts : Face n) ∨ ∃ (i : Fin p.separators)
        (tail : SaturatedChain ((mergeAt p i).toCuts : Face n) z),
        d = .cons (mergeCover p i) tail := by
    cases d with
    | nil => exact Or.inl rfl
    | cons h tail =>
      obtain ⟨i, he⟩ := exists_merge_of_cover h
      subst_vars
      exact Or.inr ⟨i, tail, rfl⟩
  rcases result c with he | h
  · left
    have hp := separators_succ_le p
    exact (orderedPartitionsEquiv (by omega : 1 ≤ n)).injective (WithBot.coe_injective he.symm)
  · exact Or.inr h

private theorem available_nonempty_of_ne (hn : 2 ≤ n) {p q : OrderedPartition n}
    (hpq : MergesAdjacent p q) (hne : p ≠ q) : (available p q).Nonempty := by
  exact nonempty_iff_ne_empty.mpr (fun h => hne (eq_of_available_empty hn hpq h))

private theorem greedy_unique (hn : 2 ≤ n) {p q : OrderedPartition n}
    {d e : Rank n} (hd : Greedy p (available p q) d)
    (he : Greedy p (available p q) e) : d = e := by
  by_contra h
  exact (greedy_label_lt hn (fun _ hf => present_of_available hf) hd he.1 h).asymm
    (greedy_label_lt hn (fun _ hf => present_of_available hf) he hd.1 (Ne.symm h))

private theorem greedy_cover_lt (hn : 2 ≤ n) {p q : OrderedPartition n}
    (hpq : MergesAdjacent p q) {i : Fin p.separators}
    (hi : Greedy p (available p q) (cutRank p i))
    {w : Face n} (hw : (p.toCuts : Face n) ⋖ w) (hwy : w ≤ (q.toCuts : Face n))
    (hne : ((mergeAt p i).toCuts : Face n) ≠ w) :
    edgeLabel hn p.toCuts (mergeAt p i).toCuts < edgeLabel hn p.toCuts w := by
  obtain ⟨j, rfl⟩ := exists_merge_of_cover hw
  have hj : cutRank p j ∈ available p q :=
    (availableRank_iff hpq j).mpr ((mergesAdjacent_iff _ _).mpr (WithBot.coe_le_coe.mp hwy))
  have hij : cutRank p i ≠ cutRank p j := by
    intro he
    obtain rfl := (cutRank_strictMono p).injective he
    exact hne rfl
  rw [edgeLabel_merge, edgeLabel_merge]
  exact greedy_label_lt hn (fun _ h => present_of_available h) hi hj hij

private def StartsGreedy {p q : OrderedPartition n}
    (c : SaturatedChain (p.toCuts : Face n) (q.toCuts : Face n)) : Prop :=
  ∀ (i : Fin p.separators)
    (tail : SaturatedChain ((mergeAt p i).toCuts : Face n) (q.toCuts : Face n)),
    c = .cons (mergeCover p i) tail → Greedy p (available p q) (cutRank p i)

private theorem startsGreedy_cons {p q : OrderedPartition n} {i : Fin p.separators}
    (tail : SaturatedChain ((mergeAt p i).toCuts : Face n) (q.toCuts : Face n))
    (hi : Greedy p (available p q) (cutRank p i)) :
    StartsGreedy (.cons (mergeCover p i) tail) := by
  intro j t he
  have h := congrArg SaturatedChain.next he
  have hij := merge_face_injective p (Option.some.inj h)
  subst j
  exact hi

private theorem word_merge_cons (hn : 2 ≤ n) {p q : OrderedPartition n}
    (i : Fin p.separators)
    (tail : SaturatedChain ((mergeAt p i).toCuts : Face n) (q.toCuts : Face n)) :
    (SaturatedChain.cons (mergeCover p i) tail).word (edgeLabel hn) =
      mergeLabel p (cutRank p i) :: tail.word (edgeLabel hn) := by
  simp only [SaturatedChain.word, edgeLabel_merge]

private theorem el_partition (hn : 2 ≤ n) (q : OrderedPartition n) (k : ℕ) :
    ∀ p : OrderedPartition n, (available p q).card = k → MergesAdjacent p q →
    ∃ c : SaturatedChain (p.toCuts : Face n) (q.toCuts : Face n),
      StartsGreedy c ∧ (c.word (edgeLabel hn)).IsChain (· < ·) ∧
      (∀ d : SaturatedChain (p.toCuts : Face n) (q.toCuts : Face n),
        (d.word (edgeLabel hn)).IsChain (· < ·) → d = c) ∧
      (∀ d : SaturatedChain (p.toCuts : Face n) (q.toCuts : Face n), d ≠ c →
        List.Lex (· < ·) (c.word (edgeLabel hn)) (d.word (edgeLabel hn))) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p hk hpq
    by_cases hp : p = q
    · subst p
      let c : SaturatedChain (q.toCuts : Face n) (q.toCuts : Face n) := .nil _
      refine ⟨c, ?_, List.IsChain.nil, ?_, ?_⟩
      · intro i t he
        have h : (none : Option (Face n)) = some ((mergeAt q i).toCuts : Face n) :=
          congrArg SaturatedChain.next he
        exact nomatch h
      · intro d _
        exact SaturatedChain.eq_nil _ d
      · exact fun d h => (h (SaturatedChain.eq_nil _ d)).elim
    · have card_decreases : ∀ (i : Fin p.separators), cutRank p i ∈ available p q →
          (available (mergeAt p i) q).card < k := by
        intro i hi
        rw [← hk, available_mergeAt]
        exact card_lt_card (erase_ssubset hi)
      obtain ⟨r, hr⟩ := exists_greedy p (available_nonempty_of_ne hn hpq hp)
      obtain ⟨i, rfl⟩ := mem_occupied_iff_cutRank.mp (present_of_available hr.1)
      obtain ⟨t, htGreedy, htRise, htUnique, htLex⟩ :=
        ih _ (card_decreases i hr.1) _ rfl (merges_of_available hpq hr.1)
      refine ⟨.cons (mergeCover p i) t, startsGreedy_cons t hr, ?_, ?_, ?_⟩
      · rw [word_merge_cons, List.isChain_cons]
        refine ⟨?_, htRise⟩
        intro a ha
        rcases chain_eq_nil_or_merge t with he | ⟨j, u, rfl⟩
        · subst q
          rw [SaturatedChain.eq_nil _ t] at ha
          exact nomatch ha
        · rw [word_merge_cons] at ha
          have hae : mergeLabel (mergeAt p i) (cutRank (mergeAt p i) j) = a := by
            simpa using ha
          rw [← hae]
          exact after_greedy_lt hn hr (htGreedy j u rfl)
      · intro d hdRise
        obtain he | ⟨j, u, rfl⟩ := chain_eq_nil_or_merge d
        · exact (hp he).elim
        have hj := available_of_chain_step j u
        obtain ⟨v, hvGreedy, _, hvUnique, _⟩ :=
          ih _ (card_decreases j hj) _ rfl (merges_of_available hpq hj)
        rw [word_merge_cons, List.isChain_cons] at hdRise
        have huv := hvUnique u hdRise.2
        have hjGreedy : Greedy p (available p q) (cutRank p j) := by
          rcases chain_eq_nil_or_merge u with he | ⟨l, w, rfl⟩
          · have hsingle : available (mergeAt p j) q = ∅ := by
              rw [he, available, sdiff_self]
              rfl
            have hs : (available p q).erase (cutRank p j) = ∅ :=
              (available_mergeAt p q j).symm.trans hsingle
            refine ⟨hj, ?_⟩
            have hone (e : Rank n) (he : e ∈ available p q) : e = cutRank p j := by
              by_contra h
              have hm := mem_erase.mpr ⟨h, he⟩
              rw [hs] at hm
              exact notMem_empty _ hm
            by_cases hb : BadAtRank p (cutRank p j)
            · exact Or.inl ⟨hb, fun e he _ => le_of_eq (hone e he)⟩
            · exact Or.inr ⟨fun e he => hone e he ▸ hb, fun e he => le_of_eq (hone e he).symm⟩
          · have hv := hvGreedy l w huv.symm
            apply greedy_of_lt_after hn hj hv
            apply hdRise.1
            rw [word_merge_cons]
            simp
        have hij := (cutRank_strictMono p).injective (greedy_unique hn hr hjGreedy)
        subst j
        exact congrArg (SaturatedChain.cons (mergeCover p i)) (htUnique u hdRise.2)
      · intro d hd
        obtain he | ⟨j, u, rfl⟩ := chain_eq_nil_or_merge d
        · exact (hp he).elim
        rw [word_merge_cons, word_merge_cons, List.cons_lex_cons_iff]
        by_cases hij : i = j
        · subst j
          exact Or.inr ⟨rfl, htLex u (fun he => hd (congrArg
            (SaturatedChain.cons (mergeCover p i)) he))⟩
        · exact Or.inl (greedy_label_lt hn (fun _ h => present_of_available h) hr
            (available_of_chain_step j u) (fun he => hij ((cutRank_strictMono p).injective he)))

/-- Every interval with a nonbottom lower endpoint has exactly one strictly
rising saturated chain. Its word is strictly lexicographically first. -/
theorem strict_el_above_bottom (hn : 2 ≤ n) {x y : Face n} (hx : x ≠ ⊥) (hxy : x ≤ y) :
    ∃ c : SaturatedChain x y, (c.word (edgeLabel hn)).IsChain (· < ·) ∧
      (∀ d : SaturatedChain x y, (d.word (edgeLabel hn)).IsChain (· < ·) → d = c) ∧
      (∀ d : SaturatedChain x y, d ≠ c →
        List.Lex (· < ·) (c.word (edgeLabel hn)) (d.word (edgeLabel hn))) := by
  have hy : y ≠ ⊥ := fun he => hx (le_bot_iff.mp (he ▸ hxy))
  obtain ⟨p, rfl⟩ := exists_partition_of_ne_bot hn hx
  obtain ⟨q, rfl⟩ := exists_partition_of_ne_bot hn hy
  obtain ⟨c, _, hc⟩ := el_partition hn q _ p rfl
    ((mergesAdjacent_iff p q).mpr (WithBot.coe_le_coe.mp hxy))
  exact ⟨c, hc⟩

/-- The first deleted cut of any strictly rising chain is selected by the greedy rule. -/
private theorem strict_rising_merge_greedy (hn : 2 ≤ n) {p q : OrderedPartition n}
    (i : Fin p.separators)
    (tail : SaturatedChain ((mergeAt p i).toCuts : Face n) (q.toCuts : Face n))
    (hr : ((SaturatedChain.cons (mergeCover p i) tail).word (edgeLabel hn)).IsChain (· < ·)) :
    Greedy p (available p q) (cutRank p i) := by
  let c := SaturatedChain.cons (mergeCover p i) tail
  have hpq : MergesAdjacent p q := (mergesAdjacent_iff p q).mpr (WithBot.coe_le_coe.mp c.le)
  obtain ⟨d, hdGreedy, _, hdUnique, _⟩ := el_partition hn q _ p rfl hpq
  exact hdGreedy i tail (hdUnique c hr).symm

theorem strict_rising_first_is_least (hn : 2 ≤ n) {x z y : Face n} (hx : x ≠ ⊥)
    (h : x ⋖ z) (tail : SaturatedChain z y)
    (hr : ((SaturatedChain.cons h tail).word (edgeLabel hn)).IsChain (· < ·))
    {w : Face n} (hw : x ⋖ w) (hwy : w ≤ y) (hne : z ≠ w) :
    edgeLabel hn x z < edgeLabel hn x w := by
  have hxy := h.lt.le.trans tail.le
  obtain ⟨p, rfl⟩ := exists_partition_of_ne_bot hn hx
  obtain ⟨q, rfl⟩ := exists_partition_of_ne_bot hn (ne_bot_of_le_ne_bot hx hxy)
  obtain ⟨i, rfl⟩ := exists_merge_of_cover h
  have hpq := (mergesAdjacent_iff p q).mpr (WithBot.coe_le_coe.mp hxy)
  exact greedy_cover_lt hn hpq (strict_rising_merge_greedy hn i tail hr) hw hwy hne

private theorem rank_toNat_cover_succ (hn : 2 ≤ n) {x y : Face n} (hx : x ≠ ⊥) (h : x ⋖ y) :
    (rank y).toNat = (rank x).toNat + 1 := by
  obtain ⟨p, rfl⟩ := exists_partition_of_ne_bot hn hx
  obtain ⟨i, rfl⟩ := exists_merge_of_cover h
  rw [← sourceRank_eq, ← sourceRank_eq, sourceRank_mergeAt]

private theorem rank_le_edgeLabel (hn : 2 ≤ n) {x y : Face n} (hx : x ≠ ⊥) (h : x ⋖ y) :
    (rank x).toNat ≤ edgeLabel hn x y := by
  obtain ⟨p, rfl⟩ := exists_partition_of_ne_bot hn hx
  obtain ⟨i, rfl⟩ := exists_merge_of_cover h
  rw [edgeLabel_merge, ← sourceRank_eq]
  by_cases hb : BadAtRank p (cutRank p i)
  · rw [mergeLabel, ite_eq_left hb]
    exact Nat.le_add_right _ _
  · have hc := sourceRank_add_rightWhere_le (cutRank_mem p i) (fun e => ¬ BadAtRank p e)
    change sourceRank p + (goodRight p (cutRank p i)).card ≤ n - 2 at hc
    have := choose_gap hn
    rw [mergeLabel, ite_eq_right hb]
    omega

/-- The weak merge label subtracts the source face rank. -/
def weakEdgeLabel (hn : 2 ≤ n) (x y : Face n) : ℕ :=
  edgeLabel hn x y - (rank x).toNat

private def subRanks : ℕ → List ℕ → List ℕ
  | _, [] => []
  | r, a :: as => (a - r) :: subRanks (r + 1) as

private def RankBound : ℕ → List ℕ → Prop
  | _, [] => True
  | r, a :: as => r ≤ a ∧ RankBound (r + 1) as

private theorem word_rankBound (hn : 2 ≤ n) {x y : Face n} (c : SaturatedChain x y)
    (hx : x ≠ ⊥) : RankBound (rank x).toNat (c.word (edgeLabel hn)) := by
  induction c with
  | nil => trivial
  | @cons x z y h t ih =>
    have hz := ne_bot_of_le_ne_bot hx h.lt.le
    refine ⟨rank_le_edgeLabel hn hx h, ?_⟩
    rw [← rank_toNat_cover_succ hn hx h]
    exact ih hz

private theorem word_weak_eq_subRanks (hn : 2 ≤ n) {x y : Face n} (c : SaturatedChain x y)
    (hx : x ≠ ⊥) : c.word (weakEdgeLabel hn) = subRanks (rank x).toNat (c.word (edgeLabel hn)) := by
  induction c with
  | nil => rfl
  | @cons x z y h t ih =>
    have hz := ne_bot_of_le_ne_bot hx h.lt.le
    simp only [SaturatedChain.word, weakEdgeLabel, subRanks, ih hz, rank_toNat_cover_succ hn hx h]

private theorem subRanks_rising_iff {r : ℕ} {w : List ℕ} (hw : RankBound r w) :
    (subRanks r w).IsChain (· ≤ ·) ↔ w.IsChain (· < ·) := by
  induction w generalizing r with
  | nil => simp [subRanks]
  | cons a w ih =>
    cases w with
    | nil => simp [subRanks]
    | cons b w =>
      change r ≤ a ∧ (r + 1 ≤ b ∧ RankBound (r + 1 + 1) w) at hw
      have h : a - r ≤ b - (r + 1) ↔ a < b := by omega
      simp only [subRanks, List.isChain_cons_cons]
      have ht := ih (r := r + 1) hw.2
      exact and_congr h ht

private theorem subRanks_lex_iff {r : ℕ} {w v : List ℕ}
    (hw : RankBound r w) (hv : RankBound r v) :
    List.Lex (· < ·) (subRanks r w) (subRanks r v) ↔ List.Lex (· < ·) w v := by
  induction w generalizing r v with
  | nil => cases v <;> simp [subRanks]
  | cons a w ih =>
    cases v with
    | nil => simp [subRanks]
    | cons b v =>
      change r ≤ a ∧ RankBound (r + 1) w at hw
      change r ≤ b ∧ RankBound (r + 1) v at hv
      have hlt : a - r < b - r ↔ a < b := by omega
      have heq : a - r = b - r ↔ a = b := by omega
      simp only [subRanks, List.cons_lex_cons_iff, hlt, heq, ih hw.2 hv.2]

theorem weak_rising_iff_strict (hn : 2 ≤ n) {x y : Face n} (hx : x ≠ ⊥)
    (c : SaturatedChain x y) :
    (c.word (weakEdgeLabel hn)).IsChain (· ≤ ·) ↔ (c.word (edgeLabel hn)).IsChain (· < ·) := by
  rw [word_weak_eq_subRanks hn c hx]
  exact subRanks_rising_iff (word_rankBound hn c hx)

theorem weak_lex_iff_strict (hn : 2 ≤ n) {x y : Face n} (hx : x ≠ ⊥)
    (c d : SaturatedChain x y) :
    List.Lex (· < ·) (c.word (weakEdgeLabel hn)) (d.word (weakEdgeLabel hn)) ↔
      List.Lex (· < ·) (c.word (edgeLabel hn)) (d.word (edgeLabel hn)) := by
  rw [word_weak_eq_subRanks hn c hx, word_weak_eq_subRanks hn d hx]
  exact subRanks_lex_iff (word_rankBound hn c hx) (word_rankBound hn d hx)

end
end Rossi.GreedyIntervals
