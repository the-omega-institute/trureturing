/- GID: D5/S3/Combinatorics/Geometry/Permutohedra/RossiAllIntervals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Permutohedra/RossiAllIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inversion-labeled bottom covers extend to strict and weak EL-labelings. -/
import D5.S3.Combinatorics.Geometry.Permutohedra.RossiGreedyIntervals
import D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Option

namespace Rossi.AllIntervals

open Finset Rossi CutLocality D5.S3.Combinatorics.Graph.PrefixHamming
open Rossi.GreedyIntervals Rossi.BottomIntervals

noncomputable section
open scoped Classical

variable {n : ℕ}

/-- The actual cover label, including the prescribed bottom labels. -/
private noncomputable def actualEdgeLabel (hn : 2 ≤ n) (x y : Face n) : ℕ :=
  if x = ⊥ then
    if h : (⊥ : Face n) ⋖ y then bottomLabel h else 0
  else edgeLabel hn x y

/-- The weak actual label subtracts the rank at nonbottom sources. -/
private noncomputable def actualWeakEdgeLabel (hn : 2 ≤ n) (x y : Face n) : ℕ :=
  actualEdgeLabel hn x y - (rank x).toNat

private theorem actualEdgeLabel_bottom (hn : 2 ≤ n) {y : Face n} (h : (⊥ : Face n) ⋖ y) :
    actualEdgeLabel hn ⊥ y = bottomLabel h := by
  simp [actualEdgeLabel, h]

private theorem actualEdgeLabel_above (hn : 2 ≤ n) {x y : Face n} (hx : x ≠ ⊥) :
    actualEdgeLabel hn x y = edgeLabel hn x y := by
  simp [actualEdgeLabel, hx]

private theorem bottomLabel_le {y : Face n} (h : (⊥ : Face n) ⋖ y) :
    bottomLabel h ≤ n.choose 2 := by
  unfold bottomLabel
  have ht := inversionCount_add_noninversionCount
    ((permutationAtomsEquiv n).symm ⟨y, bot_covBy_iff.mp h⟩)
  omega

private theorem actualEdgeLabel_le (hn : 2 ≤ n) {x y : Face n} (h : x ⋖ y) :
    actualEdgeLabel hn x y ≤ n.choose 2 := by
  by_cases hx : x = ⊥
  · subst x
    rw [actualEdgeLabel_bottom hn h]
    exact bottomLabel_le h
  · rw [actualEdgeLabel_above hn hx]
    exact edgeLabel_le hn hx h

private theorem actualWeakEdgeLabel_bottom (hn : 2 ≤ n) {y : Face n} (h : (⊥ : Face n) ⋖ y) :
    actualWeakEdgeLabel hn ⊥ y = bottomLabel h := by
  rw [actualWeakEdgeLabel, actualEdgeLabel_bottom hn h]
  rfl

private theorem actualWeakEdgeLabel_above (hn : 2 ≤ n) {x y : Face n} (hx : x ≠ ⊥) :
    actualWeakEdgeLabel hn x y = weakEdgeLabel hn x y := by
  rw [actualWeakEdgeLabel, weakEdgeLabel, actualEdgeLabel_above hn hx]

private theorem actualWeakEdgeLabel_le (hn : 2 ≤ n) {x y : Face n} (h : x ⋖ y) :
    actualWeakEdgeLabel hn x y ≤ n.choose 2 :=
  (Nat.sub_le _ _).trans (actualEdgeLabel_le hn h)

private theorem actualEdgeLabel_atom (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) :
    actualEdgeLabel hn ⊥ (atom p) = inversionCount p := by
  rw [actualEdgeLabel_bottom hn (bot_covBy_iff.mpr (atom_isAtom p)), bottomLabel_atom]

private theorem actualWeakEdgeLabel_atom (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) :
    actualWeakEdgeLabel hn ⊥ (atom p) = inversionCount p := by
  rw [actualWeakEdgeLabel_bottom hn (bot_covBy_iff.mpr (atom_isAtom p)), bottomLabel_atom]

private theorem badRight_card (p : OrderedPartition n) (d : Rank n) :
    (GreedyIntervals.badRight p d).card = BottomIntervals.badRight p d := by
  unfold BottomIntervals.badRight
  congr 1
  ext e
  rw [GreedyIntervals.mem_badRight, mem_filter, mem_badRanks]
  exact ⟨fun ⟨_, hlt, hb⟩ => ⟨hb, hlt⟩, fun ⟨hb, hlt⟩ =>
    ⟨mem_occupied_iff_cutRank.mpr (by
      obtain ⟨i, hi, _⟩ := hb
      exact ⟨i, hi⟩), hlt, hb⟩⟩

private theorem goodRight_card (p : OrderedPartition n) (d : Rank n) :
    (GreedyIntervals.goodRight p d).card = BottomIntervals.goodRight p d := by
  unfold BottomIntervals.goodRight
  congr 1
  ext e
  rw [GreedyIntervals.mem_goodRight, mem_filter, mem_goodRanks, GoodAtRank]
  exact ⟨fun ⟨ho, hl, hg⟩ => ⟨⟨ho, hg⟩, hl⟩, fun ⟨⟨ho, hg⟩, hl⟩ => ⟨ho, hl, hg⟩⟩

private theorem atom_sourceRank (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    sourceRank (atomPartition hn p) = 0 := by
  rw [sourceRank_eq, atomPartition_toCuts, show rank (flag p : Face n) = 0 from rank_atom hn p]
  rfl

private theorem edgeLabel_firstMerge (hn : 2 ≤ n) (hp : 1 ≤ n)
    (p : Equiv.Perm (Fin n)) (d : Rank n) :
    edgeLabel hn (atom p) (firstMerge p d) = mergeLabel (atomPartition hp p) d := by
  have ha : ((atomPartition hp p).toCuts : Face n) = atom p :=
    congrArg WithBot.some (atomPartition_toCuts hp p)
  rw [← ha, firstMerge_eq_mergeAt hp, edgeLabel_merge, atom_cutRank_index]

private theorem firstMerge_label_agrees (hn : 2 ≤ n) (hp : 1 ≤ n)
    (p : Equiv.Perm (Fin n)) (d : Rank n) :
    (edgeLabel hn (atom p) (firstMerge p d) : ℤ) =
      strictMergeLabel (atomPartition hp p) d := by
  rw [edgeLabel_firstMerge hn hp, mergeLabel, strictMergeLabel, atom_sourceRank,
    atomPartition_toCuts, show rank (flag p : Face n) = 0 from rank_atom hp p]
  by_cases hb : BadAtRank (atomPartition hp p) d
  · simp [hb, badRight_card]
  · have hgood : GoodAtRank (atomPartition hp p) d :=
      ⟨atomPartition_toCuts hp p ▸ atom_occupied hp p d, hb⟩
    have hbound := goodRight_add_one_le_noninversions hp p d hgood
    rw [ite_eq_right hb, ite_eq_right hb, goodRight_card]
    omega

private theorem nonbot_of_le {x y : Face n} (hx : x ≠ ⊥) (h : x ≤ y) : y ≠ ⊥ :=
  fun hy => hx (le_bot_iff.mp (hy ▸ h))

private theorem word_congr_above {f g : Face n → Face n → ℕ}
    (h : ∀ {a b}, a ≠ ⊥ → f a b = g a b) {x y : Face n}
    (c : SaturatedChain x y) (hx : x ≠ ⊥) : c.word f = c.word g := by
  induction c with
  | nil => rfl
  | cons cover tail ih =>
    rw [SaturatedChain.word, SaturatedChain.word, h hx, ih (nonbot_of_le hx cover.lt.le)]

private theorem strict_word_above (hn : 2 ≤ n) {x y : Face n}
    (c : SaturatedChain x y) (hx : x ≠ ⊥) :
    c.word (actualEdgeLabel hn) = c.word (edgeLabel hn) :=
  word_congr_above (actualEdgeLabel_above hn) c hx

private theorem weak_word_above (hn : 2 ≤ n) {x y : Face n}
    (c : SaturatedChain x y) (hx : x ≠ ⊥) :
    c.word (actualWeakEdgeLabel hn) = c.word (weakEdgeLabel hn) :=
  word_congr_above (actualWeakEdgeLabel_above hn) c hx

private theorem atom_ne_bot (p : Equiv.Perm (Fin n)) : atom p ≠ ⊥ := (atom_isAtom p).1

private theorem sortedAtom_first_label_lt (hn : 2 ≤ n) {y : CutChain n} {z : Face n}
    (hz : atom (sortedAtomBelow y) ⋖ z) (hzy : z ≤ (y : Face n)) :
    actualEdgeLabel hn ⊥ (atom (sortedAtomBelow y)) <
      actualEdgeLabel hn (atom (sortedAtomBelow y)) z := by
  cases z using WithBot.recBotCoe
  · exact (not_lt_bot hz.lt).elim
  rename_i z
  have hp : 1 ≤ n := by omega
  obtain ⟨d, _, rfl, hstrict, _⟩ := sortedAtomBelow_first_cover_increases hp hz hzy
  rw [actualEdgeLabel_bottom hn (sortedAtomBelow_cover y), actualEdgeLabel_above hn (atom_ne_bot _)]
  rw [← firstMerge_label_agrees hn hp] at hstrict
  exact_mod_cast hstrict

private theorem other_atom_exists_smaller_first_label (hn : 2 ≤ n) {y : CutChain n} {a : Face n}
    (ha : (⊥ : Face n) ⋖ a) (hay : a ≤ (y : Face n)) (hne : a ≠ atom (sortedAtomBelow y)) :
    ∃ z : Face n, a ⋖ z ∧ z ≤ (y : Face n) ∧
      edgeLabel hn a z < actualEdgeLabel hn ⊥ a := by
  obtain ⟨p, rfl⟩ := (bottom_cover_iff_flag a).mp ha
  have hp : 1 ≤ n := by omega
  obtain ⟨⟨d, hd, hdy, hb⟩, hlabels⟩ :=
    other_atom_has_bad_first_cover hp hay (fun he => hne (congrArg atom he))
  refine ⟨firstMerge p d, hd, hdy, ?_⟩
  rw [actualEdgeLabel_bottom hn ha]
  have hstrict := (hlabels d ha hb).1
  rw [← firstMerge_label_agrees hn hp] at hstrict
  exact_mod_cast hstrict

private theorem eq_nil (x : Face n) (c : SaturatedChain x x) :
    c = .nil x := by
  generalize he : x = y at c
  cases c with
  | nil => rfl
  | cons h tail => exact (h.lt.not_ge (he ▸ tail.le)).elim

/-- A rising suffix must start with the least available merge label. At any
nonsorted atom this is already less than the label on the bottom edge. -/
private theorem no_strict_rising_from_other_atom (hn : 2 ≤ n) {y : CutChain n} {a : Face n}
    (ha : (⊥ : Face n) ⋖ a) (t : SaturatedChain a (y : Face n))
    (hne : a ≠ atom (sortedAtomBelow y))
    (hr : ((SaturatedChain.cons ha t).word (actualEdgeLabel hn)).IsChain (· < ·)) :
    False := by
  obtain ⟨z, hz, hzy, hl⟩ := other_atom_exists_smaller_first_label hn ha t.le hne
  have ha' : a ≠ ⊥ := ha.lt.ne.symm
  have hr' := (List.isChain_cons.mp hr).2
  rw [strict_word_above hn t ha'] at hr'
  cases t with
  | nil => exact hz.lt.not_ge hzy
  | @cons _ w _ hw tail =>
    have hfirst :
        actualEdgeLabel hn ⊥ a < actualEdgeLabel hn a w :=
      (List.isChain_cons_cons.mp hr).1
    rw [actualEdgeLabel_above hn ha'] at hfirst
    by_cases he : w = z
    · exact (he ▸ hfirst).not_ge hl.le
    · exact ((strict_rising_first_is_least hn ha' hw tail hr' hz hzy he).trans hl).not_ge
        hfirst.le

private theorem isChain_cons_of_first {f : Face n → Face n → ℕ} {R : ℕ → ℕ → Prop}
    {x a y : Face n} (ha : x ⋖ a) (t : SaturatedChain a y)
    (ht : (t.word f).IsChain R) (hfirst : ∀ {b}, a ⋖ b → b ≤ y → R (f x a) (f a b)) :
    ((SaturatedChain.cons ha t).word f).IsChain R := by
  apply List.isChain_cons.mpr
  refine ⟨?_, ht⟩
  intro l hhead
  cases t with
  | nil => cases hhead
  | cons hz tail =>
    have he : l = f a _ := (Option.mem_some_iff.mp hhead).symm
    subst l
    exact hfirst hz tail.le

/-- In every interval, the strict actual label has exactly one rising chain, whose
word is strictly lexicographically smaller than every other chain's word. -/
private theorem strict_el_all_intervals (hn : 2 ≤ n) {x y : Face n} (hxy : x ≤ y) :
    ∃ c : SaturatedChain x y, (c.word (actualEdgeLabel hn)).IsChain (· < ·) ∧
      (∀ d : SaturatedChain x y, (d.word (actualEdgeLabel hn)).IsChain (· < ·) → d = c) ∧
      (∀ d : SaturatedChain x y, d ≠ c →
        List.Lex (· < ·) (c.word (actualEdgeLabel hn)) (d.word (actualEdgeLabel hn))) := by
  by_cases hx : x = ⊥
  · subst x
    cases y using WithBot.recBotCoe
    · exact ⟨.nil _, List.IsChain.nil, fun d _ => eq_nil _ d,
        fun d hd => (hd (eq_nil _ d)).elim⟩
    rename_i y
    let a := atom (sortedAtomBelow y)
    have ha : (⊥ : Face n) ⋖ a := sortedAtomBelow_cover y
    have hay : a ≤ (y : Face n) := sortedAtomBelow_le y
    have ha' : a ≠ ⊥ := ha.lt.ne.symm
    obtain ⟨t, ht, hu, hl⟩ := strict_el_above_bottom hn ha' hay
    refine ⟨.cons ha t, ?_, ?_, ?_⟩
    · exact isChain_cons_of_first ha t ((strict_word_above hn t ha').symm ▸ ht)
        (sortedAtom_first_label_lt hn)
    · intro d hd
      cases d with
      | @cons _ b _ hb u =>
        by_cases he : b = a
        · subst b
          have hr := (List.isChain_cons.mp hd).2
          rw [strict_word_above hn u ha'] at hr
          rw [hu u hr]
        · exact (no_strict_rising_from_other_atom hn hb u he hd).elim
    · intro d hd
      cases d with
      | @cons _ b _ hb u =>
        by_cases he : b = a
        · subst b
          have hne : u ≠ t := fun he => hd (he ▸ rfl)
          change List.Lex (· < ·)
            (actualEdgeLabel hn ⊥ a :: t.word (actualEdgeLabel hn))
            (actualEdgeLabel hn ⊥ a :: u.word (actualEdgeLabel hn))
          rw [strict_word_above hn t ha', strict_word_above hn u ha']
          exact List.Lex.cons (hl u hne)
        · have hlt := bottomLabel_sortedAtomBelow_lt y hb u.le he
          rw [← actualEdgeLabel_bottom hn ha, ← actualEdgeLabel_bottom hn hb] at hlt
          exact List.Lex.rel hlt
  · obtain ⟨c, hr, hu, hl⟩ := strict_el_above_bottom hn hx hxy
    refine ⟨c, ?_, ?_, ?_⟩
    · rwa [strict_word_above hn c hx]
    · intro d hd
      rw [strict_word_above hn d hx] at hd
      exact hu d hd
    · intro d hd
      rw [strict_word_above hn c hx, strict_word_above hn d hx]
      exact hl d hd

private theorem atom_first_label_ne (hn : 2 ≤ n) {a z : Face n}
    (ha : (⊥ : Face n) ⋖ a) (hz : a ⋖ z) :
    actualEdgeLabel hn ⊥ a ≠ actualEdgeLabel hn a z := by
  obtain ⟨p, rfl⟩ := (bottom_cover_iff_flag a).mp ha
  cases z using WithBot.recBotCoe
  · exact (not_lt_bot hz.lt).elim
  rename_i z
  have hp : 1 ≤ n := by omega
  obtain ⟨d, ⟨_, rfl⟩, _⟩ :=
    (first_cover_iff_existsUnique_rank hz.lt.le).mp ⟨hz, le_rfl⟩
  rw [actualEdgeLabel_atom, actualEdgeLabel_above hn (atom_ne_bot p)]
  by_cases hb : BadAtRank (atomPartition hp p) d
  · have h := first_bad_label_lt_inversionCount hp p d hb
    rw [← firstMerge_label_agrees hn hp] at h
    exact (show edgeLabel hn (atom p) (firstMerge p d) < inversionCount p by exact_mod_cast h).ne.symm
  · have hgood : GoodAtRank (atomPartition hp p) d :=
      ⟨atomPartition_toCuts hp p ▸ atom_occupied hp p d, hb⟩
    have h := inversionCount_lt_first_good_label hp p d hgood
    rw [← firstMerge_label_agrees hn hp] at h
    exact (show inversionCount p < edgeLabel hn (atom p) (firstMerge p d) by exact_mod_cast h).ne

private theorem actualWeakEdgeLabel_from_atom (hn : 2 ≤ n) {a z : Face n}
    (ha : (⊥ : Face n) ⋖ a) :
    actualWeakEdgeLabel hn a z = actualEdgeLabel hn a z := by
  obtain ⟨p, rfl⟩ := (bottom_cover_iff_flag a).mp ha
  rw [actualWeakEdgeLabel, rank_atom (by omega : 1 ≤ n) p]
  rfl

private theorem weak_cons_iff_strict (hn : 2 ≤ n) {a y : Face n}
    (ha : (⊥ : Face n) ⋖ a) (t : SaturatedChain a y) :
    ((SaturatedChain.cons ha t).word (actualWeakEdgeLabel hn)).IsChain (· ≤ ·) ↔
      ((SaturatedChain.cons ha t).word (actualEdgeLabel hn)).IsChain (· < ·) := by
  have hne : a ≠ ⊥ := ha.lt.ne.symm
  have hs : (t.word (actualWeakEdgeLabel hn)).IsChain (· ≤ ·) ↔
      (t.word (actualEdgeLabel hn)).IsChain (· < ·) := by
    rw [weak_word_above hn t hne, strict_word_above hn t hne]
    exact weak_rising_iff_strict hn hne t
  cases t with
  | nil => simp [SaturatedChain.word]
  | cons hz u =>
    have hhead : actualWeakEdgeLabel hn ⊥ a = actualEdgeLabel hn ⊥ a := by
      rw [actualWeakEdgeLabel_bottom hn ha, actualEdgeLabel_bottom hn ha]
    simp only [SaturatedChain.word, List.isChain_cons_cons, hhead,
      actualWeakEdgeLabel_from_atom hn ha]
    simp only [SaturatedChain.word, actualWeakEdgeLabel_from_atom hn ha] at hs
    exact and_congr ⟨fun h => lt_of_le_of_ne h (atom_first_label_ne hn ha hz), le_of_lt⟩ hs

private theorem weak_rising_iff_strict_all_intervals (hn : 2 ≤ n) {x y : Face n}
    (c : SaturatedChain x y) :
    (c.word (actualWeakEdgeLabel hn)).IsChain (· ≤ ·) ↔
      (c.word (actualEdgeLabel hn)).IsChain (· < ·) := by
  by_cases hx : x = ⊥
  · subst x
    cases c with
    | nil => simp [SaturatedChain.word]
    | cons ha t => exact weak_cons_iff_strict hn ha t
  · rw [weak_word_above hn c hx, strict_word_above hn c hx]
    exact weak_rising_iff_strict hn hx c

private theorem weak_lex_of_strict_rising (hn : 2 ≤ n) {x y : Face n}
    (c d : SaturatedChain x y)
    (hc : (c.word (actualEdgeLabel hn)).IsChain (· < ·))
    (hcd : List.Lex (· < ·) (c.word (actualEdgeLabel hn)) (d.word (actualEdgeLabel hn))) :
    List.Lex (· < ·) (c.word (actualWeakEdgeLabel hn)) (d.word (actualWeakEdgeLabel hn)) := by
  by_cases hx : x = ⊥
  · subst x
    cases y using WithBot.recBotCoe
    · rw [eq_nil _ c, eq_nil _ d] at *
      exact hcd
    rename_i y
    cases c with
    | @cons _ a _ ha t =>
      cases d with
      | @cons _ b _ hb u =>
        have hsorted : a = atom (sortedAtomBelow y) := by
          by_contra hne
          exact no_strict_rising_from_other_atom hn ha t hne hc
        by_cases he : b = a
        · subst b
          simp only [SaturatedChain.word, List.cons_lex_cons_iff, lt_irrefl, false_or,
            true_and] at hcd ⊢
          rw [weak_word_above hn t ha.lt.ne.symm, weak_word_above hn u ha.lt.ne.symm,
            weak_lex_iff_strict hn ha.lt.ne.symm]
          rwa [strict_word_above hn t ha.lt.ne.symm, strict_word_above hn u ha.lt.ne.symm] at hcd
        · subst a
          apply List.Lex.rel
          rw [actualWeakEdgeLabel_bottom hn ha, actualWeakEdgeLabel_bottom hn hb]
          exact bottomLabel_sortedAtomBelow_lt y hb u.le he
  · rw [weak_word_above hn c hx, weak_word_above hn d hx, weak_lex_iff_strict hn hx]
    rwa [strict_word_above hn c hx, strict_word_above hn d hx] at hcd

/-- The same witness is the unique rising and strictly lexicographically first chain
under the strict and rank-adjusted weak conventions. -/
private theorem both_el_all_intervals (hn : 2 ≤ n) {x y : Face n} (hxy : x ≤ y) :
    ∃ c : SaturatedChain x y,
      ((c.word (actualEdgeLabel hn)).IsChain (· < ·) ∧
        (c.word (actualWeakEdgeLabel hn)).IsChain (· ≤ ·)) ∧
      (∀ d : SaturatedChain x y, (d.word (actualEdgeLabel hn)).IsChain (· < ·) ↔ d = c) ∧
      (∀ d : SaturatedChain x y, (d.word (actualWeakEdgeLabel hn)).IsChain (· ≤ ·) ↔ d = c) ∧
      (∀ d : SaturatedChain x y, d ≠ c →
        List.Lex (· < ·) (c.word (actualEdgeLabel hn)) (d.word (actualEdgeLabel hn)) ∧
          List.Lex (· < ·) (c.word (actualWeakEdgeLabel hn)) (d.word (actualWeakEdgeLabel hn))) := by
  obtain ⟨c, hc, hu, hl⟩ := strict_el_all_intervals hn hxy
  have hs (d : SaturatedChain x y) :
      (d.word (actualEdgeLabel hn)).IsChain (· < ·) ↔ d = c :=
    ⟨hu d, fun he => he.symm ▸ hc⟩
  refine ⟨c, ⟨hc, (weak_rising_iff_strict_all_intervals hn c).mpr hc⟩, hs,
    fun d => (weak_rising_iff_strict_all_intervals hn d).trans (hs d), ?_⟩
  intro d hd
  exact ⟨hl d hd, weak_lex_of_strict_rising hn c d hc (hl d hd)⟩

/-- A cover consists of its endpoints and a proof that they are adjacent. -/
abbrev CoverEdge (n : ℕ) := {e : Face n × Face n // e.1 ⋖ e.2}

/-- Strict EL labels on actual covers, in the prescribed finite range. -/
def strictCoverLabel (hn : 2 ≤ n) (e : CoverEdge n) : Fin (n.choose 2 + 1) :=
  ⟨actualEdgeLabel hn e.val.1 e.val.2, Nat.lt_succ_of_le (actualEdgeLabel_le hn e.property)⟩

/-- Weak EL labels on actual covers, in the same finite range. -/
def weakCoverLabel (hn : 2 ≤ n) (e : CoverEdge n) : Fin (n.choose 2 + 1) :=
  ⟨actualWeakEdgeLabel hn e.val.1 e.val.2, Nat.lt_succ_of_le (actualWeakEdgeLabel_le hn e.property)⟩

/-- Read a cover labeling as a word of natural numbers in ascending chain order. -/
def coverWord (label : CoverEdge n → Fin (n.choose 2 + 1)) :
    {x y : Face n} → SaturatedChain x y → List ℕ
  | _, _, .nil _ => []
  | x, _, .cons (y := z) h t => (label ⟨(x, z), h⟩).val :: coverWord label t

private theorem coverWord_of_endpoints (label : CoverEdge n → Fin (n.choose 2 + 1))
    (f : Face n → Face n → ℕ) (h : ∀ e : CoverEdge n, (label e).val = f e.val.1 e.val.2)
    {x y : Face n} (c : SaturatedChain x y) :
    coverWord label c = c.word f := by
  induction c with
  | nil => rfl
  | cons cover tail ih => rw [coverWord, h, SaturatedChain.word, ih]

/-- Conjecture 8.7 for both conventions. The two labelings prescribe the same
inversion count on each bottom cover and select the same chain in every interval. -/
theorem rossi_conjecture_8_7 {n : ℕ} (hn : 2 ≤ n) :
    ∃ ls lw : CoverEdge n → Fin (n.choose 2 + 1),
      (∀ (p : Equiv.Perm (Fin n)) (h : (⊥ : Face n) ⋖ atom p),
        (ls ⟨(⊥, atom p), h⟩).val = inversionCount p ∧
        (lw ⟨(⊥, atom p), h⟩).val = inversionCount p) ∧
      ∀ {x y : Face n}, x ≤ y → ∃ c : SaturatedChain x y,
        (∀ d : SaturatedChain x y, (coverWord ls d).IsChain (· < ·) ↔ d = c) ∧
        (∀ d : SaturatedChain x y, (coverWord lw d).IsChain (· ≤ ·) ↔ d = c) ∧
        (∀ d : SaturatedChain x y, d ≠ c →
          List.Lex (· < ·) (coverWord ls c) (coverWord ls d) ∧
          List.Lex (· < ·) (coverWord lw c) (coverWord lw d)) := by
  refine ⟨strictCoverLabel hn, weakCoverLabel hn, fun p _ =>
    ⟨actualEdgeLabel_atom hn p, actualWeakEdgeLabel_atom hn p⟩, ?_⟩
  intro x y hxy
  obtain ⟨c, _, hs, hw, hl⟩ := both_el_all_intervals hn hxy
  have hstrict {a b : Face n} (d : SaturatedChain a b) :
      coverWord (strictCoverLabel hn) d = d.word (actualEdgeLabel hn) :=
    coverWord_of_endpoints _ _ (fun _ => rfl) d
  have hweak {a b : Face n} (d : SaturatedChain a b) :
      coverWord (weakCoverLabel hn) d = d.word (actualWeakEdgeLabel hn) :=
    coverWord_of_endpoints _ _ (fun _ => rfl) d
  exact ⟨c, fun d => hstrict d ▸ hs d, fun d => hweak d ▸ hw d,
    fun d hd => by simpa [hstrict, hweak] using hl d hd⟩

/-- Each nonempty face is determined by its cuts. -/
private theorem finite_face (n : ℕ) : Finite (Face n) := by
  let _ : Finite (CutChain n) := Finite.of_injective CutChain.cuts (fun _ _ => CutChain.ext_cuts)
  change Finite (Option (CutChain n))
  infer_instance

/-- Maximality by inclusion among chains in the closed interval. -/
def IsIntervalMaxChain (x y : Face n) (s : Set (Face n)) : Prop :=
  s ⊆ Set.Icc x y ∧ IsChain (· ≤ ·) s ∧
    ∀ ⦃t⦄, t ⊆ Set.Icc x y → IsChain (· ≤ ·) t → s ⊆ t → t ⊆ s

/-- The vertices of the cover path, including both endpoints. -/
def chainVertices : {x y : Face n} → SaturatedChain x y → Set (Face n)
  | _, _, .nil x => {x}
  | x, _, .cons _ t => insert x (chainVertices t)

private theorem left_mem_vertices {x y : Face n} (c : SaturatedChain x y) :
    x ∈ chainVertices c := by
  cases c <;> simp [chainVertices]

private theorem vertices_in_interval {x y : Face n} (c : SaturatedChain x y) :
    chainVertices c ⊆ Set.Icc x y := by
  induction c with
  | nil => simp [chainVertices]
  | cons h t ih =>
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact ⟨le_rfl, h.lt.le.trans t.le⟩
    · exact ⟨h.lt.le.trans (ih hu).1, (ih hu).2⟩

private theorem vertices_isChain {x y : Face n} (c : SaturatedChain x y) :
    IsChain (· ≤ ·) (chainVertices c) := by
  induction c with
  | nil => exact IsChain.singleton
  | cons h t ih => exact ih.insert fun _ hu _ => Or.inl (h.lt.le.trans (vertices_in_interval t hu).1)

private theorem mem_vertices_of_comparable {x y u : Face n}
    (c : SaturatedChain x y) (hx : x ≤ u) (hy : u ≤ y)
    (hu : ∀ v ∈ chainVertices c, v ≤ u ∨ u ≤ v) : u ∈ chainVertices c := by
  induction c with
  | nil => simpa [chainVertices] using le_antisymm hy hx
  | @cons x z y h t ih =>
    by_cases he : u = x
    · exact he.symm ▸ left_mem_vertices (.cons h t)
    have hzu : z ≤ u := (hu z (Set.mem_insert_of_mem _ (left_mem_vertices t))).elim id
      (fun huz => le_of_eq ((h.eq_or_eq hx huz).resolve_left he).symm)
    exact Set.mem_insert_of_mem _ (ih hzu hy fun v hv => hu v (Set.mem_insert_of_mem _ hv))

private theorem chainVertices_maximal {x y : Face n} (c : SaturatedChain x y) :
    IsIntervalMaxChain x y (chainVertices c) := by
  refine ⟨vertices_in_interval c, vertices_isChain c, ?_⟩
  intro t ht hchain hsub u hu
  exact mem_vertices_of_comparable c (ht hu).1 (ht hu).2 fun _ hv => hchain.total (hsub hv) hu

private theorem chainVertices_injective {x y : Face n} :
    Function.Injective (@chainVertices n x y) := by
  intro c
  induction c with
  | nil =>
    intro d _
    exact (eq_nil _ d).symm
  | @cons x z y h t ih =>
    intro d he
    cases d with
    | nil => exact (h.lt.not_ge t.le).elim
    | @cons _ w _ hw u =>
      change insert x (chainVertices t) = insert x (chainVertices u) at he
      have hwmem : w ∈ insert x (chainVertices t) := he ▸
        (Set.mem_insert_of_mem x (left_mem_vertices u) : w ∈ insert x (chainVertices u))
      have hzmem : z ∈ insert x (chainVertices u) := he.symm ▸
        (Set.mem_insert_of_mem x (left_mem_vertices t) : z ∈ insert x (chainVertices t))
      have hwt : w ∈ chainVertices t := (Set.mem_insert_iff.mp hwmem).resolve_left hw.lt.ne.symm
      have hzu : z ∈ chainVertices u := (Set.mem_insert_iff.mp hzmem).resolve_left h.lt.ne.symm
      have hzw := le_antisymm (vertices_in_interval t hwt).1 (vertices_in_interval u hzu).1
      subst w
      have ht : chainVertices t = chainVertices u := by
        ext v
        have hnot (p : SaturatedChain z y) (hv : v ∈ chainVertices p) : v ≠ x :=
          fun hvx => h.lt.not_ge (hvx ▸ (vertices_in_interval p hv).1)
        constructor
        · intro hv
          have hv' : v ∈ insert x (chainVertices u) := by
            rw [← he]
            exact Set.mem_insert_of_mem _ hv
          exact (Set.mem_insert_iff.mp hv').resolve_left (hnot t hv)
        · intro hv
          have hv' : v ∈ insert x (chainVertices t) := by
            rw [he]
            exact Set.mem_insert_of_mem _ hv
          exact (Set.mem_insert_iff.mp hv').resolve_left (hnot u hv)
      rw [ih ht]

private theorem mem_of_insertable {x y u : Face n} {s : Set (Face n)}
    (hs : IsIntervalMaxChain x y s) (hu : u ∈ Set.Icc x y)
    (hcomp : ∀ v ∈ s, u ≤ v ∨ v ≤ u) : u ∈ s := by
  apply hs.2.2 (t := insert u s) _ (hs.2.1.insert fun v hv _ => hcomp v hv)
    (Set.subset_insert _ _) (Set.mem_insert _ _)
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · exact hu
  · exact hs.1 hv

/-- Every maximal chain has a unique ascending listing as a path of covers. -/
private theorem existsUnique_chainVertices {x y : Face n} (hxy : x ≤ y) {s : Set (Face n)}
    (hs : IsIntervalMaxChain x y s) :
    ∃! c : SaturatedChain x y, chainVertices c = s := by
  let _ := finite_face n
  have hx : x ∈ s := mem_of_insertable hs ⟨le_rfl, hxy⟩ fun v hv => Or.inl (hs.1 hv).1
  have hy : y ∈ s := mem_of_insertable hs ⟨hxy, le_rfl⟩ fun v hv => Or.inr (hs.1 hv).2
  have wf : WellFounded (fun a b : Face n => b < a) :=
    Finite.wellFounded_of_trans_of_irrefl _
  have path (a : Face n) (ha : a ∈ s) :
      ∃ c : SaturatedChain a y, chainVertices c = {v ∈ s | a ≤ v} := by
    induction a using wf.induction with
    | h a ih =>
      by_cases hay : a = y
      · subst a
        refine ⟨.nil y, ?_⟩
        ext v
        exact ⟨fun hv => by
          have he : v = y := Set.mem_singleton_iff.mp hv
          subst v
          exact ⟨hy, le_rfl⟩,
          fun hv => Set.mem_singleton_iff.mpr (le_antisymm (hs.1 hv.1).2 hv.2)⟩
      have hlt : a < y := lt_of_le_of_ne (hs.1 ha).2 hay
      obtain ⟨b, hb⟩ := (Set.toFinite {v ∈ s | a < v}).exists_minimal ⟨y, hy, hlt⟩
      have hleast (v : Face n) (hv : v ∈ s) (hav : a < v) : b ≤ v :=
        (hs.2.1.total hb.1.1 hv).elim id (hb.2 (show v ∈ {v ∈ s | a < v} from ⟨hv, hav⟩))
      have hcover : a ⋖ b := by
        refine ⟨hb.1.2, fun {v} hav hvb => ?_⟩
        have hv : v ∈ s := mem_of_insertable hs
          ⟨(hs.1 ha).1.trans hav.le, hvb.le.trans (hs.1 hb.1.1).2⟩ fun w hw => by
            rcases (hs.2.1.total hw ha) with hwa | haw
            · exact Or.inr (hwa.trans hav.le)
            · by_cases he : a = w
              · exact Or.inr (he ▸ hav.le)
              · exact Or.inl (hvb.le.trans (hleast w hw (lt_of_le_of_ne haw he)))
        exact hvb.not_ge (hleast v hv hav)
      obtain ⟨c, hc⟩ := ih b hcover.lt hb.1.1
      refine ⟨.cons hcover c, ?_⟩
      change insert a (chainVertices c) = {v ∈ s | a ≤ v}
      rw [hc]
      ext v
      constructor
      · intro hv
        rcases Set.mem_insert_iff.mp hv with rfl | hv
        · exact ⟨ha, le_rfl⟩
        · exact ⟨hv.1, hcover.lt.le.trans hv.2⟩
      · intro hv
        rcases hv.2.eq_or_lt with he | hh
        · exact Set.mem_insert_iff.mpr (Or.inl he.symm)
        · exact Set.mem_insert_of_mem _ ⟨hv.1, hleast v hv.1 hh⟩
  obtain ⟨c, hc⟩ := path x hx
  have he : chainVertices c = s := by
    rw [hc]
    exact Set.Subset.antisymm (fun _ hv => hv.1) (fun _ hv => ⟨hv, (hs.1 hv).1⟩)
  exact ⟨c, he, fun d hd => chainVertices_injective (hd.trans he.symm)⟩

/-- The exact correspondence between interval maximal chains and saturated paths. -/
theorem intervalMaxChain_iff {x y : Face n} (hxy : x ≤ y) (s : Set (Face n)) :
    IsIntervalMaxChain x y s ↔ ∃! c : SaturatedChain x y, chainVertices c = s := by
  refine ⟨existsUnique_chainVertices hxy, ?_⟩
  rintro ⟨c, rfl, _⟩
  exact chainVertices_maximal c

end
end Rossi.AllIntervals
