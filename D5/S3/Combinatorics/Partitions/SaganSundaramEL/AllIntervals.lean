/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramEL/AllIntervals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/SaganSundaramEL/AllIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Divisible ordered partitions admit two explicit EL-labelings on every interval. -/
import D5.S3.Combinatorics.Partitions.SaganSundaramEL.NonbottomIntervals
import D5.S3.Combinatorics.Partitions.SaganSundaramEL.BottomAtoms
import D5.S3.Combinatorics.Poset.IntervalCoverPaths
import Mathlib.Data.Fintype.Option

namespace Rossi.SaganDivisible

open CutLocality D5.S3.Combinatorics.Graph.PrefixHamming IntervalCoverPaths

noncomputable section
open scoped Classical

variable {d n m : ℕ}

/-- An actual cover in the ordered divisible partition poset. -/
abbrev CoverEdge (d n : ℕ) := {e : DivisibleFace d n × DivisibleFace d n // e.1 ⋖ e.2}

private def strictEdgeLabel (m : ℕ) (x y : DivisibleFace d n) : ℕ :=
  match x, y with
  | none, some b => bottomEdgeLabel b
  | some a, some b => registeredEdgeLabel m a b
  | _, none => 0

private def weakEdgeLabel (m : ℕ) (x y : DivisibleFace d n) : ℕ :=
  match x, y with
  | none, some b => bottomEdgeLabel b
  | some a, some b => registeredWeakEdgeLabel m a b
  | _, none => 0

private theorem cover_merge_cases {x y : DivisibleChain d n}
    (h : (x : DivisibleFace d n) ⋖ (y : DivisibleFace d n)) :
    ∃ (p : DivisiblePartition d n) (i : Fin p.val.separators),
      x = divisiblePartitionsEquiv p ∧ y = divisiblePartitionsEquiv (merge p i) := by
  obtain ⟨p, rfl⟩ := divisiblePartitionsEquiv.surjective x
  obtain ⟨q, rfl⟩ := divisiblePartitionsEquiv.surjective y
  obtain ⟨i, rfl, _⟩ := (restricted_cover_iff_merge p q).mp h
  exact ⟨p, i, rfl, rfl⟩

private theorem bottomEdgeLabel_le (x : DivisibleChain d n) :
    bottomEdgeLabel x ≤ n.choose 2 := by
  unfold bottomEdgeLabel blockInversionCount
  rw [blockInversionPairs_eq_listing_inversions]
  exact Nat.le.intro (BottomIntervals.inversionCount_add_noninversionCount
    (BottomIntervals.sortedAtom (partitionOf x).val))

private theorem registeredEdgeLabel_le (hd : 0 < d) (hn : n = d * m)
    {x y : DivisibleChain d n} (h : (x : DivisibleFace d n) ⋖ (y : DivisibleFace d n)) :
    registeredEdgeLabel m x y ≤ n.choose 2 := by
  obtain ⟨p, i, _, _⟩ := cover_merge_cases h
  have hpos := (cutRank p.val i).property
  have hlt := (cutRank p.val i).val.isLt
  have hn₂ : 2 ≤ n := by omega
  rw [registeredEdgeLabel_eq_relabel hd hn hn₂ h]
  have hle := GreedyIntervals.edgeLabel_le hn₂ (x.val : Face n) (y.val : Face n)
  unfold relabel
  split
  · exact (Nat.sub_le _ _).trans hle
  · exact hle

private theorem divisor_pos (hn : n = d * m) (hx : 0 < n) : 0 < d := by
  by_contra h
  have hd : d = 0 := Nat.eq_zero_of_not_pos h
  simp [hd, hn] at hx

private theorem strictEdgeLabel_le (hn : n = d * m)
    {x y : DivisibleFace d n} (h : x ⋖ y) : strictEdgeLabel m x y ≤ n.choose 2 := by
  cases y using WithBot.recBotCoe with
  | bot => exact (not_lt_bot h.lt).elim
  | coe y =>
    cases x using WithBot.recBotCoe with
    | bot => exact bottomEdgeLabel_le y
    | coe x => exact registeredEdgeLabel_le (divisor_pos hn x.property.1) hn h

private theorem weakEdgeLabel_le (hn : n = d * m)
    {x y : DivisibleFace d n} (h : x ⋖ y) : weakEdgeLabel m x y ≤ n.choose 2 := by
  cases y using WithBot.recBotCoe with
  | bot => exact (not_lt_bot h.lt).elim
  | coe y =>
    cases x using WithBot.recBotCoe with
    | bot => exact bottomEdgeLabel_le y
    | coe x =>
      exact (Nat.sub_le _ _).trans (registeredEdgeLabel_le (divisor_pos hn x.property.1) hn h)

/-- Strict labels on covers, with block inversions on each bottom cover. -/
def strictCoverLabel (hn : n = d * m) (e : CoverEdge d n) :
    Fin (n.choose 2 + 1) :=
  ⟨strictEdgeLabel m e.val.1 e.val.2, Nat.lt_succ_of_le (strictEdgeLabel_le hn e.property)⟩

/-- Weak labels on covers, with the source rank subtracted above bottom. -/
def weakCoverLabel (hn : n = d * m) (e : CoverEdge d n) :
    Fin (n.choose 2 + 1) :=
  ⟨weakEdgeLabel m e.val.1 e.val.2, Nat.lt_succ_of_le (weakEdgeLabel_le hn e.property)⟩

private theorem coverLabel_bottom (hn : n = d * m) {x : DivisibleChain d n}
    (h : (⊥ : DivisibleFace d n) ⋖ (x : DivisibleFace d n)) :
    (strictCoverLabel hn ⟨(⊥, x), h⟩).val = bottomEdgeLabel x ∧
    (weakCoverLabel hn ⟨(⊥, x), h⟩).val = bottomEdgeLabel x :=
  ⟨rfl, rfl⟩

private theorem coverLabel_above (hn : n = d * m) {x y : DivisibleChain d n}
    (h : (x : DivisibleFace d n) ⋖ (y : DivisibleFace d n)) :
    (strictCoverLabel hn ⟨(x, y), h⟩).val = registeredEdgeLabel m x y ∧
    (weakCoverLabel hn ⟨(x, y), h⟩).val = registeredWeakEdgeLabel m x y :=
  ⟨rfl, rfl⟩

/-- The label word of an ascending cover path. -/
private def coverWord (label : CoverEdge d n → Fin (n.choose 2 + 1)) :
    {x y : DivisibleFace d n} → SaturatedChain x y → List ℕ
  | _, _, .nil _ => []
  | x, _, .cons (y := z) h t => (label ⟨(x, z), h⟩).val :: coverWord label t

/-- A nonbottom cover path viewed in the full poset. -/
private def ofDivisible : {x y : DivisibleChain d n} → DivisibleSaturatedChain x y →
    SaturatedChain (x : DivisibleFace d n) (y : DivisibleFace d n)
  | _, _, .nil x => .nil (x : DivisibleFace d n)
  | _, _, .cons h t => .cons h (ofDivisible t)

private theorem exists_above_aux {a b : DivisibleFace d n} (c : SaturatedChain a b) :
    ∀ {x y : DivisibleChain d n}, a = (x : DivisibleFace d n) →
      b = (y : DivisibleFace d n) → ∃ t : DivisibleSaturatedChain x y, HEq c (ofDivisible t) := by
  induction c with
  | nil a =>
    intro x y ha hb
    have hxy := WithBot.coe_injective (ha.symm.trans hb)
    subst y
    subst a
    exact ⟨.nil x, HEq.rfl⟩
  | @cons a z b h t ih =>
    intro x y ha hb
    subst a
    subst b
    cases z using WithBot.recBotCoe with
    | bot => exact (not_lt_bot h.lt).elim
    | coe z =>
      obtain ⟨u, hu⟩ := ih rfl rfl
      have he := eq_of_heq hu
      subst t
      exact ⟨.cons h u, HEq.rfl⟩

private theorem exists_above {x y : DivisibleChain d n}
    (c : SaturatedChain (x : DivisibleFace d n) (y : DivisibleFace d n)) :
    ∃ t : DivisibleSaturatedChain x y, c = ofDivisible t := by
  obtain ⟨t, ht⟩ := exists_above_aux c rfl rfl
  exact ⟨t, eq_of_heq ht⟩

@[simp] private theorem strictWord_above (hn : n = d * m) {x y : DivisibleChain d n}
    (t : DivisibleSaturatedChain x y) :
    coverWord (strictCoverLabel hn) (ofDivisible t) = t.word (registeredEdgeLabel m) := by
  induction t with
  | nil => rfl
  | cons h t ih => simp only [ofDivisible, coverWord, (coverLabel_above hn h).1,
      DivisibleSaturatedChain.word, ih]

@[simp] private theorem weakWord_above (hn : n = d * m) {x y : DivisibleChain d n}
    (t : DivisibleSaturatedChain x y) :
    coverWord (weakCoverLabel hn) (ofDivisible t) = t.word (registeredWeakEdgeLabel m) := by
  induction t with
  | nil => rfl
  | cons h t ih => simp only [ofDivisible, coverWord, (coverLabel_above hn h).2,
      DivisibleSaturatedChain.word, ih]

private theorem registeredEdgeLabel_firstMerge (hd : 0 < d) (hn : n = d * m)
    (p : DivisiblePartition d n) (i : Fin p.val.separators) :
    registeredEdgeLabel m (divisiblePartitionsEquiv p) (divisiblePartitionsEquiv (merge p i)) =
      strictFirstLabel p i := by
  have hm : n / d = m := by rw [hn, Nat.mul_comm, Nat.mul_div_cancel _ hd]
  rw [registeredEdgeLabel_merge, registeredMergeLabel, strictFirstLabel, mergeSourceRank, hm,
    badAtRank_cutRank]

private theorem registeredWeakEdgeLabel_firstMerge (hd : 0 < d) (hn : n = d * m)
    (p : DivisiblePartition d n) (i : Fin p.val.separators) :
    registeredWeakEdgeLabel m (divisiblePartitionsEquiv p) (divisiblePartitionsEquiv (merge p i)) =
      weakFirstLabel p i := by
  have hm : n / d = m := by rw [hn, Nat.mul_comm, Nat.mul_div_cancel _ hd]
  rw [registeredWeakEdgeLabel, divisibleRank_partition, registeredEdgeLabel_firstMerge hd hn,
    weakFirstLabel, mergeSourceRank, hm]

private theorem sorted_first_label_lt (hd : 0 < d) (hn : n = d * m)
    {y z : DivisibleChain d n}
    (hz : (sortedAtomBelow y : DivisibleFace d n) ⋖ (z : DivisibleFace d n))
    (hzy : z ≤ y) :
    bottomEdgeLabel (sortedAtomBelow y) < registeredEdgeLabel m (sortedAtomBelow y) z := by
  obtain ⟨i, ⟨he, _, _, hlt, _⟩, _⟩ := sortedAtomBelow_first_cover_increases hd hn hz hzy
  have hs : divisiblePartitionsEquiv (sortedPartition (partitionOf y)) = sortedAtomBelow y :=
    sortedPartition_chain (partitionOf y)
  rw [he, ← hs, registeredEdgeLabel_firstMerge hd hn]
  simpa only [hs] using hlt

private theorem first_label_comparison (hd : 0 < d) (hn : n = d * m)
    {a z : DivisibleChain d n}
    (ha : (⊥ : DivisibleFace d n) ⋖ (a : DivisibleFace d n))
    (hz : (a : DivisibleFace d n) ⋖ (z : DivisibleFace d n)) :
    registeredWeakEdgeLabel m a z = registeredEdgeLabel m a z ∧
      bottomEdgeLabel a ≠ registeredEdgeLabel m a z := by
  obtain ⟨p, i, rfl, rfl⟩ := cover_merge_cases hz
  rw [registeredWeakEdgeLabel_firstMerge hd hn, registeredEdgeLabel_firstMerge hd hn,
    bottomEdgeLabel_equiv]
  have hc := atom_first_edge_comparisons hd hn (bot_covBy_iff.mp ha) i
  refine ⟨hc.1, ?_⟩
  by_cases hbad : Bad p.val i
  · exact (hc.2.1 hbad).2.1.ne.symm
  · exact (hc.2.2 hbad).2.1.ne

private theorem divisibleChain_le {a y : DivisibleChain d n} (t : DivisibleSaturatedChain a y) :
    a ≤ y :=
  WithBot.coe_le_coe.mp (ofDivisible t).le

private theorem rising_first_le (hd : 0 < d) (hn : n = d * m)
    {a b y : DivisibleChain d n}
    (hb : (a : DivisibleFace d n) ⋖ (b : DivisibleFace d n))
    (t : DivisibleSaturatedChain b y)
    (hr : ((DivisibleSaturatedChain.cons hb t).word (registeredEdgeLabel m)).IsChain (· < ·))
    {z : DivisibleChain d n}
    (hz : (a : DivisibleFace d n) ⋖ (z : DivisibleFace d n)) (hzy : z ≤ y) :
    registeredEdgeLabel m a b ≤ registeredEdgeLabel m a z := by
  obtain ⟨c, _, hu, hl⟩ :=
    registered_strict_el_above_bottom hd hn (ofDivisible (.cons hb t)).le
  obtain ⟨u, _, _, _⟩ := registered_strict_el_above_bottom hd hn (WithBot.coe_le_coe.mpr hzy)
  rw [← hu (.cons hb t) hr] at hl
  by_cases he : DivisibleSaturatedChain.cons hz u = DivisibleSaturatedChain.cons hb t
  · have he' := congrArg (fun c => DivisibleSaturatedChain.word (registeredEdgeLabel m) c) he
    exact (List.cons.inj he').1.symm.le
  · obtain hlt | ⟨heq, _⟩ := List.cons_lex_cons_iff.mp (hl (.cons hz u) he)
    · exact hlt.le
    · exact heq.le

private theorem no_rising_from_other_atom (hd : 0 < d) (hn : n = d * m)
    {a y : DivisibleChain d n}
    (ha : (⊥ : DivisibleFace d n) ⋖ (a : DivisibleFace d n))
    (t : DivisibleSaturatedChain a y) (hne : a ≠ sortedAtomBelow y)
    (hr : (bottomEdgeLabel a :: t.word (registeredEdgeLabel m)).IsChain (· < ·)) :
    False := by
  obtain ⟨i, hz, hzy, _, _, hlt, _⟩ :=
    other_atom_has_bad_first_cover hd hn ha (divisibleChain_le t) hne
  have hl : registeredEdgeLabel m a (divisiblePartitionsEquiv (merge (partitionOf a) i)) <
      bottomEdgeLabel a := by
    have he := registeredEdgeLabel_firstMerge hd hn (partitionOf a) i
    rw [chain_partitionOf a] at he
    exact he.symm ▸ hlt
  have ht := (List.isChain_cons.mp hr).2
  cases t with
  | nil => exact hz.lt.not_ge (WithBot.coe_le_coe.mpr hzy)
  | @cons _ b _ hb u =>
    have hfirst : bottomEdgeLabel a < registeredEdgeLabel m a b :=
      (List.isChain_cons_cons.mp hr).1
    exact (hfirst.trans_le (rising_first_le hd hn hb u ht hz hzy)).not_ge hl.le

private theorem sorted_prepend_strict (hd : 0 < d) (hn : n = d * m)
    {y : DivisibleChain d n} (t : DivisibleSaturatedChain (sortedAtomBelow y) y)
    (ht : (t.word (registeredEdgeLabel m)).IsChain (· < ·)) :
    (bottomEdgeLabel (sortedAtomBelow y) :: t.word (registeredEdgeLabel m)).IsChain (· < ·) := by
  generalize he : sortedAtomBelow y = a at t
  cases t with
  | nil => simp [DivisibleSaturatedChain.word]
  | cons hz u =>
    subst a
    exact List.isChain_cons_cons.mpr ⟨sorted_first_label_lt hd hn hz (divisibleChain_le u), ht⟩

private theorem bottom_weak_rising_iff_strict (hd : 0 < d) (hn : n = d * m)
    {a y : DivisibleChain d n}
    (ha : (⊥ : DivisibleFace d n) ⋖ (a : DivisibleFace d n))
    (t : DivisibleSaturatedChain a y) :
    (bottomEdgeLabel a :: t.word (registeredWeakEdgeLabel m)).IsChain (· ≤ ·) ↔
      (bottomEdgeLabel a :: t.word (registeredEdgeLabel m)).IsChain (· < ·) := by
  have ht := registered_weak_rising_iff_strict hd hn t
  cases t with
  | nil => simp [DivisibleSaturatedChain.word]
  | cons hz u =>
    obtain ⟨he, hne⟩ := first_label_comparison hd hn ha hz
    simp only [DivisibleSaturatedChain.word, List.isChain_cons_cons, he]
    simp only [DivisibleSaturatedChain.word, he] at ht
    exact and_congr ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩ ht

@[simp] private theorem strictWord_bottom (hn : n = d * m)
    {a y : DivisibleChain d n} (ha : (⊥ : DivisibleFace d n) ⋖ (a : DivisibleFace d n))
    (t : DivisibleSaturatedChain a y) :
    coverWord (strictCoverLabel hn) (.cons ha (ofDivisible t)) =
      bottomEdgeLabel a :: t.word (registeredEdgeLabel m) := by
  rw [coverWord, (coverLabel_bottom hn ha).1, strictWord_above]

@[simp] private theorem weakWord_bottom (hn : n = d * m)
    {a y : DivisibleChain d n} (ha : (⊥ : DivisibleFace d n) ⋖ (a : DivisibleFace d n))
    (t : DivisibleSaturatedChain a y) :
    coverWord (weakCoverLabel hn) (.cons ha (ofDivisible t)) =
      bottomEdgeLabel a :: t.word (registeredWeakEdgeLabel m) := by
  rw [coverWord, (coverLabel_bottom hn ha).2, weakWord_above]

private theorem weak_rising_iff_strict_all (hn : n = d * m)
    {x y : DivisibleFace d n} (c : SaturatedChain x y) :
    (coverWord (weakCoverLabel hn) c).IsChain (· ≤ ·) ↔
      (coverWord (strictCoverLabel hn) c).IsChain (· < ·) := by
  cases x using WithBot.recBotCoe with
  | bot =>
    cases y using WithBot.recBotCoe with
    | bot => rw [eq_nil _ c]; simp [coverWord]
    | coe y =>
      cases c with
      | @cons _ a _ ha t =>
        cases a using WithBot.recBotCoe with
        | bot => exact (not_lt_bot ha.lt).elim
        | coe a =>
          obtain ⟨u, rfl⟩ := exists_above t
          rw [weakWord_bottom, strictWord_bottom]
          exact bottom_weak_rising_iff_strict (divisor_pos hn a.property.1) hn ha u
  | coe x =>
    cases y using WithBot.recBotCoe with
    | bot => exact (WithBot.coe_ne_bot (le_bot_iff.mp c.le)).elim
    | coe y =>
      obtain ⟨t, rfl⟩ := exists_above c
      rw [weakWord_above, strictWord_above]
      exact registered_weak_rising_iff_strict (divisor_pos hn x.property.1) hn t

/-- Both actual cover labelings select one common saturated path in every interval.
Each word is strictly lexicographically first among the paths for its labeling. -/
private theorem both_el_all_intervals (hn : n = d * m)
    {x y : DivisibleFace d n} (hxy : x ≤ y) :
    ∃ c : SaturatedChain x y,
      (∀ t : SaturatedChain x y, (coverWord (strictCoverLabel hn) t).IsChain (· < ·) ↔ t = c) ∧
      (∀ t : SaturatedChain x y, (coverWord (weakCoverLabel hn) t).IsChain (· ≤ ·) ↔ t = c) ∧
      (∀ t : SaturatedChain x y, t ≠ c →
        List.Lex (· < ·) (coverWord (strictCoverLabel hn) c)
          (coverWord (strictCoverLabel hn) t) ∧
        List.Lex (· < ·) (coverWord (weakCoverLabel hn) c)
          (coverWord (weakCoverLabel hn) t)) := by
  suffices h : ∃ c : SaturatedChain x y,
      (∀ t : SaturatedChain x y, (coverWord (strictCoverLabel hn) t).IsChain (· < ·) ↔ t = c) ∧
      (∀ t : SaturatedChain x y, t ≠ c →
        List.Lex (· < ·) (coverWord (strictCoverLabel hn) c)
          (coverWord (strictCoverLabel hn) t) ∧
        List.Lex (· < ·) (coverWord (weakCoverLabel hn) c)
          (coverWord (weakCoverLabel hn) t)) by
    obtain ⟨c, hs, hl⟩ := h
    exact ⟨c, hs, fun t => (weak_rising_iff_strict_all hn t).trans (hs t), hl⟩
  by_cases hEq : x = y
  · subst y
    exact ⟨.nil x, fun t => by rw [eq_nil x t]; simp [coverWord],
      fun t ht => (ht (eq_nil x t)).elim⟩
  cases x using WithBot.recBotCoe with
  | bot =>
    cases y using WithBot.recBotCoe with
    | bot => exact (hEq rfl).elim
    | coe y =>
      have hd := divisor_pos hn y.property.1
      let a := sortedAtomBelow y
      have ha : (⊥ : DivisibleFace d n) ⋖ (a : DivisibleFace d n) := sortedAtomBelow_cover y
      obtain ⟨t, ht, hu, hl⟩ :=
        registered_strict_el_above_bottom hd hn (WithBot.coe_le_coe.mpr (sortedAtomBelow_le y))
      let c := SaturatedChain.cons ha (ofDivisible t)
      have hcs : (coverWord (strictCoverLabel hn) c).IsChain (· < ·) := by
        rw [show c = SaturatedChain.cons ha (ofDivisible t) from rfl, strictWord_bottom]
        exact sorted_prepend_strict hd hn t ht
      refine ⟨c, ?_, ?_⟩
      · intro u
        refine ⟨?_, fun he => he.symm ▸ hcs⟩
        intro hr
        cases u with
        | @cons _ b _ hb v =>
          cases b using WithBot.recBotCoe with
          | bot => exact (not_lt_bot hb.lt).elim
          | coe b =>
            obtain ⟨w, rfl⟩ := exists_above v
            rw [strictWord_bottom] at hr
            by_cases hba : b = a
            · subst b
              rw [hu w (List.isChain_cons.mp hr).2]
            · exact (no_rising_from_other_atom hd hn hb w hba hr).elim
      · intro u hne
        cases u with
        | @cons _ b _ hb v =>
          cases b using WithBot.recBotCoe with
          | bot => exact (not_lt_bot hb.lt).elim
          | coe b =>
            obtain ⟨w, rfl⟩ := exists_above v
            dsimp only [c]
            rw [strictWord_bottom, strictWord_bottom, weakWord_bottom, weakWord_bottom]
            by_cases hba : b = a
            · subst b
              have hw : w ≠ t := fun he => hne (he ▸ rfl)
              have hlex := hl w hw
              exact ⟨List.Lex.cons hlex,
                List.Lex.cons ((registered_weak_lex_iff_strict hd hn t w).mpr hlex)⟩
            · have hbLabel := (sortedAtomBelow_unique_minimum y).2.2 b hb (divisibleChain_le w) hba
              exact ⟨List.Lex.rel hbLabel, List.Lex.rel hbLabel⟩
  | coe x =>
    cases y using WithBot.recBotCoe with
    | bot => exact (WithBot.coe_ne_bot (le_bot_iff.mp hxy)).elim
    | coe y =>
      obtain ⟨t, ht, hu, hl⟩ := registered_strict_el_above_bottom (divisor_pos hn x.property.1) hn hxy
      refine ⟨ofDivisible t, ?_, ?_⟩
      · intro u
        obtain ⟨w, rfl⟩ := exists_above u
        rw [strictWord_above]
        exact ⟨fun hr => congrArg ofDivisible (hu w hr), fun he => by
          have he' := congrArg (coverWord (strictCoverLabel hn)) he
          rw [strictWord_above, strictWord_above] at he'
          exact he'.symm ▸ ht⟩
      · intro u hne
        obtain ⟨w, rfl⟩ := exists_above u
        have hs := hl w (fun he => hne (congrArg ofDivisible he))
        simp only [strictWord_above, weakWord_above]
        exact ⟨hs, (registered_weak_lex_iff_strict (divisor_pos hn x.property.1) hn t w).mpr hs⟩

/-- Merge labels in the original partition coordinates. -/
theorem coverLabel_merge (hn : n = d * m) (p : DivisiblePartition d n)
    (i : Fin p.val.separators)
    (h : (divisiblePartitionsEquiv p : DivisibleFace d n) ⋖
      (divisiblePartitionsEquiv (merge p i) : DivisibleFace d n)) :
    (strictCoverLabel hn ⟨(divisiblePartitionsEquiv p, divisiblePartitionsEquiv (merge p i)), h⟩).val =
      (if Bad p.val i then m - (p.val.separators + 1) +
        (GreedyIntervals.badRight p.val (cutRank p.val i)).card
      else n.choose 2 - (GreedyIntervals.goodRight p.val (cutRank p.val i)).card) ∧
    (weakCoverLabel hn ⟨(divisiblePartitionsEquiv p, divisiblePartitionsEquiv (merge p i)), h⟩).val =
      (if Bad p.val i then (GreedyIntervals.badRight p.val (cutRank p.val i)).card
      else n.choose 2 - (m - (p.val.separators + 1)) -
        (GreedyIntervals.goodRight p.val (cutRank p.val i)).card) := by
  constructor
  · rw [(coverLabel_above hn h).1, registeredEdgeLabel_merge, registeredMergeLabel,
      badAtRank_cutRank]
  · rw [(coverLabel_above hn h).2, registeredWeakEdgeLabel_merge, badAtRank_cutRank]

private theorem finite_divisibleFace (d n : ℕ) : Finite (DivisibleFace d n) := by
  let _ : Finite (CutChain n) :=
    Finite.of_injective CutChain.cuts (fun _ _ => CutChain.ext_cuts)
  change Finite (Option (DivisibleChain d n))
  infer_instance

/-- A chain maximal by inclusion among the chains of the closed interval. -/
abbrev IntervalMaxChain (x y : DivisibleFace d n) :=
  {s : Set (DivisibleFace d n) // IsIntervalMaxChain x y s}

/-- A maximal chain in a closed interval has a unique ascending cover path. -/
def intervalMaxChainEquiv {x y : DivisibleFace d n} (hxy : x ≤ y) :
    SaturatedChain x y ≃ IntervalMaxChain x y := by
  let _ := finite_divisibleFace d n
  exact maxChainEquiv hxy

theorem intervalMaxChainEquiv_symm_vertices {x y : DivisibleFace d n} (hxy : x ≤ y)
    (s : IntervalMaxChain x y) :
    chainVertices ((intervalMaxChainEquiv hxy).symm s) = s.val :=
  congrArg Subtype.val ((intervalMaxChainEquiv hxy).apply_symm_apply s)

/-- The label word obtained by reading the unique ascending path of a maximal chain. -/
def intervalMaxChainWord (label : CoverEdge d n → Fin (n.choose 2 + 1))
    {x y : DivisibleFace d n} (hxy : x ≤ y) (s : IntervalMaxChain x y) : List ℕ :=
  coverWord label ((intervalMaxChainEquiv hxy).symm s)

private theorem both_el_interval_max_chains (hn : n = d * m)
    {x y : DivisibleFace d n} (hxy : x ≤ y) :
    ∃ c : IntervalMaxChain x y,
      (∀ t : IntervalMaxChain x y,
        (intervalMaxChainWord (strictCoverLabel hn) hxy t).IsChain (· < ·) ↔ t = c) ∧
      (∀ t : IntervalMaxChain x y,
        (intervalMaxChainWord (weakCoverLabel hn) hxy t).IsChain (· ≤ ·) ↔ t = c) ∧
      (∀ t : IntervalMaxChain x y, t ≠ c →
        List.Lex (· < ·) (intervalMaxChainWord (strictCoverLabel hn) hxy c)
          (intervalMaxChainWord (strictCoverLabel hn) hxy t) ∧
        List.Lex (· < ·) (intervalMaxChainWord (weakCoverLabel hn) hxy c)
          (intervalMaxChainWord (weakCoverLabel hn) hxy t)) := by
  let e := intervalMaxChainEquiv hxy
  obtain ⟨c, hs, hw, hl⟩ := both_el_all_intervals hn hxy
  have hEq (t : IntervalMaxChain x y) : e.symm t = c ↔ t = e c :=
    ⟨fun h => (e.apply_symm_apply t).symm.trans (congrArg e h),
      fun h => (congrArg e.symm h).trans (e.symm_apply_apply c)⟩
  refine ⟨e c, fun t => (hs (e.symm t)).trans (hEq t),
    fun t => (hw (e.symm t)).trans (hEq t), ?_⟩
  intro t hne
  change List.Lex (· < ·) (coverWord (strictCoverLabel hn) (e.symm (e c)))
      (coverWord (strictCoverLabel hn) (e.symm t)) ∧
    List.Lex (· < ·) (coverWord (weakCoverLabel hn) (e.symm (e c)))
      (coverWord (weakCoverLabel hn) (e.symm t))
  rw [e.symm_apply_apply c]
  exact hl (e.symm t) (fun he => hne ((hEq t).mp he))

/-- Sagan–Sundaram, Question 2.8, for both rising conventions on maximal chains. -/
theorem sagan_sundaram_question_2_8 (d m : ℕ) :
    ∃ strict weak : CoverEdge d (d * m) → Fin ((d * m).choose 2 + 1),
      (∀ (a : DivisibleChain d (d * m)) (h : (⊥ : DivisibleFace d (d * m)) ⋖
          (a : DivisibleFace d (d * m))),
        (strict ⟨(⊥, a), h⟩).val = bottomEdgeLabel a ∧
        (weak ⟨(⊥, a), h⟩).val = bottomEdgeLabel a) ∧
      (∀ (a b : DivisibleChain d (d * m))
          (h : (a : DivisibleFace d (d * m)) ⋖ (b : DivisibleFace d (d * m))),
        (strict ⟨(a, b), h⟩).val = registeredEdgeLabel m a b ∧
        (weak ⟨(a, b), h⟩).val = registeredWeakEdgeLabel m a b) ∧
      ∀ {x y : DivisibleFace d (d * m)} (hxy : x ≤ y), ∃ c : IntervalMaxChain x y,
        (∀ t : IntervalMaxChain x y,
          (intervalMaxChainWord strict hxy t).IsChain (· < ·) ↔ t = c) ∧
        (∀ t : IntervalMaxChain x y,
          (intervalMaxChainWord weak hxy t).IsChain (· ≤ ·) ↔ t = c) ∧
        (∀ t : IntervalMaxChain x y, t ≠ c →
          List.Lex (· < ·) (intervalMaxChainWord strict hxy c) (intervalMaxChainWord strict hxy t) ∧
          List.Lex (· < ·) (intervalMaxChainWord weak hxy c) (intervalMaxChainWord weak hxy t)) := by
  let hn : d * m = d * m := rfl
  exact ⟨strictCoverLabel (m := m) hn, weakCoverLabel (m := m) hn,
    fun _ h => coverLabel_bottom hn h, fun _ _ h => coverLabel_above hn h,
    fun hxy => both_el_interval_max_chains hn hxy⟩

end
end Rossi.SaganDivisible
