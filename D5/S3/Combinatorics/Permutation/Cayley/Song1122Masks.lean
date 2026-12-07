/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1122Masks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1122Masks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First-repeat masks yield the formal threshold equation. -/

module

import all D5.S3.Combinatorics.Permutation.Cayley.Song1122
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Sum
import D5.S3.Combinatorics.Permutation.Cayley.Song1122Blocks
import all D5.S3.Combinatorics.Permutation.Cayley.Song1122Integral
import all D5.S3.Combinatorics.Permutation.Cayley.Song1122Atom
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.Rat

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1122

open Finset

private def before {n : ℕ} (s : Finset (Fin n)) (b : ℕ) : Finset (Fin n) :=
  s.filter fun i => (i : ℕ) < b

private theorem mem_before {n b : ℕ} {s : Finset (Fin n)} {i : Fin n} :
    i ∈ before s b ↔ i ∈ s ∧ (i : ℕ) < b := Finset.mem_filter

private theorem before_succ {n : ℕ} (s : Finset (Fin n)) (e : Fin n) :
    before s ((e : ℕ) + 1) = if e ∈ s then insert e (before s e) else before s e := by
  ext i
  by_cases he : e ∈ s
  · simp only [ite_eq_left he, mem_insert, mem_before]
    constructor
    · rintro ⟨hi, hib⟩
      by_cases h : (i : ℕ) = e
      · exact Or.inl (Fin.ext h)
      · exact Or.inr ⟨hi, by omega⟩
    · rintro (rfl | ⟨hi, hib⟩)
      · exact ⟨he, by omega⟩
      · exact ⟨hi, by omega⟩
  · simp only [ite_eq_right he, mem_before]
    exact and_congr_right fun hi => by
      have hne : (i : ℕ) ≠ e := fun h => he (Fin.ext h ▸ hi)
      omega

private theorem before_card_succ {n : ℕ} (s : Finset (Fin n)) (e : Fin n) :
    (before s ((e : ℕ) + 1)).card = (before s e).card + if e ∈ s then 1 else 0 := by
  rw [before_succ]
  split
  · exact card_insert_of_notMem (fun h => (Nat.lt_irrefl _) (mem_before.mp h).2)
  · simp

private theorem before_mono {n : ℕ} (s : Finset (Fin n)) {a b : ℕ} (h : a ≤ b) :
    before s a ⊆ before s b := fun _ hi =>
  let ⟨hm, hl⟩ := mem_before.mp hi
  mem_before.mpr ⟨hm, hl.trans_le h⟩

private theorem card_before_oldPos {n : ℕ} (s : Finset (Fin n)) (d : Fin s.card) :
    (before s (oldPos s d)).card = d := by
  have h : before s (oldPos s d) = (Iio d).map (oldPos s).toEmbedding := by
    ext i
    simp only [mem_before, mem_map, mem_Iio]
    constructor
    · rintro ⟨hi, hl⟩
      obtain ⟨j, rfl⟩ := exists_oldPos hi
      exact ⟨j, (oldPos s).lt_iff_lt.mp hl, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨oldPos_mem _ _, (oldPos s).strictMono hj⟩
  rw [h, card_map, Fin.card_Iio]

private theorem oldRepeatBefore_card {n : ℕ} (s : Finset (Fin n)) (d b : ℕ) :
    oldRepeatBefore s d b ↔ d < (before s b).card := by
  constructor
  · rintro ⟨i, rfl, hi⟩
    have h := card_le_card (before_mono s (show (oldPos s i : ℕ) + 1 ≤ b by omega))
    rw [before_card_succ, ite_eq_left (oldPos_mem s i), card_before_oldPos] at h
    omega
  · intro hd
    have hs := card_le_card (filter_subset (fun i : Fin n => (i : ℕ) < b) s)
    let i : Fin s.card := ⟨d, hd.trans_le hs⟩
    refine ⟨i, rfl, ?_⟩
    by_contra! hi
    have h := card_le_card (before_mono s hi)
    rw [card_before_oldPos] at h
    exact (not_le_of_gt hd) h

private theorem maxRepeatBefore_card {n : ℕ} (s : Finset (Fin n)) (b : ℕ) :
    MaxRepeatBefore s b ↔ 1 < (before sᶜ b).card := by
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨i, j, hij, hj, hi', hj'⟩
    exact ⟨i, mem_before.mpr ⟨mem_compl.mpr hi', Nat.lt_trans (show (i : ℕ) < j from hij) hj⟩,
      j, mem_before.mpr ⟨mem_compl.mpr hj', hj⟩, ne_of_lt hij⟩
  · rintro ⟨i, hi, j, hj, hn⟩
    obtain ⟨hi, hib⟩ := mem_before.mp hi
    obtain ⟨hj, hjb⟩ := mem_before.mp hj
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨i, j, h, hjb, mem_compl.mp hi, mem_compl.mp hj⟩
    · exact ⟨j, i, h, hib, mem_compl.mp hj, mem_compl.mp hi⟩

/-- A finite threshold is either the old repeat or the second inserted maximum. -/
private theorem resultingPrefix_card {n : ℕ} (s : Finset (Fin n)) (d : ℕ) (e : Fin n) :
    resultingPrefix s d e ↔
      (e ∈ s ∧ (before s e).card = d ∧ (before sᶜ e).card ≤ 1) ∨
      (e ∉ s ∧ (before sᶜ e).card = 1 ∧ (before s e).card ≤ d) := by
  have h := fun b => (oldRepeatBefore_card s d b).or (maxRepeatBefore_card s b)
  let P := fun b => d < (before s b).card ∨ 1 < (before sᶜ b).card
  have mono {a b : ℕ} (hab : a ≤ b) : P a → P b := fun h =>
    h.imp (fun h => h.trans_le (card_le_card (before_mono s hab)))
      (fun h => h.trans_le (card_le_card (before_mono sᶜ hab)))
  have step : resultingPrefix s d e ↔ ¬ P e ∧ P ((e : ℕ) + 1) := by
    constructor
    · intro hp
      exact ⟨fun h₀ => (Nat.lt_irrefl _) ((hp ⟨e, by omega⟩).mp ((h e).mpr h₀)),
        (h _).mp ((hp ⟨e + 1, by omega⟩).mpr (Nat.lt_succ_self _))⟩
    · rintro ⟨h₀, h₁⟩ b
      rw [h]
      exact ⟨fun h₂ => Nat.lt_of_not_ge fun hb => h₀ (mono hb h₂), fun hb => mono hb h₁⟩
  rw [step]
  unfold P
  rw [before_card_succ, before_card_succ]
  by_cases he : e ∈ s
  · simp only [he, mem_compl, not_true_eq_false, ite_true, ite_false,
      true_and, false_and, or_false, add_zero]
    omega
  · simp only [he, mem_compl, not_false_eq_true, ite_true, ite_false,
      true_and, false_and, false_or, add_zero]
    omega

private theorem before_compl_card {n : ℕ} (s : Finset (Fin n)) (e : Fin n) :
    (before s e).card + (before sᶜ e).card = e := by
  have hu : before s e ∪ before sᶜ e = Iio e := by
    ext i
    simp only [mem_union, mem_before, mem_compl, mem_Iio]
    tauto
  have hd : Disjoint (before s e) (before sᶜ e) :=
    Finset.disjoint_left.mpr fun i hi hj => mem_compl.mp (mem_before.mp hj).1 (mem_before.mp hi).1
  rw [← card_union_of_disjoint hd, hu, Fin.card_Iio]

private theorem oldRepeatBefore_at {n : ℕ} (s : Finset (Fin n)) (d : Fin s.card)
    (a : Fin n) : oldRepeatBefore s d a ↔ oldPos s d < a := by
  constructor
  · rintro ⟨i, hi, ha⟩
    rwa [show i = d from Fin.ext hi] at ha
  · intro h
    exact ⟨d, rfl, h⟩

private theorem legal_card {n : ℕ} (s : Finset (Fin n)) (d : Fin s.card) :
    legal s d ↔ ((Ioi (oldPos s d)).filter fun i => i ∉ s).card ≤ 1 := by
  rw [← not_lt, one_lt_card]
  constructor
  · rintro h ⟨a, ha, b, hb, hn⟩
    obtain ⟨ha, ha'⟩ := mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    rcases lt_or_gt_of_ne hn with hab | hba
    · exact h a b ha' hb' hab ((oldRepeatBefore_at s d a).mpr (mem_Ioi.mp ha))
    · exact h b a hb' ha' hba ((oldRepeatBefore_at s d b).mpr (mem_Ioi.mp hb))
  · intro h a b ha hb hab hr
    have hd := (oldRepeatBefore_at s d a).mp hr
    exact h ⟨a, mem_filter.mpr ⟨mem_Ioi.mpr hd, ha⟩,
      b, mem_filter.mpr ⟨mem_Ioi.mpr (hd.trans hab), hb⟩, ne_of_lt hab⟩

private theorem legal_of_distinct {n : ℕ} (s : Finset (Fin n)) (d : ℕ)
    (hd : s.card ≤ d) : legal s d := by
  intro a b ha hb hab
  rintro ⟨i, hi, _⟩
  have := i.isLt
  omega

private theorem oldPos_eq_iff {n : ℕ} (s : Finset (Fin n)) (d : Fin s.card) (e : Fin n) :
    oldPos s d = e ↔ e ∈ s ∧ (before s e).card = d := by
  constructor
  · rintro rfl
    exact ⟨oldPos_mem _ _, card_before_oldPos _ _⟩
  · rintro ⟨he, hd⟩
    obtain ⟨i, rfl⟩ := exists_oldPos he
    rw [card_before_oldPos] at hd
    rw [show i = d from Fin.ext hd]

/-- With an existing repeat, the preserving case uses the old repeat as its
cut. The lowering case cuts at the second maximum and at the old repeat. -/
private theorem legal_resultingPrefix {n : ℕ} (s : Finset (Fin n)) (d : Fin s.card) (e : Fin n) :
    legal s d ∧ resultingPrefix s d e ↔
      (((Ioi (oldPos s d)).filter fun i => i ∉ s).card ≤ 1) ∧
        ((e = oldPos s d ∧ (before sᶜ e).card ≤ 1) ∨
         (e < oldPos s d ∧ e ∉ s ∧ (before sᶜ e).card = 1)) := by
  rw [legal_card, resultingPrefix_card]
  refine and_congr_right fun _ => or_congr ?_ ?_
  · constructor
    · rintro ⟨he, hd, hm⟩
      exact ⟨((oldPos_eq_iff s d e).mpr ⟨he, hd⟩).symm, hm⟩
    · rintro ⟨he, hm⟩
      exact ⟨he ▸ oldPos_mem s d, he ▸ card_before_oldPos s d, hm⟩
  · constructor
    · rintro ⟨he, hm, hd⟩
      have hle : oldPos s d ≤ e → oldPos s d = e := by
        intro hle
        by_contra hn
        have hc : oldRepeatBefore s d e :=
          (oldRepeatBefore_at s d e).mpr (lt_of_le_of_ne hle hn)
        exact (not_lt_of_ge hd) ((oldRepeatBefore_card s d e).mp hc)
      have hlt := lt_of_not_ge (fun h => he ((hle h) ▸ oldPos_mem s d))
      exact ⟨hlt, he, hm⟩
    · rintro ⟨he, he', hm⟩
      have hc := card_le_card (before_mono s (show (e : ℕ) ≤ oldPos s d from he.le))
      rw [card_before_oldPos] at hc
      exact ⟨he', hm, hc⟩

/-- An all-distinct old word can only create a finite threshold through
its second inserted maximum. This includes the empty old word. -/
private theorem legal_resultingPrefix_of_distinct {n : ℕ} (s : Finset (Fin n)) (e : Fin n) :
    legal s s.card ∧ resultingPrefix s s.card e ↔
      e ∉ s ∧ (before sᶜ e).card = 1 := by
  rw [resultingPrefix_card, and_iff_right (legal_of_distinct s _ le_rfl)]
  have hle := card_filter_le s (fun i : Fin n => (i : ℕ) < e)
  simp only [before] at *
  constructor
  · rintro (⟨he, hc, _⟩ | ⟨he, hm, _⟩)
    · have h := (card_filter_eq_iff.mp hc) e he
      omega
    · exact ⟨he, hm⟩
  · rintro ⟨he, hm⟩
    exact Or.inr ⟨he, hm, hle⟩

open Song1122.Threshold in
private theorem lowering_cell {n : ℕ} (e b : Fin n) (heb : e < b) (j k r : ℕ) :
    Nat.card {s : Finset (Fin n) // e ∉ s ∧ b ∈ s ∧
      (before s e).card = j ∧ (s ∩ Ioo e b).card = k ∧ (s ∩ Ioi b).card = r} =
    (e : ℕ).choose j * ((b : ℕ) - e - 1).choose k * (n - 1 - b).choose r := by
  classical
  have cover (i : Fin n) : i ∈ Iio e ∪ Ioo e b ∪ Ioi b ∪ {b} ↔ i ≠ e := by
    simp only [mem_union, mem_Iio, mem_Ioo, mem_Ioi, mem_singleton]
    constructor <;> intro h
    · rintro rfl
      rcases h with ((h | h) | h) | h <;> exact (by omega)
    · rcases lt_or_gt_of_ne h with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · rcases lt_trichotomy i b with h' | h' | h'
        · exact Or.inl (Or.inl (Or.inr ⟨h, h'⟩))
        · exact Or.inr h'
        · exact Or.inl (Or.inr h')
  have hbefore (s : Finset (Fin n)) : before s e = s ∩ Iio e := by
    ext i
    exact mem_before.trans (by simp)
  have eqv : {s : Finset (Fin n) // e ∉ s ∧ b ∈ s ∧
      (before s e).card = j ∧ (s ∩ Ioo e b).card = k ∧ (s ∩ Ioi b).card = r} ≃
      BlockMask (Iio e) (Ioo e b) (Ioi b) {b} j k r := by
    apply Equiv.subtypeEquivRight
    intro s
    rw [hbefore]
    have hs : s ⊆ Iio e ∪ Ioo e b ∪ Ioi b ∪ {b} ↔ e ∉ s := by
      constructor
      · exact fun h he => (cover e).mp (h he) rfl
      · exact fun he i hi => (cover i).mpr fun h => he (h ▸ hi)
    simp only [hs, singleton_subset_iff]
  rw [Nat.card_congr eqv, card_blockMask]
  · simp only [Fin.card_Iio, Fin.card_Ioo, Fin.card_Ioi]
  all_goals
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [mem_Iio, mem_Ioo, mem_Ioi, mem_singleton] at hi hj
    omega

open Song1122.Threshold in
private theorem preserving_cell {n : ℕ} (e : Fin n) (d r : ℕ) :
    Nat.card {s : Finset (Fin n) // e ∈ s ∧ (before s e).card = d ∧
      (s ∩ Ioi e).card = r} =
    (e : ℕ).choose d * (n - 1 - e).choose r := by
  classical
  have cover : Iio e ∪ Ioi e ∪ (∅ : Finset (Fin n)) ∪ {e} = univ := by
    ext i
    simp only [mem_union, mem_Iio, mem_Ioi, notMem_empty, or_false, mem_singleton, mem_univ,
      iff_true]
    rcases lt_trichotomy i e with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hbefore (s : Finset (Fin n)) : before s e = s ∩ Iio e := by
    ext i
    exact mem_before.trans (by simp)
  have eqv : {s : Finset (Fin n) // e ∈ s ∧ (before s e).card = d ∧
      (s ∩ Ioi e).card = r} ≃ BlockMask (Iio e) (Ioi e) ∅ {e} d r 0 := by
    apply Equiv.subtypeEquivRight
    intro s
    rw [hbefore, cover]
    simp
  rw [Nat.card_congr eqv, card_blockMask]
  · simp only [Fin.card_Iio, Fin.card_Ioi, card_empty, Nat.choose_zero_right, mul_one]
  all_goals
    try simp
  all_goals
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [mem_Iio, mem_Ioi] at hi hj
    omega

open Song1122.Threshold in
private theorem distinct_cell {n : ℕ} (e : Fin n) (j k : ℕ) :
    Nat.card {s : Finset (Fin n) // e ∉ s ∧ (before s e).card = j ∧
      (s ∩ Ioi e).card = k} =
    (e : ℕ).choose j * (n - 1 - e).choose k := by
  classical
  have hbefore (s : Finset (Fin n)) : before s e = s ∩ Iio e := by
    ext i
    exact mem_before.trans (by simp)
  have eqv : {s : Finset (Fin n) // e ∉ s ∧ (before s e).card = j ∧
      (s ∩ Ioi e).card = k} ≃ BlockMask (Iio e) (Ioi e) ∅ ∅ j k 0 := by
    apply Equiv.subtypeEquivRight
    intro s
    rw [hbefore]
    have hs : s ⊆ Iio e ∪ Ioi e ∪ ∅ ∪ ∅ ↔ e ∉ s := by
      simp only [union_empty]
      constructor
      · intro h he
        have hz := h he
        simp at hz
      · intro h i hi
        have hn : i ≠ e := fun h' => h (h' ▸ hi)
        simp only [mem_union, mem_Iio, mem_Ioi]
        exact lt_or_gt_of_ne hn
    simp only [hs, empty_subset, inter_empty, card_empty, and_true, true_and]
  rw [Nat.card_congr eqv, card_blockMask]
  · simp only [Fin.card_Iio, Fin.card_Ioi, card_empty, Nat.choose_zero_right, mul_one]
  all_goals
    try simp
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [mem_Iio, mem_Ioi] at hi hj
  omega

private theorem prefix_suffix_card {n : ℕ} (s : Finset (Fin n)) (e : Fin n) :
    s.card = (before s e).card + (s ∩ Ioi e).card + if e ∈ s then 1 else 0 := by
  have h : before s ((e : ℕ) + 1) ∪ (s ∩ Ioi e) = s := by
    ext i
    simp only [mem_union, mem_before, mem_inter, mem_Ioi]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hi
      by_cases h : (i : ℕ) < (e : ℕ) + 1
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, by change (e : ℕ) < i; omega⟩
  have hd : Disjoint (before s ((e : ℕ) + 1)) (s ∩ Ioi e) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h₁ := (mem_before.mp hi).2
    have h₂ : e < i := mem_Ioi.mp (mem_inter.mp hj).2
    omega
  conv_lhs => rw [← h, card_union_of_disjoint hd, before_card_succ]
  ac_rfl

private theorem prefix_between_card {n : ℕ} (s : Finset (Fin n)) {e b : Fin n}
    (heb : e < b) (he : e ∉ s) :
    (before s b).card = (before s e).card + (s ∩ Ioo e b).card := by
  have h : before s e ∪ (s ∩ Ioo e b) = before s b := by
    ext i
    simp only [mem_union, mem_before, mem_inter, mem_Ioo]
    constructor
    · rintro (⟨hi, hb⟩ | ⟨hi, _, hb⟩)
      · exact ⟨hi, hb.trans (show (e : ℕ) < b from heb)⟩
      · exact ⟨hi, hb⟩
    · rintro ⟨hi, hb⟩
      rcases lt_trichotomy i e with hl | rfl | hg
      · exact Or.inl ⟨hi, hl⟩
      · exact (he hi).elim
      · exact Or.inr ⟨hi, hg, hb⟩
  have hd : Disjoint (before s e) (s ∩ Ioo e b) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (not_lt_of_gt ((mem_Ioo.mp (mem_inter.mp hj).2).1)) (mem_before.mp hi).2
  rw [← h, card_union_of_disjoint hd]

private theorem suffix_compl_card {n : ℕ} (s : Finset (Fin n)) (b : Fin n) :
    ((Ioi b).filter fun i => i ∉ s).card + (s ∩ Ioi b).card = n - 1 - b := by
  have h : (Ioi b).filter (fun i => i ∈ s) = s ∩ Ioi b := by
    ext i
    simp only [mem_inter, mem_filter, and_comm]
  rw [← h, add_comm, card_filter_add_card_filter_not, Fin.card_Ioi]

private theorem card_empty_subtype {α : Type*} {p : α → Prop} (h : ∀ a, ¬ p a) :
    Nat.card {a // p a} = 0 := by
  let : IsEmpty {a // p a} := ⟨fun a => h a.1 a.2⟩
  exact Nat.card_of_isEmpty

private abbrev Preserving {n : ℕ} (m d : ℕ) (e : Fin n) :=
  {s : Finset (Fin n) // s.card = m ∧
    e ∈ s ∧ (before s e).card = d ∧ (before sᶜ e).card ≤ 1 ∧
    ((Ioi e).filter fun i => i ∉ s).card ≤ 1}

private abbrev Lowering {n : ℕ} (m d : ℕ) (e b : Fin n) :=
  {s : Finset (Fin n) // s.card = m ∧
    e ∉ s ∧ (before sᶜ e).card = 1 ∧ b ∈ s ∧ (before s b).card = d ∧
    ((Ioi b).filter fun i => i ∉ s).card ≤ 1}

private theorem card_preserving {n m d : ℕ} (hd : d < m) (e : Fin n) :
    Nat.card (Preserving m d e) =
      if d ≤ (e : ℕ) ∧ (e : ℕ) - d ≤ 1 ∧
         m - 1 - d ≤ n - 1 - e ∧ (n - 1 - e) - (m - 1 - d) ≤ 1
      then (e : ℕ).choose d * (n - 1 - e).choose (m - 1 - d) else 0 := by
  classical
  split
  · next h =>
    rw [← preserving_cell e d (m - 1 - d)]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro s
    have hp := prefix_suffix_card s e
    have ha := before_compl_card s e
    have hb := suffix_compl_card s e
    constructor
    · rintro ⟨hs, he, hpre, _, _⟩
      refine ⟨he, hpre, ?_⟩
      rw [ite_eq_left he] at hp
      omega
    · rintro ⟨he, hpre, hsuf⟩
      rw [ite_eq_left he] at hp
      exact ⟨by omega, he, hpre, by omega, by omega⟩
  · next h =>
    apply card_empty_subtype
    intro s hs
    obtain ⟨hs, he, hpre, hl, hr⟩ := hs
    have hp := prefix_suffix_card s e
    have ha := before_compl_card s e
    have hb := suffix_compl_card s e
    rw [ite_eq_left he] at hp
    exact h ⟨by omega, by omega, by omega, by omega⟩

private theorem card_lowering {n m d : ℕ} (hd : d < m) (e b : Fin n) (heb : e < b) :
    Nat.card (Lowering m d e b) =
      if 1 ≤ (e : ℕ) ∧ (e : ℕ) - 1 ≤ d ∧
         m - 1 - d ≤ n - 1 - b ∧ (n - 1 - b) - (m - 1 - d) ≤ 1
      then (e : ℕ).choose (e - 1) * ((b : ℕ) - e - 1).choose (d - (e - 1)) *
        (n - 1 - b).choose (m - 1 - d) else 0 := by
  classical
  split
  · next h =>
    rw [← lowering_cell e b heb (e - 1) (d - (e - 1)) (m - 1 - d)]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro s
    have hp := prefix_suffix_card s b
    have ha := before_compl_card s e
    have hb := suffix_compl_card s b
    constructor
    · rintro ⟨hs, he, hpre, hbmem, hold, _⟩
      have hi := prefix_between_card s heb he
      rw [ite_eq_left hbmem] at hp
      exact ⟨he, hbmem, by omega, by omega, by omega⟩
    · rintro ⟨he, hbmem, hpre, hmid, hsuf⟩
      have hi := prefix_between_card s heb he
      rw [ite_eq_left hbmem] at hp
      exact ⟨by omega, he, by omega, hbmem, by omega, by omega⟩
  · next h =>
    apply card_empty_subtype
    intro s hs
    obtain ⟨hs, he, hpre, hbmem, hold, hr⟩ := hs
    have hp := prefix_suffix_card s b
    have ha := before_compl_card s e
    have hb := suffix_compl_card s b
    have hi := prefix_between_card s heb he
    rw [ite_eq_left hbmem] at hp
    exact h ⟨by omega, by omega, by omega, by omega⟩

private theorem insertionCount_distinct {n m : ℕ} (e : Fin n) :
    insertionCount n m m e =
      if 1 ≤ (e : ℕ) ∧ (e : ℕ) - 1 ≤ m then
        (e : ℕ).choose (e - 1) * (n - 1 - e).choose (m - (e - 1)) else 0 := by
  classical
  unfold insertionCount
  split
  · next h =>
    rw [← distinct_cell e (e - 1) (m - (e - 1))]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro s
    have hp := prefix_suffix_card s e
    have ha := before_compl_card s e
    constructor
    · rintro ⟨hs, hleg, hres⟩
      obtain ⟨he, hpre⟩ := (legal_resultingPrefix_of_distinct s e).mp (hs.symm ▸ ⟨hleg,hres⟩)
      rw [ite_eq_right he] at hp
      exact ⟨he, by omega, by omega⟩
    · rintro ⟨he, hpre, hsuf⟩
      rw [ite_eq_right he] at hp
      have hs : s.card = m := by omega
      exact ⟨hs, hs ▸ (legal_resultingPrefix_of_distinct s e).mpr ⟨he, by omega⟩⟩
  · next h =>
    apply card_empty_subtype
    intro s hs
    obtain ⟨hs, hleg, hres⟩ := hs
    obtain ⟨he, hpre⟩ := (legal_resultingPrefix_of_distinct s e).mp (hs.symm ▸ ⟨hleg,hres⟩)
    have hp := prefix_suffix_card s e
    have ha := before_compl_card s e
    rw [ite_eq_right he] at hp
    exact h ⟨by omega, by omega⟩

/-- Partition legal insertions by the old repeat, separating equality of the two
cuts from the strict lowering cases. -/
private theorem insertionCount_repeat {n m d : ℕ} (hd : d < m) (e : Fin n) :
    insertionCount n m d e = Nat.card (Preserving m d e) +
      ∑ b : Fin n, if e < b then Nat.card (Lowering m d e b) else 0 := by
  classical
  let fibers (b : Fin n) := {s : Lowering m d e b // e < b}
  let decode : Preserving m d e ⊕ (Σ b : Fin n, fibers b) → Insertions n m d e :=
    fun v => match v with
    | Sum.inl ⟨s, hs, he, hd', hpre, hsuf⟩ =>
        let di : Fin s.card := ⟨d, hs ▸ hd⟩
        have hpos := (oldPos_eq_iff s di e).mpr ⟨he, hd'⟩
        ⟨s, hs, (legal_resultingPrefix s di e).mpr ⟨hpos.symm ▸ hsuf, Or.inl ⟨hpos.symm, hpre⟩⟩⟩
    | Sum.inr ⟨b, ⟨⟨s, hs, he, hpre, hb, hd', hsuf⟩, heb⟩⟩ =>
        let di : Fin s.card := ⟨d, hs ▸ hd⟩
        have hpos := (oldPos_eq_iff s di b).mpr ⟨hb, hd'⟩
        ⟨s, hs, (legal_resultingPrefix s di e).mpr
          ⟨hpos.symm ▸ hsuf, Or.inr ⟨hpos.symm ▸ heb, he, hpre⟩⟩⟩
  -- Choose the summand by membership so that the map eliminates only
  -- a decidable test into data.
  let forward (v : Insertions n m d e) : Preserving m d e ⊕ (Σ b : Fin n, fibers b) := by
    rcases v with ⟨s, hs, hl, hr⟩
    let di : Fin s.card := ⟨d, hs ▸ hd⟩
    let b := oldPos s di
    have h := (legal_resultingPrefix s di e).mp ⟨hl, hr⟩
    by_cases he : e ∈ s
    · have h' := h.2.resolve_right (fun h => h.2.1 he)
      exact Sum.inl ⟨s, hs, he, h'.1 ▸ card_before_oldPos s di, h'.2, h'.1 ▸ h.1⟩
    · have h' := h.2.resolve_left (fun h => he (h.1 ▸ oldPos_mem s di))
      exact Sum.inr ⟨b, ⟨⟨s, hs, he, h'.2.2, oldPos_mem s di,
        card_before_oldPos s di, h.1⟩, h'.1⟩⟩
  let eqv : Insertions n m d e ≃ Preserving m d e ⊕ (Σ b : Fin n, fibers b) :=
    { toFun := forward
      invFun := decode
      left_inv := by
        rintro ⟨s, hs, hl, hr⟩
        apply Subtype.ext
        by_cases he : e ∈ s <;> simp [forward, decode, he]
      right_inv := by
        rintro (⟨s, hs, he, hd', hpre, hsuf⟩ | ⟨b, ⟨⟨s, hs, he, hpre, hb, hd', hsuf⟩, heb⟩⟩)
        · simp [forward, decode, he]
        · have hpos := (oldPos_eq_iff s (⟨d, hs ▸ hd⟩ : Fin s.card) b).mpr ⟨hb, hd'⟩
          subst b
          simp [forward, decode, he] }
  unfold insertionCount
  rw [Nat.card_congr eqv, Nat.card_sum, Nat.card_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  split
  · next h => exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => h)
  · next h => exact card_empty_subtype fun _ => h

end D5.S3.Combinatorics.Permutation.Cayley.Song1122
